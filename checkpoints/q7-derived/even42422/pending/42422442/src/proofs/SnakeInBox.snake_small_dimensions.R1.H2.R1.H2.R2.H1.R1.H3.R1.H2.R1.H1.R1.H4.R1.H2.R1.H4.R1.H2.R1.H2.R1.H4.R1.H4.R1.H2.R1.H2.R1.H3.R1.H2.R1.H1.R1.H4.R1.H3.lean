import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s37420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 792723703766220812) (lf 57349)) (node (lf 131403519221903) (lf 819754099167117364) (lf 131403519221903) (lf 131403519221903)) (node (lf 131955422757064) (lf 9371756729744811786280) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826572574823) (lf 954875276826361932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13624254603) (lf 3490125) (lf 1098969576328445974) (lf 13624254603)) (node (lf 1107989974220161190) (lf 116561319460942) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 810742497369554988) (lf 1827019) (lf 1827019)) (node (lf 16577896691) (lf 9372026971011221946454) (lf 16577896691) (lf 16577896691))) (node (node (lf 19193905174) (lf 3408249) (lf 130853695766584) (lf 19193905174)) (node (lf 97926681115943860034904130) (lf 1144050653250650179) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 9297978763947629002798) (lf 7315726437) (lf 7315726437)) (node (lf 140204310421719) (lf 137999849668630) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57727112224777) (lf 138551552344080) (lf 9076861061328427384936) (lf 57727112224777)) (node (lf 59928820162629) (lf 109956397858832) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915945) (lf 1135006070466002996) (lf 136904835915945) (lf 136904835915945)) (node (lf 140204310388927) (lf 1130538759688732742) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597575) (lf 3244331) (lf 7674584203072756809742) (lf 1597575)) (node (lf 131953275027624) (lf 900827140072210486) (lf 131953275027624) (lf 131953275027624)) (node (lf 12544308438262509879364) (lf 9150485872852442087464) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192058031) (lf 9298122895628379537484) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171471) (lf 3359067) (lf 1107994367903711254) (lf 1171471)) (node (lf 1564861) (lf 139646433083459) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 9298059827641410191404) (lf 16980353229) (lf 16980353229)) (node (lf 68727329169461) (lf 138001863180296) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078338053) (lf 3506559) (lf 140753059053672) (lf 29140078338053)) (node (lf 47834057990151) (lf 1134999473395925008) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676901) (lf 1135002771931119662) (lf 15906676901) (lf 15906676901)) (node (lf 66528306077753) (lf 1130531060825522212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3020251147) (lf 92369916264488) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323589) (lf 6443089936) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 9150485880549023481910) (lf 7449976939) (lf 7449976939)) (node (lf 141304291852528) (lf 1130538762238869612) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 4630814725) (lf 3178809) (lf 8781541969884674048014) (lf 4630814725)) (node (lf 64324987412501) (lf 918844288233209928) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672278) (lf 1134999473396236328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1657386792662171752) (lf 1135023662652096590) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11678113930) (lf 3309923) (lf 936838887815708708) (lf 11678113930)) (node (lf 8389107765) (lf 117660831187030) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 7896161321232462676012) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 134705544077493) (lf 1130512367516958732) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8412526040113556504708) (lf 100059182293008) (lf 1062977062656868408) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 819750793317302288) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 9150666020136072118318) (lf 16040927463) (lf 16040927463)) (node (lf 1153058410315284712) (lf 138001998282822) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11068532857727317475340) (lf 954857684640227372) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028197556239) (lf 131948912312336) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722662957) (lf 1135007169977630774) (lf 62129722662957) (lf 62129722662957)) (node (lf 3547567) (lf 1044925280483049480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 891820483057057812) (lf 13356032135)) (node (lf 31339772698647) (lf 954875276826345539) (lf 31339772698647) (lf 31339772698647)) (node (lf 2040021) (lf 9372080988917983051816) (lf 2040021) (lf 2040021)) (node (lf 132507057856689) (lf 963886874932985940) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243039678052057092) (lf 3285391) (lf 1044931881714122790) (lf 1243039678052057092)) (node (lf 2621496) (lf 138546787385379) (lf 2621496) (lf 2621496)) (node (lf 1892581) (lf 9372026947921477763116) (lf 1892581) (lf 1892581)) (node (lf 66528440148023) (lf 1130534357884059662) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 127005338427527) (lf 117660831105040) (lf 1153035866970128452) (lf 127005338427527)) (node (lf 14027399365) (lf 98962489376784) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 9150485879449511854132) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304224653533) (lf 17180876856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8707709974640019669132) (lf 819750800632234030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412305) (lf 9150359772062875484200) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823917) (lf 9298276005921082507318) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457297) (lf 127550328602632) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 286727) (lf 3195173) (lf 1153035863212032012) (lf 286727)) (node (lf 7010555477762724118670) (lf 107214463942708) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 7896026211044618059816) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324303) (lf 1117004865827618892) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42332338626571) (lf 3539279) (lf 114361021104150) (lf 42332338626571)) (node (lf 8120639543) (lf 10939531342) (lf 8120639543) (lf 8120639543)) (node (lf 2056395) (lf 7527091331768779194412) (lf 2056395) (lf 2056395)) (node (lf 16577880243) (lf 1135043453861691488) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 3187075) (lf 891820490170613828) (lf 303139)) (node (lf 97926681115943859833552900) (lf 774711497837576208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 7822338317239982850094) (lf 7852630117) (lf 7852630117)) (node (lf 140204310192311) (lf 138001997414422) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10920940896786378424328) (lf 139651063988240) (lf 9076897092324469669996) (lf 10920940896786378424328)) (node (lf 59928551661581) (lf 1135017065582231568) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 963869282746941492) (lf 128108474212521) (lf 128108474212521)) (node (lf 9445881521099734106302) (lf 1130534362313244752) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335443) (lf 3391789) (lf 7674593210272011567118) (lf 1335443)) (node (lf 3557187603) (lf 954870335600754742) (lf 3557187603) (lf 3557187603)) (node (lf 14832804037) (lf 7822338313941447966760) (lf 14832804037) (lf 14832804037)) (node (lf 1144046262788374758) (lf 1135019264605683788) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3154255887) (lf 3539291) (lf 1108015258624950294) (lf 3154255887)) (node (lf 1564851) (lf 116559172075604) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 7896125292435443646508) (lf 6510338135) (lf 6510338135)) (node (lf 136905641320629) (lf 138004547862536) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88255274414891845003001860) (lf 136352529055779) (lf 140753864360052) (lf 88255274414891845003001860)) (node (lf 98531217821735768159698950) (lf 819749693805658128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041038983332) (lf 8855392014166615818286) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1693419988264484920) (lf 137999849816102) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 11745468587) (lf 1116999921246863400) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 139646433083408) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 7822338321638029361206) (lf 16040960235) (lf 16040960235)) (node (lf 3195139) (lf 140754334629998) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3359035) (lf 9076861011850404134926) (lf 1105927)) (node (lf 64324987297813) (lf 963880277192015939) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038151) (lf 9150539916047970631720) (lf 14967038151) (lf 14967038151)) (node (lf 132507192107241) (lf 1117010363385823310) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898509) (lf 3211625) (lf 7674737337554715590692) (lf 44531361898509)) (node (lf 16980091061) (lf 1135024762163740739) (lf 16980091061) (lf 16980091061)) (node (lf 193520556802128) (lf 9298113870836938735660) (lf 193520556802128) (lf 193520556802128)) (node (lf 9150688575524852891828) (lf 1130534357749841932) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88859811120685952419553314) (lf 112161125400592) (lf 1108015258624950328) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 954858784151683088) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 9372080992216517935150) (lf 16577847527) (lf 16577847527)) (node (lf 1007723) (lf 138004682637422) (lf 1007723) (lf 1007723))) (node (node (lf 97318390292621) (lf 94568939520044) (lf 97318390292621) (lf 97318390292621)) (node (lf 100948774286038799349235726) (lf 1117024657037197328) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792429645) (lf 9298113876334496874550) (lf 68726792429645) (lf 68726792429645)) (node (lf 3260681) (lf 91263223513096) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40134926016521) (lf 3342661) (lf 1108015258624950292) (lf 40134926016521)) (node (lf 65424633258007) (lf 112156629106755) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 7822203208151649861676) (lf 761939) (lf 761939)) (node (lf 141303419314385) (lf 1135023662652194900) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691175955) (lf 3408241) (lf 140748628885542) (lf 3691175955)) (node (lf 614467) (lf 139648916504672) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 810743595673223214) (lf 1876131) (lf 1876131)) (node (lf 69826975162455) (lf 137999849668628) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8486285992611741450374) (lf 13087014928) (lf 8560226107782356140102) (lf 8486285992611741450374)) (node (lf 1044949476249747652) (lf 1144013269854748688) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129453998121) (lf 7822338320538517733428) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445872513899808129212) (lf 1130531062973005892) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 61026049777679) (lf 954870335063883822) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 783718699374067752) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 8855355999663247949896) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195157) (lf 140750642249736) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 747675606019391502) (lf 1106053)) (node (lf 8781505959783715618958) (lf 98962489376803) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309199059) (lf 9297978760649094119464) (lf 16309199059) (lf 16309199059)) (node (lf 110621361578709332567834670) (lf 954875277631717452) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 81000834017446539126980612) (lf 3375445) (lf 134148203675670) (lf 81000834017446539126980612)) (node (lf 66524279119913) (lf 131948912164931) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321741) (lf 819749696624312364) (lf 6510321741) (lf 6510321741)) (node (lf 66528306159701) (lf 137998104625160) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1351843) (lf 3416479) (lf 140750643134532) (lf 1351843)) (node (lf 8412670172896167502018) (lf 900812289282998288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 9150503890549486485550) (lf 6778560549) (lf 6778560549)) (node (lf 9372063017957968232630) (lf 138004682096662) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 128104984289445) (lf 878301994170105896) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 963882476215304208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 1135006070466150452) (lf 136904835670185) (lf 136904835670185)) (node (lf 141304359002361) (lf 1130533264412213352) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 872488965) (lf 3457327) (lf 1062946278613024782) (lf 872488965)) (node (lf 12148170899) (lf 100066497658934) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9150503887250951602216) (lf 1761367) (lf 1761367)) (node (lf 1144046262788341934) (lf 9372026965513663807564) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5301723147) (lf 3440993) (lf 7674593222366639472676) (lf 5301723147)) (node (lf 2056371) (lf 1117009263874179139) (lf 2056371) (lf 2056371)) (node (lf 6376054863) (lf 9371864818334892130348) (lf 6376054863) (lf 6376054863)) (node (lf 139104933028069) (lf 17181925384) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99517145063557) (lf 94562496643088) (lf 1044942872669356088) (lf 99517145063557)) (node (lf 1035937878814244998) (lf 954857684640038928) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 963865984212058158) (lf 7047274567) (lf 7047274567)) (node (lf 16712130805) (lf 1130531060959739942) (lf 16712130805) (lf 16712130805))) (node (node (lf 15771984011) (lf 1144021519011135528) (lf 15771984011) (lf 15771984011)) (node (lf 8707800064226900869260) (lf 1117009263874179088) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 9150503894947532996662) (lf 16040943787) (lf 16040943787)) (node (lf 3293443) (lf 140747017928712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 1153056754067488782) (lf 4764803079)) (node (lf 103366241173668) (lf 1117002666804314147) (lf 103366241173668) (lf 103366241173668)) (node (lf 14430150857) (lf 9150548923247225389096) (lf 14430150857) (lf 14430150857)) (node (lf 141303419363561) (lf 136347495694414) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1225023080250851340) (lf 3342697) (lf 9002947946860493013028) (lf 1225023080250851340)) (node (lf 12819292335) (lf 131948912312355) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 9150548925446248644652) (lf 827459) (lf 827459)) (node (lf 69827109511283) (lf 738668412469018638) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 100617059377319) (lf 5235040272) (lf 140753863868472) (lf 100617059377319)) (node (lf 12101532530700077023240) (lf 1116988373152940048) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781927) (lf 7822239241346715402292) (lf 16577781927) (lf 16577781927)) (node (lf 2056427) (lf 138001863180344) (lf 2056427) (lf 2056427))) (node (node (lf 97318390243469) (lf 1116987273641484332) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1144050653250650128) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 9371909859828724056118) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3195149) (lf 11811618824) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152082650513412) (lf 3260743) (lf 96768163627030) (lf 9740205152082650513412)) (node (lf 11437512780695877238806) (lf 1080976073842098252) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007711) (lf 9150368781461153497132) (lf 1007711) (lf 1007711)) (node (lf 9445818464107210014928) (lf 9372026969911710318676) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838659591) (lf 3195253) (lf 1153049059096592422) (lf 5838659591)) (node (lf 1663171) (lf 1117024662070427760) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 7379517380278345973806) (lf 1892515) (lf 1892515)) (node (lf 140204444672243) (lf 138001997414420) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 31338833174565) (lf 131954482479120) (lf 1153049061244076102) (lf 31338833174565)) (node (lf 5167996939) (lf 954863182198259728) (lf 5167996939) (lf 5167996939)) (node (lf 108807456308923179341512744) (lf 9150503893848021368884) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 1720444884832141406) (lf 1130538759554515012) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1360147563759845390) (lf 1080959579020197934) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 62128917192777) (lf 9371729708147047514152) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167084) (lf 1117002666804363336) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3326229) (lf 1107994367903711240) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 936826793187524622) (lf 1597573)) (node (lf 132503030849705) (lf 1116991674574110772) (lf 132503030849705) (lf 132503030849705)) (node (lf 8929188018558074372242) (lf 7822320299542938452008) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110621361574202983892762670) (lf 9371900864724097204300) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11610988677) (lf 3539285) (lf 1044943972181000214) (lf 11610988677)) (node (lf 499755) (lf 138549404860494) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 9371765739143089799212) (lf 8389369933) (lf 8389369933)) (node (lf 68727597867093) (lf 137999715434504) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351717) (lf 3383707) (lf 140750777352262) (lf 1351717)) (node (lf 8412670172895966150788) (lf 963862685005709328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 963865983540903982) (lf 15638241477) (lf 15638241477)) (node (lf 2039929) (lf 1130494776941264932) (lf 2039929) (lf 2039929))) (node (node (lf 127555161366694) (lf 918841537642201128) (lf 127555161366694) (lf 127555161366694)) (node (lf 130305886871749) (lf 1135019264605519888) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 9372080995515052818484) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 1157564759124410608) (lf 140754334580840) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 936826793187803150) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 1116999922186387510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65427317907479) (lf 963862685006020648) (lf 65427317907479) (lf 65427317907479)) (node (lf 62129856946257) (lf 963886874261880910) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 81605370723237347941498886) (lf 3539297) (lf 891809494249029668) (lf 81605370723237347941498886)) (node (lf 499765) (lf 1144030862041055299) (lf 499765) (lf 499765)) (node (lf 778319) (lf 1080958476085739564) (lf 778319) (lf 778319)) (node (lf 136905641074869) (lf 1130494775330652172) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6641602578041397330052) (lf 107214061027344) (lf 1098987168514752568) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 1116987273641295888) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1080959575597514798) (lf 7449927719) (lf 7449927719)) (node (lf 141303956283625) (lf 1130538757541249062) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 59926403964941) (lf 900814488306475052) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806791) (lf 1080981565829988368) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722712141) (lf 963870381587415094) (lf 62129722712141) (lf 62129722712141)) (node (lf 3416479) (lf 747687700647411720) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 17181310996) (lf 4764917767)) (node (lf 1098981675319574692) (lf 1144024269602144328) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761481) (lf 1144006672785342504) (lf 1761481) (lf 1761481)) (node (lf 141303419363505) (lf 1144046255204073550) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14094319763) (lf 3244397) (lf 9076861023945032040484) (lf 14094319763)) (node (lf 21475328056) (lf 136347495694371) (lf 21475328056) (lf 21475328056)) (node (lf 843843) (lf 1116987273641721900) (lf 843843) (lf 843843)) (node (lf 69827109511255) (lf 1130512367651176462) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 127005875314855) (lf 116561319460880) (lf 9002902928456405270596) (lf 127005875314855)) (node (lf 128106595147973) (lf 918833285130780688) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 9297978767246163886132) (lf 66528037642343) (lf 66528037642343)) (node (lf 14020088513050138345532) (lf 138004547862584) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 130303739076749) (lf 1135014320024813612) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523155985) (lf 7379472340983537303592) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127639757) (lf 1144014369366736950) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244303) (lf 134152230699016) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006739467) (lf 3195211) (lf 936839987327189014) (lf 1006739467)) (node (lf 1107989974220161190) (lf 1144026466477916236) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810643) (lf 7527082324569524437036) (lf 1810643) (lf 1810643)) (node (lf 9445818464106941382832) (lf 1117010363385905238) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1810573) (lf 3252619) (lf 108863462883384) (lf 1810573)) (node (lf 55531042086981) (lf 1144046257687216240) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 7896026214343152943150) (lf 1990851) (lf 1990851)) (node (lf 140204444672183) (lf 138004682096660) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 57728185999399) (lf 136352529055760) (lf 1153051260938453072) (lf 57728185999399)) (node (lf 15772246155) (lf 1116992771199516688) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803303) (lf 963869282075787316) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304358953183) (lf 1130531063107223622) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 105015240155303) (lf 1135002774548742190) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298487368) (lf 810740297138339880) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007367613317292) (lf 1080973869248675912) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3293463) (lf 140753058463752) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 7674584201973245181964) (lf 90117)) (node (lf 96218744414351) (lf 900827139937992756) (lf 96218744414351) (lf 96218744414351)) (node (lf 16107839692) (lf 7379517376979811090472) (lf 16107839692) (lf 16107839692)) (node (lf 69826572574799) (lf 963882476215320652) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476787339) (lf 3539277) (lf 1107976775717404694) (lf 11476787339)) (node (lf 3825655861) (lf 117653516173379) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 8855247897879028072492) (lf 2056415) (lf 2056415)) (node (lf 16443662547) (lf 1117024657037197408) (lf 16443662547) (lf 16443662547))) (node (node (lf 19193905166) (lf 3424633) (lf 134152230699064) (lf 19193905166)) (node (lf 97926090784102505085681668) (lf 1144052854756982908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 9371765740242601426990) (lf 7852597349) (lf 7852597349)) (node (lf 140204310421687) (lf 16845766678) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57728185999369) (lf 139646432731152) (lf 1153055660595642472) (lf 57728185999369)) (node (lf 44535388872717) (lf 109957605818384) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 1144013269854961716) (lf 132506789388489) (lf 132506789388489)) (node (lf 140204310257855) (lf 140754334302278) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1204363) (lf 3309867) (lf 8560027918612425900046) (lf 1204363)) (node (lf 131953275011240) (lf 100066497511478) (lf 131953275011240) (lf 131953275011240)) (node (lf 12544200348022960848916) (lf 9298059825442386935848) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140203907735727) (lf 9371909871923351961676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140973579) (lf 3391835) (lf 140750776483862) (lf 1140973579)) (node (lf 1548467) (lf 139651063988302) (lf 1548467) (lf 1548467)) (node (lf 1810637) (lf 9371846803936382615596) (lf 1810637) (lf 1810637)) (node (lf 64328208916533) (lf 138001997414408) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 55528894341157) (lf 3539327) (lf 1108015262517346412) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 1144006672784883728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 1144009971320078382) (lf 16443547845) (lf 16443547845)) (node (lf 1693419988264583272) (lf 1130537657895387172) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7181017131) (lf 107213658783784) (lf 7181017131) (lf 7181017131)) (node (lf 114912724033677) (lf 131948912164880) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 9298059833138968330294) (lf 7449960523) (lf 7449960523)) (node (lf 141304157634800) (lf 140754334613612) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 11074117765) (lf 3211577) (lf 1153030365788028942) (lf 11074117765)) (node (lf 31339638464533) (lf 109956397858883) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1144006672785195048) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1657386792662171728) (lf 1144030862041055310) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11678113926) (lf 3342691) (lf 1044925280483213348) (lf 11678113926)) (node (lf 8389107757) (lf 1080981565829988419) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818524) (lf 954857685445673004) (lf 193520556818524) (lf 193520556818524)) (node (lf 9298276040563618513108) (lf 1130517865075179532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368103) (lf 100066497314832) (lf 1099005860212703288) (lf 1368103)) (node (lf 57729259986953) (lf 900815587817930768) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 9298239972726016966702) (lf 16577798375) (lf 16577798375)) (node (lf 2056315) (lf 138002669371472) (lf 2056315) (lf 2056315))) (node (node (lf 11068532865973856059404) (lf 963864884029186092) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61029271330887) (lf 136347495694352) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727060930637) (lf 1144014369366589494) (lf 68727060930637) (lf 68727060930637)) (node (lf 3383707) (lf 1062939679260966920) (lf 3383707) (lf 3383707)))) (node (node (node (lf 108862792384647) (lf 3227973) (lf 936856480001851412) (lf 108862792384647)) (node (lf 65424767508519) (lf 954875284275494988) (lf 65424767508519) (lf 65424767508519)) (node (lf 2040009) (lf 6715398563727063498796) (lf 2040009) (lf 2040009)) (node (lf 141303419347153) (lf 8855401042256591503444) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1243039680132456466) (lf 3309935) (lf 140749300875302) (lf 1243039680132456466)) (node (lf 1597507) (lf 138549404860512) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 9298276000423524368428) (lf 1925349) (lf 1925349)) (node (lf 69826975260759) (lf 140754333843470) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127005875298439) (lf 6442737680) (lf 1153049061109858372) (lf 127005875298439)) (node (lf 128107132035269) (lf 1080962874132037648) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731139051561) (lf 9298059832039456702516) (lf 57731139051561) (lf 57731139051561)) (node (lf 9445872513900345131228) (lf 17181925432) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1433647) (lf 918829992434565166) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 9297933724652820332584) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091597) (lf 9372080996614564446262) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490065) (lf 134148203675656) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 9076861010750892507148) (lf 548871)) (node (lf 8781505959783715651750) (lf 954862082686738484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7718232147) (lf 819747497601056808) (lf 7718232147) (lf 7718232147)) (node (lf 69826438324271) (lf 1135019264605536332) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42332338626565) (lf 3178833) (lf 17181310998) (lf 42332338626565)) (node (lf 66524279136297) (lf 6443089987) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126021967398977738) (lf 819749695416352812) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 16309182643) (lf 1144050653250650208) (lf 16309182643) (lf 16309182643))) (node (node (lf 319523) (lf 3219847) (lf 936856486444400708) (lf 319523)) (node (lf 117111747322053) (lf 783718697226534928) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 7896125293534955274286) (lf 7315693637) (lf 7315693637)) (node (lf 135805189939383) (lf 138002668584982) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 97318121824421) (lf 774711497837576227) (lf 1153056760375722092) (lf 97318121824421)) (node (lf 100344827939109294114947140) (lf 1144024264971190288) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 8855401024664405458996) (lf 136905372803273) (lf 136905372803273)) (node (lf 9445881521099733975230) (lf 1130537660848177232) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597587) (lf 3457325) (lf 1153012773601722382) (lf 1597587)) (node (lf 7717953587) (lf 963870381587324982) (lf 7717953587) (lf 7717953587)) (node (lf 16443482325) (lf 7896125290236420390952) (lf 16443482325) (lf 16443482325)) (node (lf 9372026984762366017710) (lf 1144026463994642508) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5301739535) (lf 3318163) (lf 792724804888477732) (lf 5301739535)) (node (lf 1564843) (lf 116554675683395) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 918828888426643500) (lf 6510338127) (lf 6510338127)) (node (lf 139104664576213) (lf 138004682096648) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274414894044026257412) (lf 92369915805712) (lf 140753998577782) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 900814488306286608) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 9150539919346505515054) (lf 1892455) (lf 1892455)) (node (lf 1693419988130267192) (lf 1130511269750145062) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 15772000427) (lf 1134999476013858856) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 963886874261880848) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 7896125297933001785398) (lf 15906726091) (lf 15906726091)) (node (lf 3219847) (lf 1130538762775740532) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1153051256509267982) (lf 1006706695)) (node (lf 93091568025198314593337380) (lf 963880284506996808) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650887) (lf 9298113868637915480104) (lf 16577650887) (lf 16577650887)) (node (lf 141303419363565) (lf 1135024762163740750) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44531361898505) (lf 3228009) (lf 8560226089090658467876) (lf 44531361898505)) (node (lf 1548461) (lf 1144031964036055126) (lf 1548461) (lf 1548461)) (node (lf 843877) (lf 9371900847131911159852) (lf 843877) (lf 843877)) (node (lf 9298262528114529304756) (lf 1130537656284774412) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88859811084653856798556166) (lf 112155286855696) (lf 140753326932024) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 963865983540641808) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 7379517383576880857140) (lf 16040911047) (lf 16040911047)) (node (lf 2072827) (lf 138005085290612) (lf 2072827) (lf 2072827))) (node (node (lf 130304007577771) (lf 94564442988588) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465358) (lf 1135039055815114768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429613) (lf 963870382258569270) (lf 68726792429613) (lf 68726792429613)) (node (lf 3293449) (lf 891803990382395400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061023700435124228) (lf 3162439) (lf 140753863868436) (lf 9740061023700435124228)) (node (lf 65424633159703) (lf 112163273048140) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 7895990184446622285868) (lf 761931) (lf 761931)) (node (lf 141303419314353) (lf 1144030862041153620) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5838659603) (lf 3457393) (lf 7305793449980110340134) (lf 5838659603)) (node (lf 680003) (lf 139646433230915) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 7896017207143898185774) (lf 1925351) (lf 1925351)) (node (lf 69826975031351) (lf 16845766676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8486322021408760414342) (lf 131948911812624) (lf 1153035867104346182) (lf 8486322021408760414342)) (node (lf 1663051) (lf 900819985864507408) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 7896125296833490157620) (lf 66527500509225) (lf 66527500509225)) (node (lf 9335178535360133824700) (lf 1130533261996294212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1360112928808026126) (lf 95663954444323) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 62128917192781) (lf 7895990182247599030312) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 9298077857433082495048) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227925) (lf 936857579513495560) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 78069083848718) (lf 1138821)) (node (lf 8781505959233624260750) (lf 98966986031156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 9371765736944066543656) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 8855392030659290234956) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887797121270128132100) (lf 3391829) (lf 17180327958) (lf 9887797121270128132100)) (node (lf 8120639529) (lf 131954482479182) (lf 8120639529) (lf 8120639529)) (node (lf 8389402717) (lf 8855256905078282829868) (lf 8389402717) (lf 8389402717)) (node (lf 68727329415253) (lf 137998238859272) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1368227) (lf 3441021) (lf 936857585956028486) (lf 1368227)) (node (lf 7822338331541218279556) (lf 918826688060915728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304034852) (lf 9298077843139431333934) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 9150697582724241866934) (lf 138005084798998) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 96768366002340) (lf 900812289282998307) (lf 96768366002340) (lf 96768366002340)) (node (lf 100344827939109294114897932) (lf 112156629106704) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063176) (lf 1144013269855109172) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141304359002353) (lf 1130534363923857512) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 1071953477867782158) (lf 1409359877)) (node (lf 16308936883) (lf 100062001127478) (lf 16308936883) (lf 16308936883)) (node (lf 47834326425623) (lf 9298077839840896450600) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144045712696983726) (lf 9298276018015710412876) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3154239495) (lf 3473761) (lf 8560036937906308562980) (lf 3154239495)) (node (lf 2056363) (lf 1117009268907638868) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 954857684640317484) (lf 8523604055) (lf 8523604055)) (node (lf 139104933028053) (lf 1130481581190922252) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125906229469349) (lf 107213926793232) (lf 1098986069003108408) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 963864884028997648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 8855401021365870575662) (lf 7047274535) (lf 7047274535)) (node (lf 141303956300009) (lf 1130533259983028262) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8633859947400709554314) (lf 878297596391964716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 1135023662652096528) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 9298077847537477845046) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 108856348934152) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 936838887815544852) (lf 1543626759)) (node (lf 1098981675319574692) (lf 1117002671837872200) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711868629) (lf 1080956277062631464) (lf 16711868629) (lf 16711868629)) (node (lf 132507192074449) (lf 138546787385422) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1225023080250851336) (lf 3359083) (lf 9076734923155465437220) (lf 1225023080250851336)) (node (lf 17114325175) (lf 131952334995552) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 9298122878036193493036) (lf 827427) (lf 827427)) (node (lf 66528440377431) (lf 1130494775464869902) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 96218610196615) (lf 13086867472) (lf 140753998102584) (lf 96218610196615)) (node (lf 12101532530700077006856) (lf 1135002771930857488) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15503777959) (lf 7896026217641687826484) (lf 15503777959) (lf 15503777959)) (node (lf 2072701) (lf 138001997414456) (lf 2072701) (lf 2072701))) (node (node (lf 130304007577765) (lf 1116999921515298860) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523156041) (lf 1144052852273938448) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091627) (lf 1080963973644025910) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244301) (lf 107763951239176) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152083120300038) (lf 3293511) (lf 91263223513110) (lf 9740205152083120300038)) (node (lf 135801968418983) (lf 1135019267223158860) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 9297942734051098345516) (lf 680011) (lf 680011)) (node (lf 9445818464107210014896) (lf 9298276022413756923988) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5838921751) (lf 3228021) (lf 9076861025044543668262) (lf 5838921751)) (node (lf 1728707) (lf 1135039058432458864) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 7527091332868290822190) (lf 1990891) (lf 1990891)) (node (lf 136905775538359) (lf 138002668584980) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 22542605918217) (lf 136347495194640) (lf 9076861042636729712710) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 963870381587218448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751456828358694338600) (lf 9298077846437966217268) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 1720444884832075870) (lf 140750642700356) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 97318524510375) (lf 1116988373152940067) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750363153) (lf 6715425583125804515368) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855504637150434525356) (lf 1135017065582280776) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3162391) (lf 140750776483848) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1044913185855029262) (lf 1138823)) (node (lf 132503030833321) (lf 1116999922052169780) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 7896107275837910876200) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 963882476886474828) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13758472325) (lf 3359063) (lf 1062958370958917654) (lf 13758472325)) (node (lf 1007677) (lf 138546787237955) (lf 1007677) (lf 1007677)) (node (lf 14832804045) (lf 900814488709169196) (lf 14832804045) (lf 14832804045)) (node (lf 68727597867061) (lf 137999849668616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29140078370853) (lf 3408255) (lf 1044949474571255888) (lf 29140078370853)) (node (lf 1630279) (lf 92365419511824) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 95663954706478) (lf 15638241445) (lf 15638241445)) (node (lf 66528440393833) (lf 138000521789476) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127555161366692) (lf 92369916117032) (lf 127555161366692) (lf 127555161366692)) (node (lf 112713566560397) (lf 1144026463994478608) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579047833768) (lf 7896107283534492270646) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 1157564759124410608) (lf 1130534364192292972) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 1107963581578018830) (lf 4630618117)) (node (lf 1482805) (lf 1135007169977434147) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 92365419823144) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856913489) (lf 116554675683406) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95667109314694) (lf 3162467) (lf 936845490522816548) (lf 95667109314694)) (node (lf 499757) (lf 1144030866671910996) (lf 499757) (lf 499757)) (node (lf 1040479) (lf 1116987273641574444) (lf 1040479) (lf 1040479)) (node (lf 139104664461525) (lf 138000521592844) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526040113757855906) (lf 98966985670672) (lf 140750776483896) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 1135001672419213328) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 1116988373153349678) (lf 7986798663) (lf 7986798663)) (node (lf 17249018101) (lf 140754334040102) (lf 17249018101) (lf 17249018101))) (node (node (lf 59926403915789) (lf 918841537910636588) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 1117010363385823248) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478797) (lf 100062001217590) (lf 68726792478797) (lf 68726792478797)) (node (lf 3449251) (lf 96768029392904) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 114354578456596) (lf 4765048839)) (node (lf 134153036538020) (lf 112161125417036) (lf 134153036538020) (lf 134153036538020)) (node (lf 2040023) (lf 9150666016837537234984) (lf 2040023) (lf 2040023)) (node (lf 132507191877809) (lf 1135043453861691470) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122323) (lf 3162479) (lf 1153055656032239652) (lf 46732801122323)) (node (lf 21475328056) (lf 136350381572192) (lf 21475328056) (lf 21475328056)) (node (lf 876611) (lf 1135001672419639340) (lf 876611) (lf 876611)) (node (lf 69827109511223) (lf 1130517865209397262) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 127004935774343) (lf 117653515821072) (lf 9076689904751377694788) (lf 127004935774343)) (node (lf 14027399367) (lf 98961281417232) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642341) (lf 9371765743541136310324) (lf 66528037642341) (lf 66528037642341)) (node (lf 114852565098911132447113276) (lf 138004682096696) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6936768500368374268044) (lf 1144008874291871788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412361) (lf 7527046293573482151976) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 9150666024534118629430) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326223) (lf 17181310984) (lf 3326223) (lf 3326223)))) (node (node (node (lf 5033287691) (lf 3293515) (lf 1044926379994693654) (lf 5033287691)) (node (lf 135252682399922) (lf 1144026463994478659) (lf 135252682399922) (lf 135252682399922)) (node (lf 1810635) (lf 810742496161595436) (lf 1810635) (lf 1810635)) (node (lf 9445818463007429755056) (lf 1135024762163822678) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14765490316) (lf 3277175) (lf 114361021104184) (lf 14765490316)) (node (lf 46734412128261) (lf 1144046255204073539) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 819750796135940142) (lf 1990819) (lf 1990819)) (node (lf 136905775440087) (lf 138005084798996) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 57727112241161) (lf 138546786885648) (lf 1153052360450097232) (lf 57727112241161)) (node (lf 1053954476615417994) (lf 1135007169977434128) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404873) (lf 98962489589812) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304358953151) (lf 1130533262130511942) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 97318524477583) (lf 1135002771931029550) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 7822230227550390878248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 1117002666804510792) (lf 1957999) (lf 1957999)) (node (lf 3326231) (lf 1108015258624950280) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 140749300662284) (lf 155653)) (node (lf 131403384971431) (lf 918833290969448500) (lf 131403384971431) (lf 131403384971431)) (node (lf 16107839688) (lf 819747496393097256) (lf 16107839688) (lf 16107839688)) (node (lf 69826572574767) (lf 112156629123148) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1155085) (lf 3359055) (lf 107763951239190) (lf 1155085)) (node (lf 66524279136309) (lf 117660831105102) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728715) (lf 9297969755648862617644) (lf 1728715) (lf 1728715)) (node (lf 16443662515) (lf 1135039055815114848) (lf 16443662515) (lf 16443662515))) (node (node (lf 157236471185422) (lf 3449251) (lf 135251742343224) (lf 157236471185422)) (node (lf 97926681079912863791333380) (lf 1144052852273938499) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 900815589428756526) (lf 7047258181) (lf 7047258181)) (node (lf 140204310323415) (lf 16844783638) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10920724715757726105608) (lf 139648916504592) (lf 1153056760107286632) (lf 10920724715757726105608)) (node (lf 59928820162573) (lf 1080973869248479248) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 954862083492184116) (lf 132506789388457) (lf 132506789388457)) (node (lf 140203773386943) (lf 1130531063778312272) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335435) (lf 3326251) (lf 1153011674090078222) (lf 1335435)) (node (lf 1466419) (lf 107214598160438) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 9371846801737359360040) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773485231) (lf 1080976068271931468) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140973575) (lf 3440987) (lf 140751447654422) (lf 1140973575)) (node (lf 1548459) (lf 963886874261880899) (lf 1548459) (lf 1548459)) (node (lf 2072797) (lf 918828887218683948) (lf 2072797) (lf 2072797)) (node (lf 112434528969722038816768052) (lf 138002668584968) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88253503491431971867082756) (lf 10939383875) (lf 140753327489132) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 783720896249823248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 7896161322331974303790) (lf 16443547813) (lf 16443547813)) (node (lf 13872496543863466164280) (lf 140754334023716) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7181033515) (lf 1080956277062172707) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323533) (lf 136347495546896) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960491) (lf 9371846809433940754486) (lf 7449960491) (lf 7449960491)) (node (lf 3162371) (lf 1130537662861443182) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 1153035863346249742) (lf 13221601413)) (node (lf 64325255864357) (lf 109964249645128) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134471) (lf 954855486422417448) (lf 14430134471) (lf 14430134471)) (node (lf 1657386792662138960) (lf 117654187327566) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 95667109314694) (lf 3457381) (lf 140748494667812) (lf 95667109314694)) (node (lf 12685058221) (lf 1080981571400237142) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 8855392013067104190508) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9298276040563618513076) (lf 1130531059214909452) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 30239724216359) (lf 107214597963792) (lf 140753058463800) (lf 30239724216359)) (node (lf 57729796874309) (lf 918829986595848208) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9372026949020989390894) (lf 15638257863) (lf 15638257863)) (node (lf 1024123) (lf 138004279984232) (lf 1024123) (lf 1024123))) (node (node (lf 11068532865973856010252) (lf 963877534184423468) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028197523471) (lf 138546787385360) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 954863183003811894) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178761) (lf 140748494503944) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541129293831) (lf 3260741) (lf 1044943972181000212) (lf 22541129293831)) (node (lf 65424767508503) (lf 963882476215304259) (lf 65424767508503) (lf 65424767508503)) (node (lf 136353804878024) (lf 7527055302971760164908) (lf 136353804878024) (lf 136353804878024)) (node (lf 141303419347121) (lf 1080980466318442580) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981059645083369476) (lf 3342703) (lf 1044926379994841126) (lf 10182981059645083369476)) (node (lf 565315) (lf 138546787385411) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 9372062976718496792620) (lf 1990885) (lf 1990885)) (node (lf 69826975260727) (lf 16844505108) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6715398561535624495238) (lf 10939531280) (lf 9076861041537218084932) (lf 6715398561535624495238)) (node (lf 15638012101) (lf 1116991671687872528) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 9371846808334429126708) (lf 66528037642313) (lf 66528037642313)) (node (lf 9445872513900345131196) (lf 1130512371275055172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 25841409253391) (lf 95668451000366) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 9371720700947792756776) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 918844280381472840) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522833) (lf 17180327944) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 1153051256375050252) (lf 286739)) (node (lf 8781442908838841073806) (lf 954870335466537012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151123) (lf 8855256902879259574312) (lf 5839151123) (lf 5839151123)) (node (lf 61030076637231) (lf 1144026463994495052) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 42334217707533) (lf 3211601) (lf 108856349229078) (lf 42334217707533)) (node (lf 3825639465) (lf 13087014990) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 7822239236948668891180) (lf 1810525) (lf 1810525)) (node (lf 9224480056519836713138) (lf 1144052852273938528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 352291) (lf 3375485) (lf 1044942877501489220) (lf 352291)) (node (lf 125907840344261) (lf 810740295393411088) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 918829987938271278) (lf 7852564549) (lf 7852564549)) (node (lf 9372063017957968363734) (lf 138004279394326) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 128104447402149) (lf 774711505823563816) (lf 1153055660998295662) (lf 128104447402149)) (node (lf 100344237589254090412032012) (lf 112155421147152) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 1080962874132398132) (lf 136905372803241) (lf 136905372803241)) (node (lf 9445881521099197104318) (lf 1130538760359821392) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 96766553161742) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 963877534855512118) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443416773) (lf 918826689403387944) (lf 16443416773) (lf 16443416773)) (node (lf 1080995317913796782) (lf 9150666036628746534988) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43433863553039) (lf 3375457) (lf 747687701855387684) (lf 43433863553039)) (node (lf 2056383) (lf 116561319559252) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 9150503889449974857772) (lf 8523620447) (lf 8523620447)) (node (lf 139104664576181) (lf 138005084798984) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413531813) (lf 107213658325008) (lf 891820483057057848) (lf 99517413531813)) (node (lf 1035945575462789314) (lf 918828887084204048) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 9298113871936450363438) (lf 7449944167) (lf 7449944167)) (node (lf 141303956300021) (lf 1130512369261789222) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 11745452171) (lf 1135014319756378152) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 116554675683344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 918834385984782390) (lf 15906726059) (lf 15906726059)) (node (lf 3252619) (lf 140754334679156) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 1153052356020912142) (lf 1543577607)) (node (lf 93091568025198314593337364) (lf 109964249792584) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 963862685677174824) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107217) (lf 1144031961552699470) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361882121) (lf 3260777) (lf 8707800041680603316260) (lf 44531361882121)) (node (lf 16980091053) (lf 1144031961552699459) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 963864884700430380) (lf 876645) (lf 876645)) (node (lf 9298276040562678857908) (lf 140754333827084) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88859811120682653817520134) (lf 112163272884240) (lf 1099009158747635768) (lf 88859811120682653817520134)) (node (lf 12101532530700077023300) (lf 95663954444304) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911015) (lf 7527091336166825705524) (lf 16040911015) (lf 16040911015)) (node (lf 2089211) (lf 138005219508342) (lf 2089211) (lf 2089211))) (node (node (lf 95119232770189) (lf 107213927219244) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 1144046255204073488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 8855401025763917086774) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326217) (lf 1044926379994693640) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205138888510980100) (lf 3211591) (lf 891802890870751254) (lf 9740205138888510980100)) (node (lf 11437512781245968695334) (lf 1080976068271767587) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1007709) (lf 783720899605282860) (lf 1007709) (lf 1007709)) (node (lf 132506789224625) (lf 9150666041026793046100) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832446984211) (lf 3482023) (lf 8560181054193896308774) (lf 47832446984211)) (node (lf 1614019) (lf 139651063988320) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 810743596881182766) (lf 1990887) (lf 1990887)) (node (lf 113039213253971786519593046) (lf 16844783636) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 8486322024707295297670) (lf 131952334995472) (lf 9003056051943247773766) (lf 8486322024707295297670)) (node (lf 5302231115) (lf 918834384642424848) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820872) (lf 918833286473154612) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 2089087) (lf 1130534361507938372) (lf 2089087) (lf 2089087))) (node (node (lf 1360147563759878182) (lf 95668451147822) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 53331750395921) (lf 783718700582027304) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127393965) (lf 109957605867592) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277077) (lf 1044943972181000200) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 882783596853772302) (lf 1204357)) (node (lf 97318524526761) (lf 98962489499700) (lf 97318524526761) (lf 97318524526761)) (node (lf 16309215443) (lf 7527172394363048755240) (lf 16309215443) (lf 16309215443)) (node (lf 110621361578709332567638062) (lf 9150539935839179931724) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11610988683) (lf 3424597) (lf 891820483057057814) (lf 11610988683)) (node (lf 11511308765289750364200) (lf 136347495546947) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6241820749) (lf 9150404810258172526636) (lf 6241820749) (lf 6241820749)) (node (lf 68727329415221) (lf 16844488712) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1400995) (lf 3539325) (lf 1044943977013116998) (lf 1400995)) (node (lf 8412634141899923931268) (lf 92364211552272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 9371864819434403758126) (lf 15906709733) (lf 15906709733)) (node (lf 9372063017957162926262) (lf 138005219033110) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1044931881915957412) (lf 900827139132686376) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724082885) (lf 1080976068271767568) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063144) (lf 9298239976024551850036) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 141304358969585) (lf 1130537662458789992) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 1098975075632054286) (lf 2483101701)) (node (lf 12282388627) (lf 107214598307894) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 9371864816135868874792) (lf 65426781003799) (lf 65426781003799)) (node (lf 1974385) (lf 9372062994310682837068) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 3490145) (lf 1153012775078117412) (lf 5301723143)) (node (lf 1126004373065187498) (lf 1135023662652096579) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778327) (lf 963864884029276204) (lf 778327) (lf 778327)) (node (lf 139104933028021) (lf 137998104690700) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99517413499013) (lf 95660598910992) (lf 140750642249784) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 94564442800144) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 9150548926545760272430) (lf 7986864231) (lf 7986864231)) (node (lf 17249018103) (lf 1130534359494672422) (lf 17249018103) (lf 17249018103))) (node (node (lf 1417261) (lf 810742501865848876) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1144030862041055248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 9371864823832450269238) (lf 1941613) (lf 1941613)) (node (lf 3326211) (lf 91262015422472) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 91263223513108) (lf 4764852231)) (node (lf 134153036538034) (lf 1135017070347386952) (lf 134153036538034) (lf 134153036538034)) (node (lf 1761493) (lf 1116985074618466344) (lf 1761493) (lf 1761493)) (node (lf 132507192074417) (lf 139646433230926) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1225023080250834952) (lf 3178861) (lf 1153035864822644772) (lf 1225023080250834952)) (node (lf 17114325167) (lf 131948912312387) (lf 17114325167) (lf 17114325167)) (node (lf 876647) (lf 9371909854331165917228) (lf 876647) (lf 876647)) (node (lf 66528440377399) (lf 138000521609230) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 127005338443943) (lf 116559171977232) (lf 7674737355146901635140) (lf 127005338443943)) (node (lf 114912455614661) (lf 1144009971319816208) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 819754094670823476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 14020088513050675347516) (lf 138002668585016) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103915728511117) (lf 1135001675037114412) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 6641602578033813061672) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 1116992771199860790) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162383) (lf 108863462883336) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152083120300036) (lf 3342663) (lf 882796790993436694) (lf 9740205152083120300036)) (node (lf 135802505322663) (lf 1135019264605519939) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844770111562) (lf 9371729710346070769708) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8892402629997261095088) (lf 9372081013107238862932) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777044238822162438) (lf 3342709) (lf 1153055656166457382) (lf 10256777044238822162438)) (node (lf 1613893) (lf 1135039055815114819) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 819750794927980590) (lf 1925315) (lf 1925315)) (node (lf 140204444672231) (lf 138004279394324) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 57727112241189) (lf 136350381572112) (lf 1153049061915164752) (lf 57727112241189)) (node (lf 15772262603) (lf 100062001020944) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487591464) (lf 9371864822732938641460) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 14093884496544902529118) (lf 140754334285892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 97318524510351) (lf 1116988376039227438) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843385361) (lf 7379508369780556333096) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368015970476) (lf 1144024264971239496) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3211543) (lf 1044949469739221000) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1071934784021905422) (lf 1204359)) (node (lf 97318457409704) (lf 1135006073083625524) (lf 97318457409704) (lf 97318457409704)) (node (lf 46734814781461) (lf 900812290893873192) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192090799) (lf 8855401037858544992332) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758734477) (lf 3424599) (lf 1071965570347876374) (lf 13758734477)) (node (lf 417835) (lf 138551552344142) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 900814489917128748) (lf 16980353237) (lf 16980353237)) (node (lf 66528305913909) (lf 16845766664) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139809902597) (lf 3441023) (lf 1098992670099800144) (lf 29139809902597)) (node (lf 47834058006599) (lf 1080956277062172688) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 1080959575597367342) (lf 16443613413) (lf 16443613413)) (node (lf 66528440393785) (lf 137999715598372) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1400875) (lf 107213658636328) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 116553870327824) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052578913616040) (lf 900819987475267638) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 141304291885304) (lf 1130537662727225452) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 140747018272782) (lf 2483200005)) (node (lf 31339638579221) (lf 1135007172595253302) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672326) (lf 1080956277062484008) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 62129722695761) (lf 1080980466318344270) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597698182) (lf 3195235) (lf 1044931881579905060) (lf 9597698182)) (node (lf 1024061) (lf 117658683703382) (lf 1024061) (lf 1024061)) (node (lf 17114587351) (lf 1135001672419491884) (lf 17114587351) (lf 17114587351)) (node (lf 139104664461493) (lf 137998104985612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412490009117514285188) (lf 98960543219728) (lf 1098992666072973368) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 1144008871808172048) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1135002771931267118) (lf 7986798631) (lf 7986798631)) (node (lf 16712114409) (lf 16845766712) (lf 16712114409) (lf 16712114409))) (node (node (lf 11068316684945203691532) (lf 94568939372588) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028331806735) (lf 1135024762163740688) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478765) (lf 1080963973643878454) (lf 68726792478765) (lf 68726792478765)) (node (lf 3482023) (lf 90163711868936) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 134148203675668) (lf 11208351879)) (node (lf 1499191) (lf 112155421147203) (lf 1499191) (lf 1499191)) (node (lf 16711852233) (lf 9298239969427482083368) (lf 16711852233) (lf 16711852233)) (node (lf 141303419347177) (lf 1144050653250650190) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801122309) (lf 3211631) (lf 96768163774502) (lf 46732801122309)) (node (lf 21475328056) (lf 136347495694403) (lf 21475328056) (lf 21475328056)) (node (lf 942147) (lf 1144008871808598060) (lf 942147) (lf 942147)) (node (lf 66528440279127) (lf 1130531059349127182) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 100617059360903) (lf 117658683621392) (lf 1153030369411907652) (lf 100617059360903)) (node (lf 128107132035271) (lf 954862082686615568) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129454227529) (lf 7896107282434980642868) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304224719085) (lf 138005084799032) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8707709976289488486564) (lf 1144021519279570988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523123217) (lf 7822194198753371848744) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091621) (lf 9298239977124063477814) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375377) (lf 107756703383560) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597722763) (lf 3391821) (lf 1062940778772611094) (lf 9597722763)) (node (lf 135252212596902) (lf 1144026468625399884) (lf 135252212596902) (lf 135252212596902)) (node (lf 2056413) (lf 7822230229749414133804) (lf 2056413) (lf 2056413)) (node (lf 1990771) (lf 1144031961552781398) (lf 1990771) (lf 1990771))) (node (node (lf 19193315342) (lf 3342711) (lf 127555160834104) (lf 19193315342)) (node (lf 55530505150469) (lf 1135043458626453624) (lf 55530505150469) (lf 55530505150469)) (node (lf 8929278100447367282850) (lf 8855256906177794457646) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 136905775440055) (lf 138005219033108) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 31338833158153) (lf 138549404860432) (lf 1153055658985029712) (lf 31338833158153)) (node (lf 1679437) (lf 1144014369366392848) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1080962874132250676) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304358887647) (lf 1130534361642156102) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 131403519221927) (lf 1144009973803499566) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178579145) (lf 810740298346299432) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 1144024264971386952) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359007) (lf 140753326931976) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 140746884055052) (lf 90119)) (node (lf 131403384938639) (lf 98961281540148) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422757064) (lf 7822239234749645635624) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856700463) (lf 1080976068271784012) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 24740152582155) (lf 3457359) (lf 108863462883350) (lf 24740152582155)) (node (lf 3825655849) (lf 6443089955) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 7379517379178834346028) (lf 2056403) (lf 2056403)) (node (lf 16577880275) (lf 1144046255204073568) (lf 16577880275) (lf 16577880275))) (node (node (lf 1335331) (lf 3539321) (lf 17181311032) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 1144052856904466556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 918829986730311726) (lf 7047258149) (lf 7047258149)) (node (lf 140204310323383) (lf 138001863180310) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10920940896786378440740) (lf 139646432993296) (lf 9076870070726705397868) (lf 10920940896786378440740)) (node (lf 59929625468997) (lf 1117002666804314128) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835899561) (lf 9150539922645040398388) (lf 136904835899561) (lf 136904835899561)) (node (lf 9445881521099734106334) (lf 1130533262801600592) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597579) (lf 3375405) (lf 747675607227482126) (lf 1597579)) (node (lf 3691421747) (lf 954863182198366262) (lf 3691421747) (lf 3691421747)) (node (lf 16443416787) (lf 918826688195428392) (lf 16443416787) (lf 16443416787)) (node (lf 140203773452463) (lf 1117004865827766348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25839664226311) (lf 3473755) (lf 140753058463766) (lf 25839664226311)) (node (lf 2056381) (lf 963886881576763476) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 7822338316140471222316) (lf 1826911) (lf 1826911)) (node (lf 139104933028083) (lf 138004279394312) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88255274378863047984037892) (lf 131952334995523) (lf 140753461706862) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 810742494416699408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 954858784957300782) (lf 15369543845) (lf 15369543845)) (node (lf 1693419988264583224) (lf 138000521805862) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 90068884478223274941366282) (lf 1080971124227833896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306960629957) (lf 138546787237904) (lf 130306960629957) (lf 130306960629957)) (node (lf 109412288176133265261412394) (lf 918834384776822838) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3187075) (lf 1130538762373087342) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3309881) (lf 1153049057485979662) (lf 13221798021)) (node (lf 64325255864341) (lf 954873085252239432) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650899) (lf 8855392010868080934952) (lf 16577650899) (lf 16577650899)) (node (lf 1657386792527921232) (lf 1080981565829988430) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9346855575561) (lf 3178857) (lf 7674728330355460833316) (lf 9346855575561)) (node (lf 1548469) (lf 1117010363385823299) (lf 1548469) (lf 1548469)) (node (lf 193520556818512) (lf 9150539918246993887276) (lf 193520556818512) (lf 193520556818512)) (node (lf 9298276040563618382004) (lf 1130533258238197772) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88858040197222780681601030) (lf 109964249595920) (lf 1099008059235991608) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 95662746484752) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 9372062977818008420398) (lf 15638257831) (lf 15638257831)) (node (lf 1040507) (lf 138004548419692) (lf 1040507) (lf 1040507))) (node (node (lf 97318390292645) (lf 94564442800163) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465414) (lf 139646433230864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 9150539923744552026166) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211529) (lf 96768163627016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133315338247) (lf 3293509) (lf 140751447654420) (lf 40133315338247)) (node (lf 30239992635415) (lf 112161125564492) (lf 30239992635415) (lf 30239992635415)) (node (lf 778333) (lf 783720898397323308) (lf 778333) (lf 778333)) (node (lf 132507057660081) (lf 1117009263874277460) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1243039680132456452) (lf 3375473) (lf 1098969576328593446) (lf 1243039680132456452)) (node (lf 581699) (lf 138551552344160) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 9372080991117006307372) (lf 1876163) (lf 1876163)) (node (lf 65428660084791) (lf 137999715434516) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 8486322024707362447522) (lf 6442999824) (lf 1153055658179723332) (lf 8486322024707362447522)) (node (lf 15638077641) (lf 1135006070465789968) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642281) (lf 918833285265195060) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445872513900345000124) (lf 1130517868833275972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 61026049810471) (lf 107214061289518) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418185) (lf 7379481348182792060968) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 918844281589432392) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178773) (lf 936856480001851400) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 738668406630432782) (lf 77978150488493595035746308)) (node (lf 8781505959783715651726) (lf 963869282075697204) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 9150404808059149271080) (lf 14430150867) (lf 14430150867)) (node (lf 69826438094895) (lf 7896161338824648720460) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9887652990688889487364) (lf 3244369) (lf 114354578456598) (lf 9887652990688889487364)) (node (lf 8120639541) (lf 131952334995534) (lf 8120639541) (lf 8120639541)) (node (lf 6510321749) (lf 7896026213243641315372) (lf 6510321749) (lf 6510321749)) (node (lf 2007157) (lf 9298276037806919712880) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 3391869) (lf 1098986073030033476) (lf 417827)) (node (lf 125908377215173) (lf 819747494782369808) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 8855355985369596788782) (lf 7852564517) (lf 7852564517)) (node (lf 9372063017957968363702) (lf 138004547862550) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 128104984289447) (lf 819747502097350696) (lf 1153056760912593012) (lf 128104984289447)) (node (lf 100344827885064449117683724) (lf 954875276826345488) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789159081) (lf 1116991671688233012) (lf 132506789159081) (lf 132506789159081)) (node (lf 9408965512754617893054) (lf 140754334384208) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3359023) (lf 936845489046421518) (lf 1089541)) (node (lf 12282405043) (lf 100062001020963) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 8855355982071061905448) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144046262788374702) (lf 9298239989218691383372) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3154239499) (lf 3408225) (lf 7305658340891777351716) (lf 3154239499)) (node (lf 1466539) (lf 1080980466318344259) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 9298077842039919706156) (lf 794719) (lf 794719)) (node (lf 134706483601589) (lf 138005219033096) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125905692598437) (lf 94568939094032) (lf 936856480001851448) (lf 125905692598437)) (node (lf 963880284776317062) (lf 94563234840592) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 9371900848231422787630) (lf 7986815079) (lf 7986815079)) (node (lf 136905775554793) (lf 1130517866820010022) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15772016811) (lf 1144006672785104936) (lf 15772016811) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 1080980466318344208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 8855355989767643299894) (lf 16040943819) (lf 16040943819)) (node (lf 3260675) (lf 140754334695542) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 1153055654555844622) (lf 2617319431)) (node (lf 134702322573477) (lf 1080973874818842696) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951430) (lf 8855401018067335692328) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192107185) (lf 131948912312398) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1224988445433233416) (lf 3309929) (lf 8781587017975575740452) (lf 1224988445433233416)) (node (lf 2072765) (lf 1144031966183538774) (lf 2072765) (lf 2072765)) (node (lf 942181) (lf 8855401020266358947884) (lf 942181) (lf 942181)) (node (lf 2023543) (lf 137998238924814) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120685952352403462) (lf 10939383824) (lf 140753461166136) (lf 88859811120685952352403462)) (node (lf 12101424440460528091144) (lf 1080959575597105168) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577781959) (lf 819754093462863924) (lf 16577781959) (lf 16577781959)) (node (lf 2056435) (lf 17181925552) (lf 2056435) (lf 2056435))) (node (node (lf 103915728511141) (lf 1080971124496269356) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 1135043453861691408) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630630988) (lf 9298122883533751631926) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3178765) (lf 140748628738056) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605864921497911300) (lf 3227975) (lf 936838887815544854) (lf 79791760605864921497911300)) (node (lf 11437512781245968695318) (lf 1080976071694614604) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 778315) (lf 8855220876281263800364) (lf 778315) (lf 778315)) (node (lf 141303419117745) (lf 9298239993616737894484) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3691175943) (lf 3178869) (lf 1153035864956862502) (lf 3691175943)) (node (lf 1630403) (lf 1117024657037197379) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 9297969756748374245422) (lf 1892547) (lf 1892547)) (node (lf 113038991888536552793096246) (lf 138001863180308) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1384489) (lf 131948912074768) (lf 9076843028238220197958) (lf 1384489)) (node (lf 7181279307) (lf 100060793061392) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487820840) (lf 8855355988668131672116) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 1720444884832141422) (lf 1130537660042870852) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1360147563759878158) (lf 107214061436974) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 62127843418129) (lf 8855220874082240544808) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167116) (lf 1080973869248528456) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293461) (lf 1098987168514752520) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 891790796242731022) (lf 1335429)) (node (lf 132503030849709) (lf 107214464090164) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 900812289685913640) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332299202606) (lf 9298113888429124780108) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 13758472331) (lf 3473749) (lf 936857579513495574) (lf 13758472331)) (node (lf 499763) (lf 136352529055822) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 9297978762848117375020) (lf 8389369941) (lf 8389369941)) (node (lf 68727597867109) (lf 16844505096) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1466531) (lf 3359103) (lf 1107994371796418630) (lf 1466531)) (node (lf 8412670170696942895236) (lf 954855485616750608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 954858784151945262) (lf 16443580645) (lf 16443580645)) (node (lf 9372058511608756486326) (lf 17181925398) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127554691580068) (lf 918826688060915747) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724082829) (lf 1117004865827602448) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 9372026952319524274228) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 141304224751857) (lf 1130538761970434152) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 140749300678670) (lf 4630585349)) (node (lf 16308953267) (lf 1116992771199516707) (lf 16308953267) (lf 16308953267)) (node (lf 52232641372183) (lf 954855485617061928) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856946281) (lf 9372081008709192351820) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 3514795) (lf 96768029556772) (lf 5301985295)) (node (lf 1548349) (lf 1144030864524427348) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 94564443078700) (lf 8523604047) (lf 8523604047)) (node (lf 136905641205941) (lf 137998104707084) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125906229502117) (lf 95668450738192) (lf 1044943972181000248) (lf 125906229502117)) (node (lf 1646665) (lf 1080958476085461008) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 9371909855430677545006) (lf 7449927751) (lf 7449927751)) (node (lf 16712130793) (lf 1130537658029604902) (lf 16712130793) (lf 16712130793))) (node (node (lf 59926403964965) (lf 878301994438541356) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 117654187327504) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930667) (lf 954863182198456374) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 108856348950536) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 11811618836) (lf 2617434119)) (node (lf 134152566751396) (lf 1144024264971190339) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711868617) (lf 1134999473396383784) (lf 16711868617) (lf 16711868617)) (node (lf 141303419363537) (lf 1135039055815114830) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1543675923) (lf 3195245) (lf 1153049058962374692) (lf 1543675923)) (node (lf 139650796011694) (lf 131954482479200) (lf 139650796011694) (lf 139650796011694)) (node (lf 942183) (lf 1080958476085887020) (lf 942183) (lf 942183)) (node (lf 69827109511271) (lf 1130511268139532302) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 100616656707719) (lf 116553870237712) (lf 8560181070686570725444) (lf 100616656707719)) (node (lf 13490512069) (lf 819754091852234768) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 9150404814656219037748) (lf 1908841) (lf 1908841)) (node (lf 14020088513050675216444) (lf 138004279394360) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 130304007577741) (lf 1135001672419401772) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434573) (lf 6715389554328785485864) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873069) (lf 1135007169977778230) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211535) (lf 127555160834056) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138699) (lf 3457353) (lf 891803990382395414) (lf 1138699)) (node (lf 104465887019174) (lf 1135019269370642508) (lf 104465887019174) (lf 104465887019174)) (node (lf 1827037) (lf 7379508371979579588652) (lf 1827037) (lf 1827037)) (node (lf 9445818464107209818288) (lf 1080981565830070358) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1548429) (lf 3211639) (lf 107763951239224) (lf 1548429)) (node (lf 46734412161093) (lf 1135039060579942512) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 7822239238048180518958) (lf 1925283) (lf 1925283)) (node (lf 140204444672215) (lf 138004547862548) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 31338833174537) (lf 136347495456784) (lf 9076861048134287851600) (lf 31338833174537)) (node (lf 13758980235) (lf 1080963973643681808) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 954862082686828596) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304358953199) (lf 1130517868967493702) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 131403519221931) (lf 1135002771930857507) (lf 131403519221931) (lf 131403519221931)) (node (lf 62128917192721) (lf 7527082322370501181480) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298226494919463764140) (lf 963880277863219272) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3277079) (lf 140751447654408) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 140747017994254) (lf 1335431)) (node (lf 131953275027628) (lf 1144013272338382900) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327135043605) (lf 8855337967672552390696) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735783) (lf 9150548943038434689100) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891447050372) (lf 3490135) (lf 1098987168514752534) (lf 918828891447050372)) (node (lf 1414197357230571562) (lf 139648916504654) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 1810645) (lf 9150485875051465343020) (lf 1810645) (lf 1810645)) (node (lf 68727329300533) (lf 16844783624) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 55528894308389) (lf 3473791) (lf 140751448440912) (lf 55528894308389)) (node (lf 56630687948871) (lf 1116985074618007568) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 1116988373153202222) (lf 15906676933) (lf 15906676933)) (node (lf 66528440295481) (lf 936838890701586468) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3154485291) (lf 954870334661230632) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 117653516173328) (lf 121510062301381) (lf 121510062301381)) (node (lf 1925227) (lf 8855337975369133785142) (lf 1925227) (lf 1925227)) (node (lf 141304291885296) (lf 1108015258960576620) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 7674737325460087685134) (lf 4630683653)) (node (lf 64324987412517) (lf 1144021519950659638) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996332616565440534) (lf 1116985074618318888) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13577312605488510992464) (lf 1117009263874179150) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95667109314694) (lf 3228003) (lf 140749300858916) (lf 95667109314694)) (node (lf 4094074925) (lf 117654187327555) (lf 4094074925) (lf 4094074925)) (node (lf 17047478486) (lf 1144008871808450604) (lf 17047478486) (lf 17047478486)) (node (lf 139104664330421) (lf 1130511268005314572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526037914533249156) (lf 107214463729680) (lf 140751447654456) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 810743593928343568) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1144009971320225838) (lf 6912794663) (lf 6912794663)) (node (lf 17249018089) (lf 138001864065092) (lf 17249018089) (lf 17249018089))) (node (node (lf 11068532865973856059428) (lf 107213927071788) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 61028197556295) (lf 1144031961552699408) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722662989) (lf 1116992771199713334) (lf 62129722662989) (lf 62129722662989)) (node (lf 3514795) (lf 936838887815544840) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 17180327956) (lf 13355835527)) (node (lf 31339772796967) (lf 112163272900684) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745097) (lf 9372026945722454507560) (lf 1745097) (lf 1745097)) (node (lf 132507057856721) (lf 1144052852273938510) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243022085866012676) (lf 3244399) (lf 891809494383247398) (lf 1243022085866012676)) (node (lf 2621500) (lf 136352529055840) (lf 2621500) (lf 2621500)) (node (lf 106994141370981130044981282) (lf 9150666019036560490540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440279095) (lf 1130533258372415502) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 127005875364007) (lf 117653516083216) (lf 8560226106682844512324) (lf 127005875364007)) (node (lf 15638012103) (lf 963869282075574288) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227497) (lf 900818887963639860) (lf 62129454227497) (lf 62129454227497)) (node (lf 141304224719037) (lf 138005219033144) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8707709976289488486540) (lf 810743601377476654) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192783) (lf 774711501327269928) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 9372026953419035902006) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408145) (lf 108856349229064) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11476770955) (lf 3457357) (lf 1071947978161569814) (lf 11476770955)) (node (lf 135252682399910) (lf 116553870327875) (lf 135252682399910) (lf 135252682399910)) (node (lf 1827027) (lf 7896017206044386557996) (lf 1827027) (lf 1827027)) (node (lf 7986913395) (lf 9150666042126304673878) (lf 7986913395) (lf 7986913395))) (node (node (lf 157236471185422) (lf 3375481) (lf 129754184122424) (lf 157236471185422)) (node (lf 55531042021381) (lf 1144050655733727352) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 9150404811357684154414) (lf 1876069) (lf 1876069)) (node (lf 136905775308983) (lf 17181925396) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57728185999397) (lf 138546787147792) (lf 1153056758496673872) (lf 57728185999397)) (node (lf 59928551710789) (lf 918844280247222288) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 1116991671688085556) (lf 136904835915977) (lf 136904835915977)) (node (lf 140204310388959) (lf 1130537660177088582) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 105015240155279) (lf 819754091852234787) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027423944) (lf 9297969753449839362088) (lf 14027423944) (lf 14027423944)) (node (lf 62129856929839) (lf 9298276015816687157320) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408159) (lf 140753863868424) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p37420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421c025901703f6080c84c80cd212e019403380090002062c83685070ae623243d58809024e06d40dd821f0cce426a003c0cd009a013c02482ef000e41e42a9833508b213320ffc7b30fdd030e2a59028800f013c81f804d0092012c80880c3000e013c81f804d0096404483881ff0e32013c02680490f9e41ec839907d0e421c7c84090830896153c3e94007809e40fc02680490096404400380c2a0ff19bc2024007809e40fc026804b202241c40ff800720fb0124177827f0a9e112c19a40078092001c03382ef06b60cbc22d8da0a0eb196c317503f8092154c814c35b09994076336835d0b35406e22583328407044c2a3818f02d1020e04182030175133e37784cf0ae5405601180bca02708dc15a4c9b845e09e2433c2bd05bd211640788428f1f091c8684611836a087a1bbc2bb233105b63a6878e82cb2384422400784ba03340328067009a013c028804b00920024000800706ee425c80b9095210e41dc0fd811302da059427084eb0a5615442a3818b21424264836908d0a0e1c7c2b988c90f56202409381b50376404c84d437784ba0134027804b00921844844907906ee483a308c25d009a013c025804910ce41d4838901106aa13342a5854f20fe420c64d907d0186013c02680490f9e41ec032806703c6184438f907290cf013402580490aa6483c4339015210940661768111008e00b2809c3a10cce17ca807c39f07fd326e1d084018cce100246dc90b0fd122ee48488da90cf0d5426647a78a4e011c18a46118a6a002c00485010c6e16842b988c70f4e22ec46d84df0dca18421b5c8ab10cd001e003825d00ca019c026804f00a2012464d908720ee044c0b681650aa215342a3818b2142427484c906d06d6423264dc25d000e0134027804b0092483c0609010901f242c404436b8e3e0daa3e9c6810e251f3e1ae87b78a8a13321b5c52d0a0a002400091f30ae60234468812703f31edc40741f383f207cc15a4007800e0334026804f00960ddc0269088800f001c0328067009a013c028804b00921f3c3e9836b0802133433382190aa641f41c48c1486d7012c028804f009a0daa3e9d01703f641da3e7c04d009e014402490ae8f5b0bbc1974377a03207ec83c436b8f9e07ec1ad9016800f03340428007036a0bd412e804f00a2012c02484a323f60dac1d78377017a40fc814855302261eb40b5436b89460bd40328067009a014402587d3080a199c10c83b5183a305c1b584c9095648a23e9c04d009e01441fe82230f5a1f3e1ad90768f5b0df40328067009a012c0fe81fb031e062c80d901d201e404c8fa91f2899b0bbc19840938a96154c105400786fa0974066806500ce021400580070002128c049920d0f9e1f4c3d387ad11b6218c18284cb099a14142888c9b059603ea8fdc04d009e01440249089215f421c838922520470bbc9104c9b83c60134027805100960124811908923f6489464e8c9b080a13242558635100618448fe502389460bd485783af06ee02f481f90290226154c811816aa15f42bc5ec8219080942be1fe8223204641ec1ae8191215d408e0fd818b031e408a8fdc04d211201340259225193a123c25691fb1939486625784b9196d1ff690c87fca45717ec10752298792489e3de8802a3f703f448fd1fb0ff91f0e3fe87c3115a131a443c91f110d4896026805106b6421a911c2cf01f540560fd9014a443154c198521f822605b290ec1a9042a083a90dc49f01f5486648c88aca42f06a4107520d8016001c0008093241a0c0a90ac2ef0669484e8fc84c4a4230bbc2a98334a41f044c2a9816ca3eb0a148fa520d90c623e43e951f38a5a47ca3f6c7ed01c9221648c8884a4170394432920191c21fb22e7c00b0002142c18292010b9d236647c88d8a4131a0436152078e961da2902c90b10c1480e2a9816aa403236447c8862a3ff22b444dc919113547f61e687bd8f7a221a414c911105147ee3e188ad098947e68d588ae913f22dc44f51f78f7622728fac00b0012000428883050252219c455880c8f131d343c451f38016000428283050ae647c6430890b119147be34d82c10ead479e2d485f0922f479c3214839922e246441c51ed8352082a2cec4e10e1d166e2cd84e10b3947ae27084e30c5147a62a4870ea3cf245c48c88e691d71ef447551e5a33624328f1c28123c30abc10951df822a045c15a51dd8352077a8ccc7470c0646628edc74b059a17b43b551d98f7a1f8406847e3a38a0b6a3dfc85901a21efc3f151d7825a0b140ed51d5857a0aec65051d390a620ee488883aa3a30bc4179848a91d323a432351cf845e47228e6c0ab239712e48d451c983520b1415a51c78e8a0a3c34d82db0eaa47168d58852a38702dc5c051c1858a07840ef91bf825a08828dec22704dd46ee4848810a37302140684631a32a0b82317c62f09d618c28d0c0ab23410306060801b018546de42882daa36b248c42dc2db0f831f0442d48358f8220d28d9c7a71176137a8d7d1af0ee5247e476891ea36307bc8d7c91f106323b4418482f923220ba8d6c6430eb223a647491ab9222243a8d0c747234146a616f91a78206469642891a392321ff28d0c4b90c061dcc8cfc103233b2484402c8b71009466e48c8916a33312dc3b9919785be465648b891910a1464e1ef919189561312264c4af0201131e2648467098d) (ReplayFast.packedGroup 6 0x4a9c03787cb1156211c3e6884f258242c483788750e6e4b1c860825d052a1f1c48587a910c20b9c78f9221064e10dc2198a5118420d9422f90c718923154182848f06fe11d44518911115e1302528c23b21821cdc0a8905301ae091c06290d114a2145c340845f0d91031600780770162031481052c78a8e044c95a52c180a24a9c03787cd109e21d417392c1258b434c961d27d20dd4b0629f810b00a21cdc03987cb257e22ac12e881902994afe95b90baa577042c130814d2576204295bc5430a7e042c17387c70f9a1f2c95b890b109e22ac32a88bd10ea206486792bd0b4219f426f52bd85ce042c29f814d064e09742188712a56f14fc08582e70f8e1f343e5890b109e22ac45e887510320c9c0a5843103c64adc38952bb92121f1403952438eee14fc08582e724861c4427984310c560c9c0f192b990e64a940a552b789e619f431684df0b42433a95ad29302d54ace0fe8202a5631ccc86a52af84760a520eac1d51f7d495e085925683ab07543afc183218107560ea875f066e0d0c8648061216241bc95090d120a64ab48605283a506206a956c2610e42091c8469268a54300440108523085a0c5a3afd0cd00921d7c03090b120de14cc829803300e21f343e5884f1156234440c85730ae21c6431a8637219e4a8486a475f83aa4a9c86490cd00921d7a955c86b12121f14038475fa18214c4038927b0f9a1c6438f8721109e435486990d111a2148c21686810ae21b0c36486370ebe433c128822f24854a9e019905283ab433495390c0839307540e482b4a54f431c7df8349006e012495387190e3e1c8486a90d321a21a04955806100be112c2a790b120421c34299877724da07a486752ab9f7e060c8638349006e155c86483690a6201c417287c70f9a242c427886110ea0c1c193841b255310c423252a783060d2402492a721920184858906f021614cc130929b244a0532953c183069200dc93d52a59156206294cc873253215b2951c48107594a86085814d250a052c12e90d303c615243bb924309e618aa94fc1d7013e0df41d590c7006e0c1294ec01100361404866850503ae431c1d5809ea53714042b952999156233a94bd09f118d4a5627986c2a527063c85d5291848e0392947d24120414a365d28bc90c062f42945c52f03061bbc14a867d04761b22811c06120454a261728059067610ec438d27d10e203d2943c04d01ea0014038528584d649a2941c84f11a215ba940c33706ae15cc28290c6a4ff00d4018900290e3498c438527d8a7610ec193527ba4b2014493cc8cf24ef01c413fc8ab0f9509f613e82a904fd49d628b873d0b31425e0849096a4e71b0c11985f8a4d3042c93452718216098c0bc814d244a15d2937c8f90fb149b60858177029649ae9188070a4d314cc02b814ca4cf0bbc19652658216035c130814d01ea205c931c8e10fed096e02f8330826304c412bc25b0546095a901c06124054986225832ca4bf0af415c82bb1909497623e847705a61e2a92dc6f90fa51b36088804302711b1e25790868bf31b3427286c68beb17e427185f4905723b441552598a6215ca92bc81110d6052c056923aa4ab149c0a052538d021b12928c2d104ed493e1f183f707de38128d7c1ef0e8e46ba926c84f11a1492e03e80baa4931de4245524780fa027a38ac74d0e961e72388c71109da1c52922c26f123a20fe482883ea48715243bb870e8823104434648f1921623c2920c07d017948860289220a47f098c0a6523d803e13f291dc53f24730b9c192523785ce016c1935235845e0ad2919c1130a9a13f2918d1bb0f8948be9178b670d322d72917c69b0d3a2eca916c06f1013202448587c6a44b46ec463522185ce0c94037901590d624243e2401d803a4052906c34b067e3a8a8fec3df07ee2c528fdcf5d04863bea489c421122622564828894a35b1d148d6468789fa1d3c343848aa3eb0b9c085881110d605343708326a3e70d942c9490f8a8216523dcc90f0f7242be45784c292071c9c3ddc7bb1205428e15e8754a1430b94182509f921221aa093c109024d1d563a28754a13b1d1416087548d071d3c341509b85ca14141a283048d071a0c24550978486141c01e8128a11b0a5440889091081422635f8766a10f41e426150858e9a12f4384878aa10702dc08150818d761aac27e507f858617343ac507d857a124c254907b898a41e616f8393916a22dc42c438f871e11ac1c950738e961274359876aa0e312642e191aca0db110481fd1f710011da62508768a0531d2c3b387690d02147427e47ab801e1eac3d450178b5e0dea808c081072e027a3f7c74d0de21e2c23f868c8f6713143b985cfa33622b2033c2d502d9002628d818d0b2d001e066804d009e01440258049000e425c80b908720ee07ec101909900ce427483a908d00121c7c2e74009809a001c0288049009e41dc843804b202e07ec10190990226019c84e854d02d2033484b9075001214bc2e7d0a10eee428a033c04d000e014484380cd212e019c3d9908d0b9e41fc85145cf8e3201340288049009e41dc025901703f6080c84c8721213e428c1b0866f0f4642543a9875d21360e242d086370b9d1ece026800700a201240279077210e012c80b81fb0406426429680cd212e00243d990a28fa70b4c3c447b38cde0882004c04d000e0144024804f20ee)) (q (ReplayFast.packedGroup 6 0x4324837886f21820124953836508c6116422f90c720364a9c86082e70092151c82980d70fda434c21d826510e11fb682990c123ea357443290d111c2091c20f87eca3eb414c6ae90d10a1a107c1834d5d8a2e1a0436486c30e2608bc164825090df41bc7df90c910de430402492a71aba406e858900382ee01c491887f29abb43042a3927521a242ec8298257048e48fc39b845b21a610ec6ae486f82de41bc7df90c100924a9c03887cb115620643f9929321611fce13092be80cb01947df47d98226480a3d4c0730cfe1bbc970881a862f0bb418b44d3817249bc43740ed89c618b2062c5430b2901de48487f280cb432c06290c114a201dc03284d302ee03b2269d06f00ca01dc921804d00e21f2c455881909a203b685890bb0a8a13fc0c791f525b203b2268c4d3099602fe130814c80ef02fc864806509fe4a9c39e90d12182142428690cd218e0d941829003258242ec858817700ed0c1617680450fb103b618290cc817f02fc07692d6860b142c86340eda19202fc85d8051203502fe86490bb2566430203bc05100ca134c26884cb00e21f1c3e687cb0f8a242c42788ab12121ea443a8819064e0c148589257029a408405f8077001e03b48374305860a080a959d2a700a2019426984cb00e24acc3e690b1109e080c43a8304a567014403887cb11562064959814c80cb29440324073821601ca435c86b12121f1402892bca5670984837526ba54e49aa1d4c5a10ba101961d492d7075201940b790bb20360d7c91f501ba566433c2a3811302de05a40f190c925b64b1c182853720364332968c04d20dd490e2a282ef24854b0606390bb258640821d4c3a925824322961c1fb04050ea695383a8817f042c3e588ab103202fa1d4c3a900a24b0c03852cb85ce09ac93e92bf254b4a9443952c380a20b9c96190d2a03721cc2d088ab11c61864309876d0c6a1e8486a443780a201c21d4d01b2176150c1d4851523ea42c40278437254e013c03844378f8e1f343e5890b109e22ac45e8875103210dc91d52c990c2242c3e380708fb30eac18a43a98fb2406a1cdc3a90736122a95bc51925a5490e01b92ca8fb34a9c3ec90b1009e433485d80710f964adc455825d248502fe0a581e3017d1f663ec901ba1920bbc2a1835f20351f66089854300a24a4c0b487d9257b4a9c03847d980a21f34427887521760c1695992c7219e14dc91c40c5a1960c1452880c525ae03140b784ff0a8e1664860835f0fb1031652880c4a56b1bc427e52a98d0a0ad2062d2c1018947d60c786610b2909d61398275056903168648051018a151c2a190b121a64a9c95a806e818b432406290d300a24a9c03787cb115620648fa90b1257e098c86051f5a55213fc94991f4818b432402892a909fe134426592a7244201bc3e387cd0f96242c42788ab0f5221d440c83270862031485892bd0d024b22062c4ff23ea4a9c27f80c52593434428690c725a247ca062c4d309a21a04389815120de031406b9052a553433428590c705da4aa42a292c8a5534aa486452c38f9a213c43a92c2a553433428590c70a12434426884cb00a24a9c1b2842d00de1f34427887525520c9a182d0cb25aa0c12970c84f11f94b7e48588bd09bd4b763ae87a2a5b714540b791f482d7044c0b552d98a8a0d6428c8598a5ab4b0496a52d7a16205dc86052d58fb2430291fc59b0cd643523ecd0c900a20b9c0b78177216242ec089854702d24acc96381fb03c6433c8108537064a21ac437890911f21f143ec80b9000601b2182d0cb25820c1203ac10b009e01ce29e923e800301cc0008074a5a70d642c9443385ca00dc1834305860a10cc85852c58b5218b295ad0c10f96098c455924390324afa219c4332181183632485410c5910de29f810b0296078c173860c8867432429f8051257641ba182d0cb14a243048658547022610cc182825d25690c168648051254e01bc3e588ab108e1f3442788750f8e242c430830505ce4b149538515052a08ec21b90d1048e414a21bc681086d0c168648305218118362a192bd09e619f426f860d219e192431651f5a5a21652182c71900a20b9c953806f0f8e1f343e587c51216213c4558909117a21d440c83052162042c29f923b257e052c8fa825d21a6150c95e867d09be183486790d50c92490a182c051254e01bc3e3890b10c2151c953871905ce145496891f3218e0c1c182841b06fa4b4c869871d21a243543ae92950bdd4b4e2a392d1254e0b9c28a871923e6431c183841b21aa4b4c868841f20a54b4e340875d0d854b4632e90d48867432c9608432a56314f495890d2a59f042c0a681470a72078c86786510eee18ba966c1af05694b2e86392c986b20cc2960c54505de0d7c1984f1f8a6a184a219d0cd2192432c02892a700de1f2c45588191e3e097495f90b10a8e10cc38c87cd109e21d4173906f24fa434c9608537219e43543bb86510c5e05448f58594a583014486592a700de1f2c45588191e3e097495f90b12442432c2a38113258205a485d92c7a56607ec86783c520414b0694990ca886f1b2420d842d086d4afe085853f02993c7e219871900a24a9c03787cd109e21d4173906f24fa434c96392bf2161294639f90d4886f0c1c86344338866434c02892a700de1f34427887505ce4b0a219c737086614dc86790d50eee19443d0443380a2) (q (ReplayFast.packedGroup 6 0x231428944df9186137a450c8c109bd21ee45f84de88eb22a423a4879914a11d2426c8a708e9212e4508474906f228c23a437390f20dca412c87b06e50a7e426829e9047212c14f422d906e08b20d3c823034d208641081a6903f207c0d347af904a069a007c7af001d1e963d2800e8f631ec400747b58f6a003a864c53f00b60eec91c486f80aa21ba863c05b257d096e177825aa183044492a44118e9e104285dc05b2475405e17890168ed31d2c3b450838972420a84bc17f212d00262a3800881070174041468d8e9e1a320d9c11503651e1e3a687868f171d343c5478d8e9a1e320b4c11302d1059e089816686f70bc41bd41418222050209fc111027d04ee088813a827b044409e431385da0c4a18cc2ed063116ce3a885b28ecf1d2c3b347658e961d923b1c74b0ec50cce17783328473045c11c441985e6106209cc11102711dae3a5876a862b0bb418a431185da0c42858c05d258542161699084a0df018490747a785da1e9a829c4a123b540861d18314a0070abc15582788ff300b42778168829b14cc08587f902993efe31b856c865f0bbc218832e98a3152c26643058a3e0c1260dc2d1239d206e427881a817f05e405f4905a44a15c2468c4bd00cd22760bc92ac908f11d444e84408ff705e438f80730ff348942b947f1a52e15c23afc26525110756242844e80cb01947df875f1f7e4b440ea44cf8a9e498221cc061099907568608fbf20a600cc0ea833700ca0d2486383432192133c83780d7087210c422590d30a5e09943f880f50ff61fe442788ab11fa211c377867f21a2148c86a873b251510e60ea833700ca3efc1a190c92182414c1a490c720de24141768557066614ac2a7855321a609f4858819704ca23dc93290cb086a10e42308c0b180e123c2608893884221ae45788619222224a267c2ed00ca1c8438f90d121a64a84225854f06650cd601b807083ab3efc03281d5066a10c422590d320de430438f8265240614bc267430785ca0c1a19ac33525a23efa19ad0c1066a4af47df43359f7e4b4419a47cb8216053219ac7cb115620643e6884f11a20754177806520de218405f90b100c2154c19a833321a614bc94040bf821614cc05f4335866a0752430c7cb115620643e6884f11a20bbc03287190e421c7c86890d321aa153c921926b04ba433c934852d216201841998357218e14142b886350c6e4b748664325821621bc0f492b883ab4324860886b216241bc7df805100ca14c4173900325761fcc017927f1026206c485884f10c221d40ea832501564a3a435cfbf00a2019429882e710d641bc91f90c100ca4084869871f087631442318c1aa04348fc8608fbf00a242ec810884f0f9a4af2810c55102260194298887511a249340b4805d204221bc867926b253615d48668635258949ae03287190e42434486a86810eee1c3291fcfbf00a2019429882e7247e21ae218886b064d495e063806ea47f3efc028923f257949360fd81fd204221bc86741d5a1763efc032801b253a4a7c0ea524380ca1c6439087130d02434291fcfbf218241bc0328557032e014417387cd0f96213c455887511a2211c93e90d30aa248fc92c84ff0a06141486890c70e621a0421687130d920974957523f80ca155c0cb8fbf00a20b9c83787cd109e21d493e90d30aa2430438c872121a24354340870d0e261ddc0a890cf1f7e01443e6884f10ea21bc0609020a42314cc085814d1036213c267c8d111fa133a901c84f0f9a1fec94351f5806601c219ac54f05de0cd2865d0c105de019483789050666153c2a990d304fa1c7c1328c0e920b019403092a121624ab4868433580c20cd244ec89d120a2292846c05f242935762d487770c5129460309210917b47c492c48118f9a49342b847f7a46201aa3dbc81b09be213c461478f8b420cc630984df11ba242c45e432d80ae4992032d0cb14a20cc485890c11f7e013c865832d0a2e434403290d311ee414a032c06521961e3c2a282ef066e4982196d0c11f7e1e3c3db906f066242c4130805f204205dc027810b219615141778065066e16642c981930c6a195433090cf219a14e40f485a1029a206c4088817109e242447088e50f8a1fdc309832d086203d4055800500d51ea60bb804f0a7a1c743d447b78f1e019419b87b721950cc6865878f0a8a0bbc032833700c20cc23d9c4ad0f65003629a800c91ef091c38e88de91af242c46b478f8f1e294486548df82ee1fb6131908d00e51f5648487d48fd323e446f478f9f7e432447b90b120de432c032833d218e43040bb92a70a7e016c3f9881312161fa43f6905324ca035c218843b21a6150c6ae878f01bd23d640d86a5109e23d247bd0cb0a8e019419b90bb031e166428c90c7067a3efa424c91910920a7a006c5a10dde23dc47e890b109e22f43fd84df001a03d23f8c265085a1fb486887f10cfe1c7442788fd0ddd1fb620d842d20a6434406b929080cb432c03287ed00c242c47df906f0092008486091f5256209840bb810b0a8a05344088817121223843e287f700e24a1c01b8431218e0d6419651f5a16243040bb906f04c242ec8fa853d0a72434c86786552406431c01b80710f9622ac40c92cf21a9480e2a292b6a3eb05dc130810b24d605323f6c0650fda432a80dc2c504b121c6340870c89a70f14269886f8a6e0f1491c47ed9f7e) (ReplayFast.packedGroup 6 0x43cc438917706c64062438c031019a0ee4910486f866e080a1bac3750b651f56117827a86bb0ec406683831625000e7fd918b000600bc01a92ad21b1000e001918b0cda499404891871ff60d74879853910de1f1403883370faa45cc2a2825b0b2e412428d81e921b221c40a5486fa30e14e48a4809124610d768a48003231619b49328091230e3fec2a390b1209249bc03887c50f92427c0b2886f22e60d7480e87d90012165c38c825d21b2145c14a8245231149be2a383370faa166c004859722e61c6486c84ff0a2e1f648c4825d048a04a4422c845052949967fd804f009643cc858904881cb4994072518ba30e063c87985391ff6013c0c890d92292000c3368091231621c67fd8035103209fc40ac071066e10123eacffb25020cf40229164800702448c38ffb22ee000c0c8818f21b2452487980350a721f5419b834722ca011428c831720d2106c85480d704864a940729201102d1f568c380030f9f063c87985391ff6013c0c890d9006a4524048927e8c231844092436583c6237a001d1771ff6000c87990b12092032c3e78ffb2162412402585470122461c1b29165006e01bc3e2909f10de45cc1af820286cb011428c8365062e11842cc47cf9ff60cdc1a3834122ca45cc0228519062e4b6403087ce800702448c38ffb009e14e43ea904901960ef40f4814b102a2064937827f0172000c03547d5a30e14e47fd804f229202443ea901910e245cc1ac9165006e49fe03887c5246346ec8c5d2a5215121c68c38091077221c4854501982864524854827d202b098460147d59ff60cdc1a3834122ca45cc0228519062e405402f87cf88a623b2269c539009e032c0f4806f2462052a101c911231502468c38ffb012249fc8c084d30406402c02192b289a7004400a80131ff6448c3e79165068e134c33691768f9f3fec80c92b289a70cdc0b78ffb067a45cc2a285972292146c0be90d88407448c93f9181005e00447fd92b71ff642c4101904903c6012c03c80c709a645cc03687c50faa1f3a93fd2bd1ff502468c38ffb255e402c04892bf2562436419b816f1ff63e848a48177224643cc93f800900c219b48b9834122ed4ac69588ffaa02b3fec96c901d22ca0d1c8bb40919ff600c480a91732572412402580c700da1f1c3e287d10faa4afc7fd80c700f2012c04890d902e643cc89180610406078c3e7c0b9077a1f3c8bb40918a8a3fec018816f0a3604f40da809106fa4b048b2838322ee0d742cb866d22454b061ac8314a5733fec96092b923014b0602f816f1ff605ec879912303f64aee2a98168a02b3fec80a904925764afe8c092bd8306452295dcffb2573448c85892b7a1e605dc8a450158062031c80a52af9ff64abc959d0d9256305f48a452819ff60cdc1a0833d250140560259014a55f45240b78ffb0306448c8c092ad83a24a3a80ac86f202a01b23f8c7f124714a9e01f824302514a9602b82610f954a7e292813ea53b08bc168827aa5331384266529389c204f2948c2c523b94a3e28d813ca51721a40fc8128a51314148b25281a2ee459428c88c0a4ff151c28d927d82d605a409f8c1b027949ee293813ea4e3149c09e526d83a204f2935c659231549a619690a8a4cb480440552618746101a92ac33706ae0d6c8b291770c7624621dbc53302f6052a1d8c3b108f60eda45ec505117a242a47dc20711f54226844890aa49b1a9c27e50cd915a130a2d6c5ad23e5222e01d8383111522362618837115d222e1fd888d1116481484f90cca48708bc128523f8dde228c466523b846e1042912c1af09f9483e94c9238a40716c48f9c07f036547be1c0909aa3c70b4c15a51db8a0218f42b640bf80ae02fa8e7c5030e4215ca485c03b12154356286830692231cfc86a487184c22442397c5430e5e21c28decb5b051e2e922bbc88f10c515d62bb84cb0ae9238638f88e0a1ab19ac2cd50d3962a0f6c58d50d185a2478a867c3832141433685084cb2471432e39e842ea00303248005089a3e2246283fc9190a0a00fc4649205060d41c68d18100a04314c491c49198a0a15c2488d0bb254a431a485c3832135161e2c387370e7a1a3427e490983fa23ee2a6816891f3037c900800e91ef1fa430943338aa60cca476c54506652386299927091bf013c93648d3868649ea462c74520e11fee29987fa864b14dc19248c3809e237a460c2ed20411ea613187a8917f013c47b44d180ae134245bc05b259522d6173927c8fe7016c3f948ab8e8a41fa454c74b2111229e28c91f28eb71d143ad412b821204aa092c109024904a6084812886030b94180430385ca0c0a184c2e50611229614191bc829f042c0a741478216051a193c2e7064d052e085814a8293042c0a4476f8e8e1dba3bac7470ee91dc63a3877090bb1d148f747578e8a1d5a191c2e706450ca617383288eb31d143ac47738e8e1dca3f2c85d0fc9220645b88b4909f22dc44047af909e1eba3dac84f0f691f6e42787da8f9b213c3e64825915620923d8c8ab0f6121ce45588728a2723b4289487f91da21fa43bc8ed10ed2076476881c8fc323b43f04837922220da411c911104521f6488887c8b4f24642d3484b9232212a41ec9191079228e47088fa904323e4410488f91f2223a1b9c90b06e508b6485822c903f242c40f47d192161f423d2c9090f49169e46985a68a27)))) (q (q (ReplayFast.packedGroup 6 0x452400390f302ee00cc824804b072a132c1cf9177019601ac3e387c5101e46ec0a5912303c6023c10f81b500f20edc86c408fa4d6000a03ccffb20d200cc00390f3229205dc824804b019601ac3e387d1036a07448058079011d0e7e1ca84cb20d23fec8a4800721e605dc0199049009610e4891839f00e2237c3e381e30fa2203c10f81b5076e1fc486c43bf90a20b7a1dbc24302490e7e891906908720e5427f8ffb2292001c8798177006641240018337073e46042a086150b2e1f1c3e28191101e46ec86c84290486078c308439f866e13fc28285070a06459486c861723110e568348ffb2292001c879817700664124025839f22ee10e41df9181076e01ac03880c70692402c1ca9164876f001c87983bf23020e7c8bb912320d210e47fd91490066412402587c70f8a1f4440791bb212e0edc86c81e3043e06d43f8c1d1201601e4063808e877f0e7c8bb912320d210e47fd9149000e43cc0bb8033209218543e387c5101e46ec1df81e3085118567fd804b102910a600390f31ff605dc824804b085110e6001865b22450e7e8348ffb2292001c8798177006641240258003019601ac13f88cf073e18d48918655230214cc1a58570873f448c1cf91811ff641a4019800721e645240bb90490096032c03587c523761f1c40783bf03c610a60a3826121510efe110821f032206d409390d8873f3fec8348033000e43cc8a481772092012c065806b04fe233c3e291bb0a660d2c3e582890ae50e561b09260839f149c30a4169808a0c4a003c007224503b62938047063103960409016800f000c7fd800701ca195495f40e5800607f42a680ed000607f42a6816f02d200440b3816f1ff6000c7d0914902fa436409e813f039e071c11782b505a618ba003c00303fa001c8c0818f0caa0882003c0030a9a41247fd80e5000e0cdc1a1843922e5001e7fd804b000e402c1ca90d9006a01c21cacffb03160744021813d0a4e0cd48b240e5800607f42a68ffb2092012c7d087c5213e039486c818b02d2059c008806122e60d0c2989239077645dc32d90750c5a0b4c27185b1027a04fc0e7923481cb1f1c4079149212e41a2048c4f309c61b22001c0032151001e018804b24ad0006003800080070e547fd80e5201600c4048804d00e20efc86c8ffb009a0e54072900b230e000c8c0852d01221f1c13f9205119e10a48bb8871073e242c8b984ff0a0645948c4804724aa10b418b442984fe233c1df90d90fe218d421447f1872a461c00191810a5a02442b8891909fe140c8b2918906c2185e2168615808e0c5a214c7c7240a000c8c0840508520d849444429872a3fec072900b006218521dfcffb009a0e54072900b0062461c00191810a5a0244283839f22ee0efc2b8863508521f1c9028615880610141be836121424592214c091072a3fec072900b009a00c403843bf809a00c493c439f806214b4066863b102201ba1cac003230242a41ca90d90a0e10a21cacffb21520134072900b066e000c8c0834b22ee0d0c8b9834922ca0efc01880911f421e9c1ca839f09aa01ac3d687c523761852214c0e520160cdc00191811ff60d2c8bb834322e60d248b283bf00620244026806b1ff6000c8c0834922ca0d0c8b9834b22ee0cdc072900b006202447d087c70f8a203c8dd81290c2a185c21484d5072a133427084eb062a004c1bd4429873e10a4188852320d209248c44615800646048c38ffb00c2017c30a46179ff6000c8c0834322e60cdc3d64615a1e61f3c82444d58892111424543bf9ff63e84063904900be1eb480783ff089211141ca848a81cb000c8c080911ff60efc19b834b06860d248bb917322ca01141d186170f4e0c4c27f852321b2106c8c4803520d242a412480d701ca04a21dfd1231ff60efc0259049009e43cc02481fb24950efe0019181077e436428384d501223fec03887c7101e04a48a4824320d10efe26a80911ff60efc824804b00e20efc824861522450efe1df917300be490230acffb0096010c0019181230e1f1413f91bb119e185487987cf83d20eda30bc3550a1d18568c38003230214b404881d1031604f427f8525229215cc390918889ab13547fd43bf9ff60efc26ac03320d10efe1df91650c2a13548bb46159ff601448c38003230214b404883b9255648e226ac36107460ffa1e1c52d0c760ee43f843bf9ff6014404892c9000646042828ffb00a202148c3852d01223e7c03887c5213e48e419383bf07860ee426a40038006448a287c0451181135618390a1092a10241c8887f10990d66122835886bb145c39c85928407185426a8616800702448c38ffb24ca000c80580310406063c8a490f30a72143c1ae9049018e07a43fb814a86bb0cdc1ae917300be23b4218926920d10d7619b8ffb06820d748bb450fa30e1f3c10143638a2242821acc50f0251080e1ac820286bb19b4202435986ba43641b183371ff6000c805803124ca02448c380cd00de1f1c902886f06b24592437c511219d0d767fd8003201602448c3886f06ba14ac2a2917310e245dc1b3820286bb146c1ae91770cda165c1ae836386ce45da1aec36322ca3fec001900b01220f441ae436390de146c001900b0122461c7fd901906c645dc0668b1106b30d648b9901d8a6e21c21b1c66d06c6165a80cc86f0006402c04891871ff614ac2a2854722e6) (ReplayFast.packedGroup 6 0xf5499151af896e46ba80cc4bb20311f3e1638254876f00f41db4749809e1f3a2d3c7490b4d08b6087822c834f04340d347af821a1eba410c10d1041207e086881e86e70ba41b9482585d220929cfc215273d4e1e25d877086c70b249c3405b80820d8a003c05b000d4b0625292c0a4ff125c93f4395807e0e52267c2ef099d22d602c88b4a38f0af48e343a78a420e9a938c04724e14c2e252930a8667018419950c1808e43028c9d1230b9e464a9cfc2d50c4e05548f6539d89220fac26252d1a5a206f29cdc9150f82219a9ccc2c90d7e09529cbc15124a121c62598870a72b0aec16c43178622128c18b53938976468c8cd810104ca1dc29c8c4ad09854e3e11782c5183646fe8df8250a0db41b4080538d850e0b82308c1030c22034a9c5c4c32713173c3b8461785a2185a9c3c6b50ec9433e15782a3025a077283ac20b041e01f483a4fa1858a04b47d090cea70b0af47cf48fb87de03423efc0d10fba1f7c8d1887d11f6040a9c1d09f0fcd4e062f68768a6ff0b543118788a56b1bd495a537d8e2a3e3a12fc29d04be0b629bdc19f05b20a7c12fc25f03d50e9e02181d902810e661cc83a709154de6030835708960cca9bbc51d26754dd616a80c081ff12e491480fea6e700d428388d29f7f14047df535d8a864d729b8c5a926df152c314536d8eba1e629b5c52f0e3615ca9b4c05b07852416482814aa6cf09840a653658d661d9a1d0c3a10bdd4d8e13d906e864b016c192523d804248f2953d2a724ee2032953c511254d4d8628290a0a6bf0d549af5213a4261d629afc3a10f4d4d7639b8598a6b7010c9ad5359808e4d629adc52103b204f29acc1d325c14d5e19e9238a45b1444020922d024d4d5610080c0a6a7117c076535180be02f29a7c4bb02054d36280817b0ae14d2e2b691f112154aee03092ba905720ac42b5349a1064d1e8d191b6a03b0d0480e534584aa05028e1d1c3168518362d4860ca6871e443b34809901204929a0c5410c514cfe3e3806a9abb192c2a48d5c800300c4000533d80a20c9a99dc5a924650d8628f836107420c5299cc17d00e14cde0f48d06a66b098c5f9406d80a203340365333809a01aa998c5170e7a164a997c38906924282987c4af261d4cb6225827a9153127416488a88bbf05440cc45d58baa177c27e519f8926467a960c79725814cae3cb82cf094a4c2c90386a726414ca616e9327907e21522d7c7510b5e122a992c2ed05e20eb2991c49125714c862ee85d309f94c7e35686bd09f91b5625692c70b9e130a348c6d50d221c9a8d7c19f015a46ba98ec4ed09c21b228d7c60f235d4c6e10c815124a20664157865104154c6605583e10f86040a98bc4c701a21f963f288b8862f148c18b9315813603ea987c103038b1ff426141c1838a0a640e0515f84324c3a7fad15f1fea0cf48b45313868e0d147fc5311a2c23fa41a59162a61f0544106530d82ae09f2985c2cf0ecd4c26072848aa60f1294960530585764b0a981c52502814c060a9819284231bdc25e878a841b0844155820c9157124490988aaa5ff178c1d652fd8812212a97dc15104f9368631192f69ac31c2413d4d4b9b4235841448d4a9b430a3c1418da0a5f317e4894500382a2400c10550b1851e42c297bc2d50f194bd616d92f3a32a1dc28d8c60f23621dd2978c82f03d54bbe292813ca5db15440b352eb882e0362974c60525cf12ec3b952e58ace1caa87fd0ff0eba440a971c08503794b86290813c906b07bc41a83caa5bb12643ac489f8e4e227c3b8522b814248aa96dc6b504a54b4e96981eea5af42fc892813b8a4204ea96ac6f90f154b4e4028832a5a30a7412552cf905e07ba965c5250a421daa963c4ad10dd4b0e0cf81c2a5830b3c90352bf893222aa959c82910764aca95ec7950c46496a95cc36d07214ade2fc9150a567070c14e824c922f12dc48b52b1828648c2957c15d24a14ab624a864307220e3c2fe860106e20bec17c92ab8f622282944c5e10bae13f2940c4b321e549fe16086a10ead448e25c9122a4df0a3416d526b845e49a60968250a4cb18143b95261825a064a92bc22f04a949563f18756a4631b3c13e51e5897621ba8cfc2db231747143ac5189896a03cc370810504de461e41f8800a30315340b351778c460b54105805d041d45ce24c8756a2cb466c3b94413846a104c06c514982e64382483c7c1120d448e3018772a1e71b643b850d98a4204fa86ac5670c8d433e0968252a1631a7439350a9828a09b283bc36d079541d602e802ca0d3181448b50498bca481a48bc9170ee540668cf8770a02f1524386500f8a9e499a805c887078d3fee30787729cff1b6c3758e7e9f6b1dcc44383ca9f430abc0ee4f9f892e1a643ab48fb88de0e42476d1e50ead2306393889f8f762472427c84f1241225644a8420884f109c24548718dd61dc2437c6db0ee120d641a8888908b227c49048158a4a04ea408c7bb0e551fde1bd848a8fe3147436284f30bdd1f46367827a8c2f054410446158a3604ea308c7e11005165e2cb861100b601647da46118b2e3f2c02b8fb68b2f0134027805120ed132e1ac82451089001e29f814a8003000403840038006001c26582012245132e06080068873017c62844298ca6165a1cfc45924290e5620f90d4811f149c1b0850e80f3017447d404b808604f2003d0691ff6)) (q (ReplayFast.packedGroup 6 0x8bca2385170a36509aa23c4e105aa1e2497b84bd09ca1c4c11787cf09c20b543c492f7097a139438984ff066e14742928523288e088ca24c151032d511e8939121224a4a2c31b85cd19ad509e163825286431e8c97b84bd094e0c8416a878901fe0af4a13942905be21448d194470e26154446282130142040aa23c2330f9d509e97b84bd094e0c8416a8789057a1a3ca23870705be214442991a32356167c3aa85c51922509c666544785aa1e2434092f7097a50a43895443855e0a9491253bb82a6065a8d6d419118b0abc15282548b134f1c9f080ff066e23141be84630f46511c8d684ff061a510ca1f94512892514c11181330b124eeaa21c30d09fe0df419b944aa35b1e8c312862701fe0b543a685f1235a08cc381868128a2514c0fb9442a8a7449488385c519220a2466c54519d06374c144915108be1a6473254478f4623141be86250c4e17ec07f82d5057a0cdc3c5847f08ee12042539447289a46b427f830d05be214442b91a30fc223ac2cf94512893148428a9448a8a30ed41d6808507a2034432185c5289f02ac65b544d84661a32a23c2d50f16129c462837d0c4a189c07f8337288e46b427f830d2897149428b9449a516088c0fe8196a35b17c48d654478d1e0af435782df10a2214c8d191ab0b3e1d543ab85c5092e330aa21c2c7056951064e489cd09f950fe11787cea51742fc88391112242016c020817f251550de5698ad709f946b691e832109fa009456989c9151202f405585c5209523162fd80ff057a17d4a1b87a315a2493c4628cab0b8a46b424b845d1c2150de20182bd15a2493c462917927cb17146554ad19c4a4f3c66b47ef84661aa43f740ffa86603fa2cfd3d31c9d0c86a1f84b9151903fea20943701fd0c3e9e6875881ff0c3ca2083210f4617bc2cf832111a216d43a68c1b01fe129ca2340ff857a03fc16f885323564b743add1a901563812206c2c5093e03ec205c1d904ad0c862da82d5057a1d143a692f7080611dc25384bd1836472411283211c9e389407f836d01560f6408187ff1006208c3de85a507950c86162924f223e0c7e0eb80fa81ff1d1456a8ad11c9e38946e98e7706da02ac24c83d901e6040c07f87ff063e0c8443e91ab106e4f941c5875b081a102c01d80890a1a4aaaa20c30f288204dca2187a3288b1adc12b48d18dee2342a21c4e109ca0b543a692f70f1212f460d84630e25510618794410f4651043a682d524fa085416282bd1836477ca2182df10a2468ca2492b500ce129c25e9444a89306a42d98481288f1cd4033544582060404a1080ab01e63912a21c2bd15ae28d453589a3238b4b748e2938ca8830b543a681a9057a4bdc3c48481094e16cca1f94390aa2084c16f80a1234d50fe15e93d9151949f60d482c523da083c94881dd022601f402e812d026a49f48e484ef046200b2a1aca35050e268a187c30f28670b149dec4a327790c3e3129435061e17bc0e9851d04ad0c3e2fd9433061e50ec09b943d8a2e095aa1dc6250c4e0b543a69439858a47248ef823309f90c3e2fd94330c4a189c16282d5057a1d348e491df046613f409b830f04ae1a3c16f885323561d5c24c84971c2150ce15e9432a86b189431385fb05aa1d34a1a85ef286f147409b8256a86b06a416282bd03ba044409b91c9046613f4a19ca8d15ae29ac1f188c4a8634b4c841542f83d6099c07e542da346040aa15c08501f5175656d8adf0ba909669ad8258a7d31c1c9f45419841650641075429858e08bca12542781e60402a12c2d50e9a1c1c3819225a3be489415a5423844a0abc1368143042550860558dbaa83f010c94751b9a37203eaa0ec0c1280e40daa0dd41b279e0b847138e1110a646ac9c2541b857a336466187e32709506602e816aa82f2f7c9e78c2ca42f0b5490b541584660ad2a09c0a90205504642991ab10a2468c22c845f28224e146e285291cc150466ea8e790a5303cc07e430f861e1b04294540f815234eaa06c4e509c21c4a9d9d3b304b1502e5f690831875502672883d91c4d501e05494058156346aa01cd3b21063942a00c0ab18754ffe0228318a7fb0e9420153fb810a03529fcc09d1c494fde201924f223d4fd672793f381564fc625c810283930b1424f80fb039208cc2288712a7df15249f6c1ab0c594fae31384fca7d31c0c27e53e1a7c236429f3c08d27cb0f6495c53e38b9a4eba9f0c2bd239a35ea9efc6230b1e086433a53dd896a040a9edc6071af54f6605591a8a7af0b2c04e81dea7ab18941ba53d38156040a9e8c623042e19ca9e7c2bd257e4f3648a93cb8f820b7a9e3ce8d08c63a2c9e3885310cd4f262c793aaa78f0af48d58f9f08be39aa9e2c085276149b6021926ca78703cc25a810091d3170c1f788e925b94f061179396a77f0b149dec09d01f54b762e192dc9f43086c7d053bb861a14a29dcc4fd0de64ede0af8278a76b04cc27e53b3855e0782349c69325bd4ec608c81c08de71bcc37e84fca75f02340e153ad858e03ea9d5c21b025a066a9d4c2c5042e04dc9d3c1a903b94e9630e862109f94e8e25180fa91170ce444547b38e8e1eca9b6c73b26d94da619f9368a69b14cc9a6519f857a467a98cc4ab26310f0e19f83c2917b0cfc45e5089868a42229d0c6b924ad0c5e29183169f7f14b47df536b8a064daa9abc05126ad35861698d60a647) (q (ReplayFast.packedGroup 6 0x40b40cf86770cd606f40a18119032d410613388489f430f7418e83c8907f0af469d828905ba214442991a3235620fa12fd40704bd20fe08193852152349a12fc2bd04be0b7c2c4c2bd10a2214c8d191ab27361d5c347885123461f3c154816d094e040a1abc251053f095c867868f0b11097ea03825e84e30b648d2810084bf3e849d586f70dea1b3c3a9823b0eda031415e8357058a511c3ee885104be36746e58c0b00d212d430880cf07d202149d18dac84bf0af416c8745050e51846268803100220140798831107e09c412f829f03ce313460e80c124ce30ec18e9040a88f468ca3093e7235a372a9d5c58d27554f9e41e882f028a0a1c9f3435799f634c4a2380f306ae0b62a31c58d043604b40ca5461a35a31327d0c75304761db406282bd05be214442991a323563e8469d93851a4e42a49f7d407020542a625a84551a613e86a0382bd05be215c40e8853235621448d186cf27361d643ab85b50d1e095c7d081190ef242a46058d9d1baa01a42b58188a1531f3c1128851107a09b40a190a8a737119c08150a990a646ac428883d058a0af43a287cf04ae08949cd90a903a2486c9f7545f8436433aa2dc2251091515616393a2853b08c48e4427183d60a741385453826a095aa08d0ef214a098489f53e1845e0b1c3e782510a4a509409e806700861e028d6c0a927b903169f093c7018a46b4a085451a81e0a240548cfaa823501ca08846328530af4a11ce1105be0a24428941ba3464412a08c46328214fc69f88d1aa8230af4a0882d88ef3505c3bc8c54a82f0a4c1438dd4a7df31549c28c44a7cf42a414e81eaa7bf492c0089246a7931a3c3ab539ba20243740f38848a613128c24f941aa5e30b1493ec1cd04a1479e07c809d261146b68d682d3045e0af43a682c70f9e0ad4128868f033a046416f885110a6468c41491ab0eae123423380fb25c6160a8d6c4630d2f0b14169822f0e9a1f3c15a8251026e073407d849f0d861c0c13d467790ce067c978885086431b0c12a430d8142508a180c217275249f2062c32108c603149e393e10d2e330c31182d5057a0b1c18686cf279e384416f8851234620f488282890baa128c1808219237e508c050941086030ff431182d503c618d433b816f0b1e4f7c2da83008bab381425c85d4a20b36ec25c91ac861b330c31182bd26fe019c23b8481094e12f49e78e1105be21448d185d507fa46b41449105043219948df83ad04660c3418592710d86095a882d101220a43ec3708e45077a040a8d6d4210205330e15e8c9119b232dc14484b905ba46942c146978c460b5416282170352485c34b917700ce22ee920878188ee03ea34bc217035247b42a893c928310d5e8d280fc86030af419b82e121f6440487e88530a5a46ac9c287550d2e15c446488c7240a22ec180820321ee0ee41ab90f88cef19dc14987798512302a33bc6cf057a0b84429885523561eec33b86750b6a1d5434791ad04aa1544157820a8cef155c2bd87250d1e46b2190c463018a4f1c9f0878106420af466193cf0cee1de48f3528b8b1e177e10c85dea3cf1c0c117874d058e1f3c1288525284a1b0ca2d8a6a8cef08bc15e878119864f3c31182d500ce09e423b84a702a219dc8dfc2c70f9e03ec128809b25dd38468e68e50998732dc055921923512b6e8d183be8f0308bc16a874d23910c8615e93cd064117569e98e048b074f4c65b43218e9a188c97b8c1b094e08bc15e83210432330c9e786770baa4e142c185b50eaa1a3c3e7458387fa4dfc38187070c464bdc240847705aa1d3433883ad264a160c185944315521e022eac3fd26fe1c0c383862305aa1d3456d8adf0baa19c42c194430f034f549f446779c4e3814a0b80ab0526469c9ca43218e9a306c1178cc3279e1f3c9bf8623057a1a3c19083fd0cee16262da8754864329ac70886c12851072624c85cd27cd03fe92091d6818b0af49f093c701fe118c3d181c90642515416f878d10a60aa415082d32356162406291bf043d031615e91270f9e094434785250eaa16d431b9453224204b40624589857a0b7c42991ab1d064e1422f8e64864351543c341c98f460af43a683210f0215242c482df10a646ac0e492dd2516087c8f39452a5171d343c082c525164fba708ce27270a3842945c5490466116438941c9857a0b7c42991ab1d06374c9c282891cca441c0e4821e8b130c842a487810bf61e8c3a6822f0e061624a28821f27360af496e91e7224a1714661ccd9270a117c66151e7866e17d48f384ff0a420c3428a928aa8a308bc16293efa7de0ad22c4cd3910ce2144417858928a2335a2c4c2c5056a06aca1b813704a10c862fd87a3057a0c8416f885110a6468c41791ab28aa1e2c15482ab28be4b742c4821f28a6479c28e87ce8b130b148df82c5057a0b7c42991ab0f9e1a3c1288755025a16d48c093d70b11517e7418d391ba60a2405480fd22a609ac0f84321845e0b4c13c854d06425176a0380c1043e40daa2dc49b23a1516615e87cf28af1a3c35c87550eae16d424b93d71c2151562539407235151460cf81ef289702b472745899b5a34342c48c2ca88f2fb41438cfaa84f1a3c35c8757092e39929f6cdbb050e30ea2c4c14509cb0a1c86e4321858a1d3411782d327da0ad207fd3e1278e0b5407f858908c61e8c97b8789097a0c8427284e10e26) (ReplayFast.packedGroup 6 0x4fcc72a40e38fb2084a002c2c70476062410c862303c60af416f88512346160c9e785d5094603ec00291072846163433c83a50ce5001615e82df10a646ac42891a30c6a1e54a118e112202415c9c293f30406237446d80e7000a038a308c1190d1e095a0c4c2bd05be21448d182c705aa1d348ef86230e8a160c9e785d5094603ec8df809b044a0abc11893f3109230ec5468ded00d241d40c493ed1fc9062603482df10ae20743ca87791c2215ac0c486650cd606dc8a04583a432160a2cfd19d02010f363e8938686af1634339429f842e06a416a862326fe50642a891ec84bf097c14f82bd05be0b149de885323560af442891a309760d5c96e859e86af468c2ea4315a5ce48ac9a7429f8392085c12f81a9057a0b7c42991ab053e08bc60d87cf1e9e1a3c38a87570932515a14fc2bd05be214c8d5835710a2466c8d182170eda06a43a98611062a0aa4158829e862b0af43e794590d1e45ca14fc29f060317ec973429f842e06a41078301014216d41e6425f858a072415e875304760314400825f1bfa1e7c74383f5277a101c715911f11d208542b48c5884bf1d4c11d80c510020b149de840703920b543a691c918360af49e482df10a6215c8d587e1053e097c971831525ba36b46168de7050e0fd487d53c9857a0b7c3a981c910020b149de874d1836085411d80c5057a21444298857234646ac3f093c925c60c5496e85d4862b101c15e8df918a6374c7129427050e01a424c83e928a603543ac8315071244ba9e4c4070f461de489f85d5249e4e6e1f48df884bf1e8c12f429f825a0a7a400c753047603140e481a9042e20046fe82c5277a38ac1f48499057a0b7c162885310ae46ac3f0875906ae16d462c81df00d24fea400c74d05aa188c18085b5042e188c90b80a1057a0b7c4288853234646ac1e6d39b0eb1072615e875303920f343cf93c9043e441c4008d3f1a7231b42e282df10a2214c8d593930eaa33ec347943e900307249e4886710a2468c78f82bd0e8a3374400819f28b54f261e682bd058a0b7c42991ab279234e496e93bd1a194f2615e93b1058a0f340e482bd1d0e219c42991ab25ba4ef4715467790a2468c33b53c7857a4ec616f8851107f468c78f4801857a34fc66e8867279e067c4298e2b10520b1c40043cd907e0f329d1c75103560ad2984c2c5026e1adc12950cfa34620bca178848879b072415e82df10a2468c1e68d3f0cef501c9a743cd879a0724a0382bd05be21448d1934f0ced41068f28cd88cef0af416f885123461d146ec867719b93c7e25d94128c231e7412f43cd83920af41e68d3f19f61844486891510b74e4c42d46118976184408180a301560b149de8d0d093206d431a82bd0e8a1d643ab85bb0d1e1f3c16f822510a221248cd87af25ce4e1c4728f1e8c230af456d43cd81520af4433885323560d5c42b881d10a2468c0e4875327361d5c347825702324d3c9e38dd91bfa3164143814500d206121abc2c5043604b41ab41c9879a072411782d30e9a0af416f885110a6468c41491ab058e1f3c15a82510d1e067408c8757091a119c07d8085037a040c0548c6c83930f340e482bd05be214c41491ab20820b1c30892dd015231b468685c509461d5407d868f010a4ec412b504183920af416f88570fc2214c8d583cd0ea608ec3b680c5058e410496e90cf0b8a1d6423391a8a19f327465583f5094646e2820c2bd05be21448d187451a72374c66b867781fa067c820867699870a2488343cd879a20fea03822f057a0b7c4288853234646ac3e7939b27911846a258d3888e734e496e8d0c879b07240609407057a0b7c4288853234646ac882939b0eae1a3c12b812d0442502c143902c84bf1de488341c98ea608ec3b680c504be17ec0e4822f1ac2501c2398d051a3634c425c83dd063a040c91383cc88e707241178d6119850726308875304761db4062940708e631b46828d1b09720f7408187ff100621f43f081c901a23434042945488e7097c3089309280e17ec3a9823b0eda031441f845b280e0af486782d908e6098c0f88833100a42a241fcdbb1922067ca1847ef90a60b7a308c7530c220b4c11782c50e9a1a5c15a87950df24bc492e80fa8c230b1412f861f0c361d4c11d876d018a501c30889ed13de33ec41f92e309fa08cc35482548c230304a0382c50c3e186c98492e30c220aa41288255022204b4354918109fa28d4a1a89a3028a409a308c795280e0b143a691df0fde13f491e8a4d151a487c1ee84b928c6184403489a2a6130304a0382bd284640f432c902ca5c704dca22425f84be501c1178d61057a330c6988fa1896a46a2661c2bd219e0b7a221c79524b5097ea03875304761db4062825f057a110c67d8c91033e330c3ff910499870b1c3a2882910464f8c1128dad10030944251811925c603ea221c2bd08860b7a2c4d1d91005110e2c486cf19864c2437b8fa11a0a34c407984b501fa200c40087bd23ee110c68d4fa18dee1b3c239c2bd0e8a42a44018801100a20c43de91f726f632746669219196e03cc221cfa1063a11cc2215309857a50a416c4cc390a2468c66186f7261214a4698530999861bdc867c851234642a68d690831c89330e42891a32152330c9f850a990a2468ca014cc38d9e21449f382c705124c2407d808510a620a442891a3057a0304661940b207a))))) (q (q (q (ReplayFast.packedGroup 6 0x34f405485ad1d0a0fbc6eb81ab010a03bc06841ab858e03ec8e08477035516b66eb93ab18ae0a1c8b941c7800a34f405482c7277a38a49718dd70f2a3a141f780ef01a2021407d8477035647042f785a90e7603fe6eb87cf04ae0aa409681d302da315c97680fe83574b8c5738ae31bae0abc15581ab04a24ad409681c702da315c8c080ff828a1392076c13304ad02260029141058e022411787cf04a214940768c1b01fe129407d820580864e5c09e40ff845e0b1c8a082d1056a306c12887cf0a4a3a34573942504f2054410293e081db022411782c704a200148a080ff094a03ec04280ed260e16d40ec85ad056a0b4c69f8cdd03f34c1415d819d90521fba076c005011203fc16384a501f60214117939904a204643e7868f228206747458d3f015203b466e81bd8576067c16f882b037903b616384a501f602149de812d03a238ac0768c59052643fc17090f710ae0e048ec419d845e1f3c3ae82c7094a03ec04282d31ac21e4c15a92f12406087c0609407206240cc0ce880323461f8442880d105be18e415d8cd6833b4fcc8548d1a81ff08bc746869719b60aec8804089811237649618e8a81131f440fc930b0d7a1ab498382c7094a03ec002808901fe450416a8619033a17cc275862525ee1e2425e8712833b16d404285d9033a102a7fdce51061b0f8c7fd419d85aa477c4288853234620f4414910527e6160c7288a8d05760a2498f81c30c4e067497b8789056a129c367830d2351186698382c7094a03ec9de81d7080618649f390fa8c33493c9fc85d587b2393a0fcc7d1000a022407f914103f21e82205c2df25ca0aec66c41f988160b1c25280fb010a078c11d8e1125ca21444298857234620a443e88eb27e6160c72782bb2312493c2ea85c7071e07040e190d50c8e190c28880410346156430c812903f223928c4d2e52312214442991a310524e0e47c85829c23336415d8e10a3134624972c2e105be0a2415d8c90a31321444298857234620a43f0910527e6160c1448e4f05762a3416384a50ed603ec04b809b05aa477c0429383044a4b9405080d123120fd472284591bd94b9615792e527aa189c98f538384a20ad408c819d03794b9616a82af04624f54109802d02c24c7a205c2d523920b1c25280fb277a02142058e5128123fee9f987df81561622205c2c7094a03ec3ef875d08151f7e0d4876b0d1e093c0ee82150ef20b84428885523461eec9f98e4f25ca30ea3e8c0051bae1f7c74440ff858e1f4407f84a511524c2c308930701f61ab42f28ffb1bb23a2c66e82892373039c9ca4ffb810a188c9bf92f70d9e129c25e87130a863fec05594211c76391420480f320d93fee081880323461f8442880d107a219e410c8779272a32ac1ec8cb681ff3a346eb80ff1ff51f463e891b90f263764961c2892497039c17051b99bae1f7e14488e905c1034e1f784950fbd022604493f1058e129407d808501a637547418d3b281e03bc06883ef1c4e4ef466c8ae18576067c8dc82de81df1f743f091a3105e215c07e82e105be098414c81ea81a70b1c25280fb010a034c10f80ef245651441448cfb19220aec0cf82df10a2214c42b882f10521f840f792c30c720342077c2e110a2215c8d187e127e60b1c25280fb0476415c0778d1a91f30b1c25280fb010a16d49f640efa7e6021405491ad205a03f406880cf2496017c06b804d006643e406f834127060c8a069c2c7094a03ec04293bd01a648aca2882891b5a0fbc068941b0fb9034e16384a501f64ef4170885110ae468c3f093f31a36468c9f98085015203449278e4e81134fc416380050476375c5708ae51d1234f474287a305120b84428885723461f8482f80a901fa03a407780891c524ef410f93e281130fbc06880d30062022447c53f1858e00149f884a501f64fdc9fa93070b6a02149fd940b051234ec66c84718576067c9828471104d502e67d8c91260a506c4135403815240da9fdc0c1280e40f29fac7d10f26376469f8cdd05124fd29fbd3f10bca4c1c3e887931bb234fc14482e110a2468c8418e54a7eb0aec0cf9395237311c442851739a7a05148dc885105b20a640f58833100a45ca9f8d3f11d1111c68d180a9219e11c408153f19bae0a241708851234645cc69e53ed83821d7408c8256a7cf0b149c08779245608549fb4cc39a76330c67d53e39bae330c74453c9880644fa915cdd305123a0a90cc75d04ad46e68d19173a106394a8a0c74d0e963a32880ce8d1a7a358473d904185be21448d191ac9ff73a2466d8289185b4e54474ce531003072442840ff842e06a4311829f22ee03fc90b47d19d161e4c74446118bc61da20a2cc57028a34f212fc4b71ff50626a1580d4800b097c00282c7057a0b7c4288853234620a48d58583257e175425180fb27ea02142e281888407393c0e4d1a327e5001612f81c9058e001411787cf04a21a3c2929397057a04f416f804310a603ec8d5848d0ead06263aa8611038103168208c90800b001415e82df10a2468c8cd910510e247949f98e1108b63912002c25f03921d4c11d80c5000a0b1c1018dfd19ba39541ee80ab27e61ffc401887d0fc206248dc4203845e188c9cb822f0f9e0b1c128852527c2006409e41898946127c7158e6b0b9a02341f482f7071d00160e4825f0ea608ec06282bd000a0b7c073c8512346) (ReplayFast.packedGroup 6 0xb7a341c25527e21a0c3614a6794ce29ac01653f58d721f3a025d3f1009609421e6d19b07994b5616992d4a7e309442928254a76b067c9ea4fcd8f9e095c11993b4876f02a41db8f1e98db3f3463651b1896e46c29f6c4a10bc61daa9f3c0a901a54f8e8918cb680b70e0402d53e18aca191a9eac60728614f26370840901e611029dfc5510e1d35861178d608f031e047464fcd99ba1a5c66b4fc98a3a145c3384fb99f923ee40bf8fcca777097c72753af83ae066a819c54120654ea61ec9149815a034285ec6e1081241b625a906ca15706a410a81dc9f773eec85e91491fad3eee7dd817b030242aa7dac4b71f69232e46c88ca838f1ad40e3538f855e093c0ee5383858a076407d5219a4320772984cfdb21c605cc85f4fbb9f7605d47e34475858a04d423a52f189de13d431451c1a3823162972c54d0c554b4e2a38594a587074c12b526b85520952915c6d92031480e46884bd0f464bda8eccdd50db2372a8e0cc53234230ea7f5c33b1fd54626486919b10e145ce74e8f3d03063d12880c57d09f942a679e8f2702ee3a72819c54302d9107620e8fcea06323642e84cc3893e4efa648cf631f32060c7584ae18b2a243c2a1878893d7150c38748f98832122a2cfc4b510e203cc2cf48e78c1e393a418d03d04c2407a405d0e91f9e05f485a47ef845e09da33bc1a9041247b405085fb0cee4d3a3e8c54704151e0634b8e848ef302ac72946978c0a3c7c33bd19d25cd178625992648b5b17849d444758132076a20ecfc502ea3fe2205c22f2612306c3a78696870f0af43ab437f8e1205b2102c6b5019f1e5c98540898142457a002c37f019e0014044820505be0aec1c386b50f9e08bc6488583100a2484438845b19990e1e16f82bb05c2102c66c822f05264e5c5ef4205819e001416484a510a2214c8d18829040a1ad498593830ed508161bf80cf000a0b2425280fb01121db41c386bd083a08bc1028250883b0224067885123364e1c70891a30db644121c3c2c9094a03ec3e7825726161dac15482af00861e842f186650c96491c107437f819e001425282c901120dfc35a930b0ed61e5c1c382df05320aec63681eb19ae02a41dbc60525a50e1e4288853234620a447c81ea86ff033c044837f05be102c14c82bb18da07ac054901910061b3c41885ac86ff19dc04441eb9e3e31b2067c0050592129407d8099277a06d43a580890eda08ec0e3868f0d6a1afc35e8319019e306c0f587a1260e075c0ec9059220e42fc01e9417076e202c90080df01ae422a0f5c74b183606a416493bd0e8e179410b930703ba04b43bc82e121fe415c87b885310aa1f043dd81eb08ea389c733837f070e107425d883688eb1b6c39341eb8e8e37146d68495083a0dfc25d8474819f00140e386b50112033c0f541c78592071a0f5c2c9094a03ec3b687a1260e176c0eb81d9220e0944117922b19861de430291270c5615040cd40cf800a0b2425280fb01324ef404280890bca11c4983876b0d1e1afc35e83190f0208bc128812d03a21fbc16f82e105321f4440188050fc220c449088e71a763154a0780cf02ee07aa473c29317da50049c392b103d51f4647387d08fdf214442a91a323361eec3e887ef11cf0a4c78f8bec8fdf43fc82b90f705ca142c01f87270dae1b4425d8f1f269e4b9c05280a3020227ac2d087dd81ae4aaa3c0c00508e20b2425280fb0e9602243b682d70f0206743bc87dd10a20b823eed1a30fa21f7478f8cfa8fbb1b6c3de47d19e3e34ea3ded19b270d1e0697882b48c33067c9d744e5825a095a238c5e50f2e0d8a0cec5e528bd00160028471033a4b8c0028ae715c60224272822f0f9e1aa434b86191a791a5e1178c1b05a21d449dc46199e3e02a440191a3203220c442886cf05be0a642d6c1eb028609f2272c19d000a0b1c9de8e2915ce2b8c044876d09ca3a143cf83ef0b5a04b412882af0462186469e8215223e475c2038095013216449dd802c8c334ef471483ef0c0a20fc3ee88e70c8616d40f08085015203422d6c2c7277a38a42728e8507de375c62b8287279113969d58dd718ae4e34428919b10e2116c73d419d800a0224744876d0f3a0b1c2728f63220e0b84428919b033a4e1c9c786db1bad1396149828918ae49ac6eb419d9d12468c8cd8f1f269e4e1c9738d3d01421b6c2fd81a9042e375c168820e81df49c412b4089811203bc35a82c901fe139466e82bb094a4c2c3b5819d11f1139607782c901121ad40e3c4a504ae03ec0ec876a81ff1ad43c8930a81df03bc04480051d1a0b540e3822f01fd071e00281c708e3336c15d88e905bd071e16380051d1a03bc9de8e29038e394c9f980ab06da0f6425c88030fc21ef406883cb010a17ec07d847725ed071e00280ef058e4ef471481a91bae3a3404487951d0a0fbc72993f30156200c8d187e110a203449c6808518ae08548eb41678c4e019a077c089000a03bc117816703571ad43e741679d1a051616980ff8df209ea077c089058e03bc35a84a52616095c07d876b0f2202140ec85b51bb234fc2388cdc81df02240028e8d1bae34f40778ae119b503be0028d3d1bae0b1c9de92e31c5202a40e385ad1d0a03bc2da85ef09d616a407f86b91cd2034c04280fb08ee1e341548251025a074c62b814502ce139207fc2c704ae03fc0ec878081df001416393bd1c52)) (q (ReplayFast.packedGroup 6 0x52da3dbc2b9037f0b7c168815110a24e5c15794b4829300140a49107042a497c8cc82e110a646ac428919b220e08543b784671ca606fc3ac476fa9261dc20dfc5c528a105260a890e904ba1d1c0028d8d1d0a0ae416e885110a6466c3b781e30292204c8d5883b15aa042c883821519ae1edc84e869f0d2a06fc0d181ee8f6f172c2de81b725bd1dbe29c853d0edd07be08587b7029106de1158695036e2122053c005014e379c9eb81ee9cc3075c10f41ef814e00140f78de78f021a5c676828319f51e06a5e8d8c83df0b844288853233646ac3c081ef107e448c93f8d1b23363982569c3f51bcd11ce9dd8d38814f0014239930b260e1ac435393d718da029c2ed883f15a60b7c15c90058d2e33b2569c8510d2e27b44f794a709f920fe0028d8d1a72209e15c93b0814f097411f8827014e0edc0f5c2b905bd029e98385b5059e1c64002885110ae468c8cd882f11d607ac05389ed13de493468683ef011a191c8028557074e066a053c19f014d209e56b8d3915a64c1c2da82cf047e335c9268e25011a4c1441f8826a7af441c636d307059e129418f821e88e74f5c63685b508e61e040f782bd05be214c8d58755048e4162636c473224a31b43c082bd05be21448d193e51e3e53a2636c00524be0b7c42891a30f0231b42e28f1f1a7111ce0f7821f05720b7c4288853234646ac9f2878124fe520423953d785c251144288853043e466c8d582cb27ae1b3c9de945b0b6a075c07d848d0f0251ce15e87588f031e0469e545ba2960b2ca2d91450e8211842318317080e3f9489a913f069618f41c08de8a8b7063c13e53e585964ef29ebd1530dfe532ca6846878a9e1a1a908c315121919060cf82bf104517862f393d6876f001464083b719d908fe2c08159033107be002947319d906fe4148823047e06fa053c6050bc21dbc0f681ef0c86190405383f524210ede0cf83b68fe345e43f8917c9c534f947148cdb0b8e3a129f2d45b0b864f92a2dd45b19ad4e061669380a9ff393ca7ed34727e553ee7d08dcaa64f089c16c932704d953e616686a70ecd53de0028d8d1c9e374c9f994f585064d1aa79c2cd05694ca61419328a9e30a3c88354ef825e0652880c585220107960f28848a9db14842f754eb804a007c05d54e99a72170c6864e698d3a39a2a62c0e705b91a2e345841704711ef636d87bca987530ca628d54a9875314a6154e7846e09e2a72c21502a20b4433b54e3844e092aa70c21502a20b448f654df880a50d488f54dd913a419aa6dc4f9005608e218ad1a323360c52a6cc4b722461dc436d8e82a9af36b46e992dd1bad53566eb927f1b89534e15c94c8a3a7089c14191d29cc3118422d8e650bc23982a68c6cf0dfe1dc42598d309197232c2e85365893a4d92a67c8e71a72180c68d48e78c0a239aa66c23504f5532e3b8876f0966181473b5483a9062142a64c28f05b9531e080826b270d531614182891b1d530e1478dd487c70f8c1e347258c6e1c92a60c005296e364aa5ad1a323364d3c97380a129694c6e168931aa97f1efc1705495a3465252a55c4a1295552f61418dd2a97716340cc54b9851e3a2a7fdcffb1d0552de25d91a905be0284428919b270e4b9c36785fb21a152d62fd8212a96752cc9cb527ba4f63632a59d2fb05461bf492654b19b2652be8d08d7aa8ff468ca3f54ad82be4342a55c5e929531ac43b1437f85a60dfa926c4a10ed21d9c2ec85e92499529e8cd938727261b3c67d94a582b209f2a51c30d1a3552862a284fca93f119c932549d854609eaa4dc6b30ec552668d293c2a92f0544868549590a24e52a49c6cf25f5523ea478616836f06dc12554918416523e1579396a48b1bac9228870a91b06a48ee81dd2917010c28d813ea913401436690bea90f1be492d948583fa09f2a41d1a3269d0f368d1919b079a0abc18a5481a35a3c7c73e84551cd54ca699488a4a8ff4fcc61d547d815635eaa3dce831ca24664745527ba33235ea82ac24920a9461e023927a84df03cc25a826f230e04028e9c2d923a6092aa3cc5170d8951de8839475850e0a346aa5473800a364ca38c6971b1951be0ef81dd00864a7aa36c04304a14f8e9f18cd6a3b351b48ec8dd8a8db51b474586e11cf951b636d86eb1cf1518635f946109351ef63de8850a8d70aec0df53eb8c4a4faa460c6db118151a666c8e831d160ddc7285467a482017c1b4546585920952a31c0bd005a40b40558a8ca8c34d6c12b45d5a49e1754712401b8036004404f545f897604029a1d2412685126e16486bf093a1daa242c49b076a12142175435a86a393c1fa8deca86b0f8ca1a4fcf82f23f3aa2dc5cd1c4911062348440a8b3027c07d545795c250f628d943ca8ab0e942fa5453a7e64f0c722545199ae32dc15e9198a89717ec050820ca88f02ac72854458f3e441aa1ac3dd1bf150be97b8789097a50a62a88712a84f1b6c0559018a84b46d43b951bf894646faa11c1150226082aa0dc2c70096486aa0bc20f0416017492053b984a24fc409e46b78a4217c20aac15504191aa611786b70d524ee2966c751259950563478254922f180c1f189168fdf05443f7540f89764e1c1348100a8171d3ca0a54098086095a9a1c20f041215340b5457785921ad49a143f98aee0fe29fdc4a3058e4c522cec6810b3a1b0a422c84508794fe68ca93f78576) (q (ReplayFast.packedGroup 6 0x9149ed88de8397411c242863704ea072c82547af806e4a9a041c08304e908fea75823f09f91dbe27e801902811d563aa846329bd1b5e20286d68eab021c3aa82d5042208542ea80050ede1e240fb87dd05aa1d34167930b0d621a9c8ef82b529b64faa3b7c755010e0b5410885d5042a1b3c3a680050de21bd43b787af0fbb180492f82df0f6f21448d194528c03508430047af859e129498586b123be4934912811f00460054a2c476f939a28d45608a1701e60afc9944755a80e1d542ea80c118da40f4828845b0ede18023c0c2b923511dbe132901e8eab501c2ea821f010e0c7c37b871902de180406088312056063c0c5906f208e3ec4812937320851bfe0798e768daf50d48224485832e411c0e881d30c6e1212300cdd7057a53ea18fc2cb094a0c7c98345d5810e521c10f82cb010e501c92d9355277a17542afc403208912167fe900d018e412a239d0e3220e05bc0b88179217e09348904189a1ba062485b43b78026004405e424d8a362b82120d0e502e63f8211fd23d004e02ea115c2d50e9a0ad400e8238845317ac358876483df046c85b41c3a8ea05bc1119106831305cc7e8413b897a4bda08fc68904710426113826e814f1ae412a4087800a021c0538d9318b20ae414694c4814f001405394af1b19029e05381b50e8e021c165823f2702129498593070d1e04ec0f182b905be214442988572346466c41d887d0fc223ac0e181ef097604049a7938725ce029405185fd0c0209041468189044e474c07486e510920934084803d023e1ebc41084df0fd60ba41758a6901c212544254189a60e16d4985868f094a28bc5198dad07de43543238dd50abe06249b282290456371426f92ad01161ed2120c087238107be15c82df10a206a416582d1063e0c520e1c087038506261258181031104ee110883f03de04ea11fc087014e070c15c82df2332214c8d593e5200d070e62981b785720a34a7f413b8d2e2fb2053c005014e320415d927a814f0ae40438223000a04ec16780a7217e06dc8cc81c317be07be14691068387046c61d41b985a20f320dbcc530236335a09dc2b905be214c8d588512336088c3a3800502764f8c0a48c57023642fc96b9489102a06e489490590482208a0a4d1ab0b8a4b5c3aa824920b104ee111800518a6335c742811b15a249fc85f8e65102a04ec36690c10909048634c8d84814f205409d8764810f05bc0538005010e364ca5c924a810f05bc0538005010e530c0a494e502de0014053808701a604848024149800a530c0a48151000a530c0db8c81057653020dbc0051bce530a0a4c00501a60edc090c28f0d2e34ea069cd8d051e3a0a043c08701a6085488340d381a6021c98382cf094a0c7c0db40c585720932043d1070292029c17088512336468c0698005043e021c6c7934f25ce4e1c05085fb0d9e1b6ca4b8d54810f0b84429882910a2466c8d193070b6a4c2c34782cf094a0ae43db80c5010e07bca1582e110a620a415c8087107621448cd91a325a24acc0e181090242048c0d191e5146612ec9a792e7270e040405286010da21f720f7c2b915ba2b646ea91d309764d3c97393870202048409180a50c0217f437280e92555021e0d08087038505260539107043e0b84428919b0292374ca6c8e4e82930b84428919b1c9e12dc3b740d3814e034c0a49444836f18bca67912682930b84428919b0292448c0028d7b02920b84428919b2246394c15c82e110a2466c891885323560854a3d8d1b293e21720a4c2e110a2466c10a847281a7029c00282e110a2466c06981b7224605246bd41b785c2214c8d5883b10a2466c002925f0e8e363456a8e851d06335c42e91c708ce16f42e581b710de1dc43b98dd30dae533c473815103de438a069c0a705c221448cd800501a6448c6bd80a701a60b84428919b029106fe2e291c68293448c72994510b8a471ca3440d3843e0b8442991ab10a2466c0028d8d1d0a3a0c42e846710de05246e940a7800a029c6c98aed15d21bfc1418dd9037e4c2c98386b10d4e034c2ed84fd0de65292069c2cf26ca39ac98385b51d0e2ba45768cdd01a634fc10f823f249a38ac04693e681a7337416793651cd64c1c2da930b0d623a1c5748aed02a20b44a5985f31c5616a40d7808d0426028406941bf9d1a00146c982b9279a06fa37fc0a7249506fe93f84611cd5029e00281bf0dfe4c1c2da80a70f02245c6bd82831b75029e37f81bf014e441c9859307059e1ac410a93d705c221448cd84a528aa21c407d8df70be616a48a7873d08c64514203863b227d37de1d2913f07ea118c22d8df6a8ab28d451892e728aa36b41f7913f28b7118c2035455a60e0b3c252924d0b02451431d80fb074a44fa9ebc21519ae4eee9ca820310a11bfe0df80050dfe4eec9eb82b9057a36429ebc2cb05be2144429939323564ef4a6b53bba4be0b7c428885323564e4c6aa846129a91bfe37f9106a00f394c96e8e048dff06fc053800505c2214442991a3233646ac37f900727763554438845b1b114eee874846129aa12eca63509da4fe38ea803c21503fa07ec0c7914f207a45147f2863b018e18dc89f900728aa452a37fc005042a497ca7b41bf814e427498581bf042a1bfa0dfc005037e0ae415d8c808dff054497d86ff0e5e066284ec005213a364415e927aa13b1edc0534de78572) (ReplayFast.packedGroup 6 0x124c2488c329f730abc11794189f630b1c90d49178466245a7d0c5e509353a1e4a683e5128d3a1608a81dc9cd712442478d089cd314842fb4e65a812491a6fbc91923e24d8206cc41701b12056248848f171d11ce40a84731621379e28e92950bed375628b851b04a52b6656c8b869b8b46949fb47eb808e1faa6d6c2c5271d298e248848f14c5346e164931f0ed5335e256938a8d071a0c47cc231056208cc47c4c6d89460eb25f6c79d0e2a12942454ae18222044c0cb451f8222147a56cc3e5172d2b4611782d304ed28be3608252922f1abc2084903892612445cc442b8026004405d44278856109a473c8610841147e08981928623147c18848a78a3e4ffa452c2d30e06539a41fc0f3038920f63fe8100838b12bc0e2810090631d3411791e2904312a42614241848220c4410817503023ee2418c241030605e47dc48219f7a05ec8564241904209040b8817d1f71208686190b302ee3f0240ac3f307ca2c4a3f5c2c5008a4eca3eec52d0ae11ede3db90dd21c2060c7e347b78f6e3f5c0bc8fd08f6f05ec0bb90fc81b308c406c47758a42095a3aac2bb057a275237fc4ed09c21b0a36bd27304ad19f615e8601a79a0e1a2eac56b0e55156e9c282bd0fc514e62578485898a1ff4081447387da3052220c4930922123c70b443d84aa1a04190d3f106410ade44084c684e70aec15e8b3a849b12a421e41f7857a2f8a0e1c3e727c1052e8da928082931274a4d40d38976466c4178775256207b2043c44110b9020e00280d3010e020c16a82212839020e041814903ee51da041c0d30292052c0fb94750106021c110831f049a480c10881fd0385093630087b705c107de0a4827303ee093488341f7810e496c37c827301a605243a680830596477ca0e81a9074e0ad411a8237056e07dc9f580270032285c1469462856f06a4a46946f0e8109ce0a4814b0106175412680870596034c11081a903861d340fe82750fa5093614682931b1d070e069808721d206dc86281d3049a452c8a286370ace511c41841b782e63f920a5c1b71b190526069808717fa0ae40a48c0b05060b64a3f885082934214242408381060b3c15b827301a6088c0a481c301a6088c1398083056e0b3c0a4853908e6052a29cc08701a6088c1398083056e0b3c0a482a30df2496c2ad82790cfa01e429c414997fa2f7c62b82df0292214a1d3c15d04f9020e0698223010651dc5fe8bdf181630ec141949527e5020e1d380d3010e42142428223010640dca2384738526441a041c0d30446021c8428485283a020c103847281071d343e9808304160abc0d692af017912166268bfd28020ae47d043a781a6021c96a84a7074e034c11180870df2156c33e925b28ba121429c467da8fa513c30ac28d03dd156e40a86150e8114e60698223206d1216103827c874f2ff4a00878084e7034c6298d8d19ae0a349dd426d84e607ca0fbc5150a3a1d02069c00501a5051e1d2911e81a71d540a380d303eb530c883411f803a047a0a3c25d01a605bca6f83371fb650740f1815121c6013c0a3881904fe01c4019905881a70014069930b260e147416780870e9a07d463682d5042a477c3c4878b0b5207dc31384a7056a1a149f59441151a285c15f93d883eb034c167930b0eaa1b3c34784a501f602147fd81f528fa0a3c115c2e1120621520fac755010e034c98593070a3a1a04364831f043e0b3c25280fb074e09b4a61903d03ea08aa136c70702a2065c22f859281a7001404380d304da0b543c584bd0f1207f43aa82150296078c242944f28fa497c14791530a72539c30094f70dc206fc73d45398fba052a242c08705aa1e24313820103fa08540a5903d20a2530c38f8279208e08dc29c426da80e1d54069808701821b5c81e905129860b4c3c584a704da1c74827845f0bf109b674481cb857a46a20a5d4470909034e0028755039608540f186cf0fd6513c92f944728fa0a3c410942105b6214442a883d0f76229402980d30aae1ca2069c227051e1b3c3aa925f05b6214441e826d02863d8442481a3021a22940b7808701a6451433e87010a661bfc0a581bf0ab6204c57292de9043021c3f5944728fa0a3c10a81e30e0605443eec0d3032251e48a890c50492417a069c197218216c4069812108be1014a1a90a521de44fca6e917481a7454487a8fff2306459c06985330fb91fae10a80870fd6530c81e935525ee129c92f91a88fd7021c383870302a21fac29cc215090a0644a3c85391042048422f86d7080a50d49aa917a906340f49aa914e8a73021c0f185fb25ee11fc23b85390242229c2174539a2a243d47ff90db01a614e401a88df066e0fd4202917c8fd7021c10a8485032e43042d887eb1042048424f842f08be11fc36b935525ed2086827935523191fae0f180870bf64bdc23f84770fd610bc09047eba2a243d47ff918322ce034c29c87dd806e159446f45b18a4a1b12242ce5124be472a090c1211cd23642090c69b0241072e00294070eaa021c060903d2986421438181cb032251e4812904f048a36446c482bd1f41072e3aa821f0182072c81e94c3208e021c383903d059605bc3a68fb1258a18b436b904b09c616c419b850124a609d4827902b203e1c8402793668397021c81e94c30e06034c165874d209a1b5c19b8fb10396063c0c89479205640948278539006a)))) (q (q (ReplayFast.packedGroup 6 0xcdc0e7842d11450cd61a483348a8b013c17787510e9e1d3408892b109fa13fc29285450df6053478a8fab0e424d9a37dc74f0e9a1bea2a2c74f0e9a151437dc14d1f2d15163a7874d06923dc40a6c44b0e2d01f6194819105620ab413b816f0e9e1d3403e92b1029a3b946e792a70e2e4ab42188581064b0d0c1a48f64829b165c3a7874d0df60c947538e9b1d5e3a84130870f0a0a1c640a643258df6151419246fb8e9e1d347868f151e123c1c95687170e1e10c438c8327252e49e22a2c2610a8a1fcc05f8f788a8b1d3c3a688171032498c13f928700e210c401b87171ee10c963a7874d1e623cb479c8f2b0e1e141401b871911a501f62cb832903220ac4156827702de1d34295807d1e623a6c7968f3906860c943e2827f213e233c19391cf08623cdc3988710864b0d0c03880331dd101f62cb8329032205bc03e85491f2e3abc78a8f81068602fc40c827f03cf01c40198efc80fb14ac2cb832903220ac4156827702de1d342aa81e704c23a5c7868f091e220d0c1928ecf0df61c442a288c7119e46ec84f827f000e40841dc86071e162884783804700023adc03e81d10746027a510c34310851bee784834309c214ac3a7874b08621bec193886d10e6481446791cf1e261b0c216841b1e0e141421941e78a5606440b787cb103221cc0f3843114423c241968ef0944305bc193858106863c341968ef48b0305bc74b832d1d29079e0b7852b0f9646ec463881702ca13840c887510e961d34388871925a2079c0f18215043217c42c08a3f1d4e3aac75488df8a0218dc2b745818a5605bc2c08ea725363aa22c0c4e10a56237c2c0829483cf1d34388871902de14ac3e591bb118e206413f881702ca498c27081910a8a079c31a821b144228fc7539279067e15bc7508ea50a02011c1b08ea8947f05bc1a18295254e08ec8604a2182de15d4753829500e2160611d802f0281151674b8f0d0686473c78b872d1e25079e3a6871108c61d343a5858103ce3aac7c98343250e368c8e08da483cf1d3438881e903ce28842a28da4944318148d88dbc8b031d343888cf10a8b1cd47cc83431d610ca615882ad04ee05bc2418487033223d4510852b0b0215f42a08545089e0ca46a98fae8653165c15682b104ee3cf47a082b3055a082c3a683291e023cd4132843b147e37443028dcc865301cc40c887306523c0a51fccff19f21b64681432984c61d3421d83291ba2373419686031df128e67c18a2d9eea0cf47584a2182220ac415682770332146c47a87510e9e120c24392b109fa0bbc2278a390e7a1cfc2c88a211b9e3b947c18a2d067a3c1c7a88f6f08761ea2516ce9f1d2e098c21d8a2c94730664241848705de113c15882ad04ee28fc5108dcf14723b967578f81067a3dc251cc74d1472098c1358f049b9f3a6c796833d1e5528fe17782b1055a09dc0b783370b1e22dc6a98f3b0906121c177844f0e9a3ebc1318a39947e28b436c8a389aa71d2c3a68798916f3ca47828f53116e3d7a510c483090e0bbc22782b1055a09dc3a68a21149629643758f5f1e72098478a48f58e9e1d342a187370e1d228e77e889d1f551bbe95686ef1e023cb47748f3704ca10ec1238d528ddf1c7c13186ef1e263b947848503048e19fc47a90c68ddf1c7c05f881711461bbc21d8f7f113a3bc2377c2630e960cb46e78d530dde1a5477d52d59ec61c7c7d752d18e6a3e0a962c54b1e914ace39a8f98a5631d443a7811105da149c27e52ad8a6214cc79652a79ef23da419e8ea6a52b14142818f6e87f3016c1c083f8a0a30fac2e19050a4f749ec5e585cd172949ee2e385c5173149e6282833b24b1492e29985728653016421d8328920b14cc482514f8926453a91bc48f2721484e30287b2890b0fdc0548484a40712bc83d51e5816e4ed28f1c2c30b8a4142242c4af092612128e9c0ab07c214e2807c28905b1134606b803d01be1f9c0ff91bb101a134409448f181ae00fc06f4843806e060c29892791231210616291c9274618b2095c261052a210409591bb09a104ae421884111e246ec095444d889a403a405c80b02ee05c47e251cb8322471e0e8941e89af14fc91b412b8d4a135c9524041808204aa8e0c4b325e6219a8c6c33304ed462e8c58b8507ca2e528c5c3f307da37a2812c4ad20492dfe1f883f716fd4596a4182e08517159c145872aa29f0af49c88cd7115e22e48d587c122970e1c38e82dca2630af42e2918b27ed40ae35a902a8c87190c47588b28293178c0a45127a7ee0ade15b8858a22b0b543c4510d851e4012884c4c7072653220a4c797029143d615c828f02950dd62ec8374a1cb17a435d876aa1c302dc9ea4fd79fae0d241a19108a1bb1f0417050d5896a4f22861c66326d942ce0c0937284530b341145075858e4e82419c83326f5417ea119074857f0afc96845878b02161a828c4932425407e256901f098507de9fb81f68ff3044c3fc504f885a0952826c0a9261d20f641e84c4a097154c27e48a78756229a823c491091e30a20d8c1b10b65410e7ee833b1fbd40f61a490f69faf443419e91148fd744c419e913686271fac1894fd5a58e36a27e9cfd71fa60cec7ea502b85921daa812d3890989407e8b288aca01b12b43b85007895a41ea802c4c71ffb0e4c1704fc78046005404f441184661042742c1111d093f06252876a9f7b) (q (ReplayFast.packedGroup 6 0x3e5c29e832d11861c6438e86d91f2a302429284550d85230e0bb874b0002304460788c308c208ec603929f0d423e520a6c74f0e9a0532023c7d9265a0cca000c001008e0cdc8118dda811f195c7c14047811e373c47088d30002062c0c6816f0222154c51085210a4a3d1451f80469d6f013419a40479e7a3d2c7818721009a011c2ba4a3f9e8e1d443a686350c6e18a47a448e191c2023c000818b022228fa6edc08f1b9f00040c58f409b4b00dc8f74a3f8a4e28fa678c5211e8d28fe7a08a218ea21d3c177904a91a700040c58e9c840f18a432b8eb0811f00040c58e9d0002062c0c6808f1e89079e3a8874d0a9a18cc31482071dba0eec7c286571f31023e000818b02de1d443a785310686023c1768527256248cc2a888d31442473c51f871f03ce3eaa51fd29b0aea18d451f83a18ea21d2c7a383a11e8528fe31d8f489443000404792b10aa20d0c0c588c7213e3d3445a8f0291a700040c58f3c811f023c000818b11c23d2c282803700a205bc3a7874b0a4a0cd446987c70e324814361841b116d2386000818b1e7d023e000818b1e7e05bc1a18051008e023a466c74f0e9a2332047c5030a62496448c91cf0e3218d404748cd8aa21c3245fc54f08961c3245bc505069210ca40bc5010a063e747c5935f1efd1fce8f8924a88731d4415982ad0e9a152c21c82090c651ade32786b68f531b647d7476f8ea21d3c17794a08b63010c0e8924686c3199c35b43558ea21224241847d1ee23d94177868686534b2421941e78a4e1d3c3a5842d0d861cec7d741918e3e4a0c03a4165a56218d435b81651e5a3dec02785010c6e3df42a48f810ff60cdc0e7842d1de222fc7bf4165a562149c17687510912120c23e81110d0e152c0b28fa70c6e000a0b2d2b10a9605947cd8f350a02013c3fd8337039e10b477c88bf1f49059617a86370c760a547c38355039e10b477b88bf1f39023e6a98f6280af1d2c3a687190f3100c63a692f0800305bc15682b104ee0ca40c880571d3e3ca47ab804f0a6600c47af81e700023d4402385050e9e1d3448c85730c6a1c6435b91e902ca3d62023c8cf04fe0cd2000ce9f03223d5c0f3804f02de1d44244848308fa0444176852725621a1c2a48f531eb6011c46388cf213e09fc81083b900023d540478ebc808f4ac42a48f5b09060444176847d0ea2122429386871ea6011c74f81911eae079c299816f0e9e1d2c1b08f5d0ede04b40e985b11eb21c6494d43618a66140c9b485711eaa18dc1b08f588edf4304153874b05621cc4216843c83cf0d241a18f511ea6153c958403180ae3a7c794804f1e0a0ca40c88f5702de0a9c1589285103209fc01881e7066e0d247a890c1065f413c0e741e7a3ea3bb2018c3290322015c7ab8f2902de3c1494291bb118e204c90285331d3e086c0e981d11eb23af40188f5103ce0cdc1a181cf1ea610b42c08f5d1eb61c6c46f41e78a023ca478292852376231c3678533116e15c42c081658c6e3d6a018c0310a024cba03ec3892141015e194819102de01f402b81651e623c34027853d00ea206413f876f1ed200dc0388337254e0d1c7c287f304760cb40f3930302823e5427087a90862499a196c0111dea0cbc19647f38e961d3446187191f3219bc3cd476f82de06447988075103209fc3a7874b0a4e079c860823b11861c6438e8f950ddf10b436141e783223cc4027816f03a20854762803100d6031c0608edc82cb0ca403e805705620ab413b871f03ce059435b86ef1e023ccc13285010c6e1fcc6ed833706923cac23081ce8ddf059435b871f0a5e015c0b7804f00ea20648dd827f118e237c461823b0dde0cd47b546ef8d6e05bc86081d11d8e000419b834b080a3e1a0b2c71f0a5e015c0b78635043605942ba856f06960d241a18501052a1bbc7b3866f1ee91bbe3b790c0852b3cbc7958f2d26be3cca0b2c71f118e233446791bb02ca09fc03a8f01009a099414a83350476430479541e780fa0ca402b82b1055a09dc0b786ef0436079c38bcf350cb23cea0f3c7170e3e14bc027807511c246ec19b83490686231c2b784ff03ce1dbe11d88c283cf1d443a7811103ce43043b7854b1ed91bbe38b86b7102e140478786ef1e65205e38f852f0ade231c8dd87f300ea205c79a47f38e3e1fcc451c04f0ff51fce78082651bb6118c6cf47178e3e14bc31a86b70e2e3ccc7808f350a02205c2b988c7213e22d43f9481786861fce2c08f2c8e2f18d435b871f0a5e013c03991bb118e1bbc7888f0f25360d0c2c08f088d6f1d443a586b68ddf013c03991bb118e206413f871f0a5e230c11d86ef0ff601c4000929b09fe00bc0a081d303a23b1a377c71f118608ec0278073103209fc19a83370686079c2c08f6d039e10b477c889d1f4916063a8874d26dd079e3678483090e113c7b281cf083610b4377405783223a9c74d8e970a661c7c0f380570df63aac2a58ea30876160202bc16f250a46ec46380570e3e14cc470856f066e14142818ea11d5a10b40e746fb8ea21d2c31a86371d521ade0e986b683cf05bc94291bb118e14cc3a8874f0e9a04449588ea10a0a49e42b78ea30c6a0bbc27e85211d5218dc3148eaa80fb0ca40c882b1055a09dc0b7874f0e9a01f40f3814d1d5d079e3a7874d03ce3ce40a6c54f0299079e02785450a9e3e5c78a80bf103209fc19a8f7103ce) (ReplayFast.packedGroup 6 0xcd40048f950a4a0004153847d1e8a49b407d43358e9a0cd428285010ab90cd601782810e860cd446488c7119e481484f827f102e3d747b788431d5a10ce298803708663adc99e935721421024258836d092a211a40bc02f050222fc40b8eef1d4201448fa4007a13e46ec3a8874f0e9a265461284fd0aa215247958f6d2176183c00348178a4a0a043a7874b102e1b0c20d8307116e00fc74a48178e761cc47d743358a620a043a7874b102e149445f85710ae618d438c8d530d86106c7ba8eff007e0c1c43487cd1d62014419a48bf8a4a14c401782810e9e1d2c45a8f5f1ea23bb4398803f0d86106c183885f213e22fc4668f050862016419348bf9e5205ec74f48b5830605e474d85250e9e1d2c75787310d861154466481785023d7440b884383063ab240bc5710ae618d438c8d531f59158e84f83268a77308c60c86a117e900be29d8009005e234c7a2453b8ac600bc004853b102e060c51f9172902f3d8c3378f3c8a7718d429d82811232231c84f88b51e0a0a0431a8843102e3ac2421c2810cde3a7431a881780a2210a2b1cf75005e19bc79f402f8ac600ba3d3c4631aa51ae679886cf055a0ac47ab827902ee098c60646a59dbe3dac02a8505241d17463a8874d03fa4b921aac3551d51158628285010ac100be2e880091f323ea47ba8f4f0d723e8c3a691eb05020004017926d1d9a0e249b086a510bd00be000802f007604f437dc1d11d991ae61b08f4e8ba317442b186b90c6e3d3c1b08fa28d7300242e8856300021ae402b8c9118b51ae638c85d10ac614ec1408f750a0a15b446386a5a13e22d478b46059eb2060c75445d180123e642b1c74d0e961e7a29ec73b1aa5015e367805725a9143e158825488533e441b08f4480130d9c0044339958a2b3c3018a8480eb05dc03a40098a7a143c000851b08520a0415982ad0e9a0ce4004820b2152309460f860517cd14f6000851b08523d24287c66d0a1e101a1aac3611d390ce63348f4e865f15fc27e4281866e0cbc1aa87a705020ce41d98a2c86730ce41a0833d1ecd0ce675283391d410a0619b83550f4e0a041978ea31eca0d1c7bb852787663e0a214c5410851143e26d8001091211f41b091c707690d561978281066e0d540e784db14720ece3a5874d0765136e000848908fa0ebc9ad83ac87671cfc334879886ab0cbc19b8001054e0ac41d9859b06aa522c827832f00020cdc1d9859b06aa4d6c140848908fa0eb43348a3886ab0004244847d06aa49c41d7865f07690ece197800108fa121c1d9918721950ece15382b1014d0d561598489054e11f42f383b30cda077a197c35505020cdc00082a705624a9c197918686ab0a0419b8001064a461c0e78355064b0c94751833b1d4110e69068ea506863dda140c4db0a7a0a0419b834b0a1e0e840b2818302f610e48118f2a887304442938a211e510e8614a81cf0002461c1aac2a70562413a14ac7190e9e1d3414a88bf1ee10a5638f8f50818710e403080c282cb0bbc18d80010ea21224241847d02220d549388527230e4ac43d381cf036a2884343823b0a56152c1be841b052a05947d3842d1f4a19fc35288ef23764a147884165a56214ac088852714420c6c00085630ade237c31a83a126b205947ac45638f4e0df40009271036a232446388d72376158c2d086370ba1158e00085631f0e4d647a1456389060bbc088847d0ea21224293868726be000c9428f0e852b0a5479a85a10c6e232c46f435580023d9c1aa8f6f0d723cac3ec806106660974628843108963db47b8852d0ac619fc91f46b9828614cc02784391eda158c46391bb0f9609740a68f0704d63dc22b1c8df0ac33dac1b08f3e86ab0bbc18d80010ea2122424182ad08fa0ac4088852514421a1c1aa82791ea23cac1318c0f0e763dd2287c28106360cdc3a685010a1e3d9c2aed2951ed6430c7ba450f839e10b440b44db85021dbc19b80011d4e3a8493891870f4e073c26d85630a02140c2ae85611d523ab42f386b918b5136e1408ea12562152c755848305de044423e87510912149c3438eaf066e073c20d87a706fa00048c3823b24e206d43b78ea71bb6136c26e850f1d4a18ec2168ead0e361a9447988d90ba2301a287cddb05023a84958854b1d56120c177811108fa1d4424485270d0e3abc5108e9b066e14ac00092710ede3a9c15982a70e9a4d7c28788e103be235446b86fb237623246e7800b0f9615bc36d89ae9bb704441408ea10a4e288474d92b10a963aac24182ef08fa1d4424486871d5e1dbc753810b066e073c20d92b10a5600048c3823b085a3ab438d867f0d4a23bc8d985a1180f3aa49ac8e9c91c34ac42a58eab0f4e0df40009271036a149c3b78ea705660a9c9af850f03be3aa437d83a8850314f41a4811111c228841a28e9b0e9e1d4417784fd0a963aac241847d09121a1c7578ea500020ab41588e97050209ac74e86fb180e373e0bc8e9e980f303451fc66f1d61238629e834506920cdc752814f8a4a1484270850505ca0ab4158825b253201240308e971d363aa47568e930a6610e475585a103d2053c75782770299053e085867f04d6137c40d814e8a7b1dbc29e8ea68edf044428d876e91a719bc7cc44398ea21d342a584391187196c314453d866e0cb67ab80010e9e0ab43a5874d05623c340238f3104ee05dc1308c13029a))) (q (ReplayFast.packedGroup 6 0x77e000935b0669016600484db0ea21d2c02c8f690a36077c7b585ef0cba3dd20efc0591ed200247b387510e9a077c31a863926823db20efc0091ece077c7b683b9065d077e2da80591ed2146c0048f6709b600043a882b30e9e0a9c088854109fa006409e83fb1d7e077c1c2865514e10fee00080591ed2146c219432f80b23da428d80091ece136c14080010ea21d3c08884370647381c6f28a5f0af613f2183c38501920fea0e9c7510e9614840e985f680b3001c7a881831d4100c602a83bb2041001e004805909b61d443a580071ed614842fb81d31e7d001e00480591ece136c14080010ea21d3c3a5874d022216d40188f690a62140431e8571118e0c8c4ca8c23182a307c2e6838517b23afc0e88675065e001c9198f71060e3caa197c281000211f43a584870a4a04dc217853b1edd0c8e018800906360da2183d09f23760b9c08590c709ae1b9c37591b318c216ec61a403180b2002414080010222146c0188f670ea21d3c4ca84fd0a823db41dc8c168063146c00480591ece00043a8874f02220cbc18383230c723db42a0803109f90c1e08880010012016428d8f6709b60c1c21bc3851d7e10ce9368f3e865f3d9c3a8874f0af63dd427e86511eda0ee44ce43238646269c1978c5a8647162c2bd89a909f90c1e38c87510e9e1d2c3a6899909fa1d0c7ba40598012136c173828100021d443a7874b0e9a044402c803f0646142c219851b060e0e0460a8c331332265c61a90a109fa217c295857f0a82150c2bd8c31185e18e42db8fa70da246ca183c4330a360c8c2858059007e002426d82810002044422e855d08360c1c43487cd086e3a922aec74f0e961cf4361445d8ea21d3c23e874b090e10bc7c5855d083e1824625899f0b8613f42bd8c4688670c8c02c803f0012136c140800108fa1d2c24384330a4a10bc22e85310e5e3e2c20f8c4b1852170c83f472fa3de47c440b445d9f0a3e541c0841f185110ce191850b00b200fc00484db05ce0a0400087510e9e1d2c3a6811108ba10cc7c28381186626644cb8c35214230bc2db84fd10be18e429591bb1f2646cc91985491e623e5c37290c688671174191800909b6000421983810c7a30ba219c5310646142c02c803f0012136c173828100021d443a7874b0e9a044435b926d08663b0c31b838900fa3e246198999132e30d442f92050b6e13f446491b30a9249e43688f8c8d6f00247a1445d8646142c2da8059007e002414080010e9e1d2c31a845d0a6215c4219907f119249b420d841f240a19ec8f78f8b0e761b0a22ec3230012136c18d828100023e141c08369182910ce28585310ae2232490291ef00fa3b0a191c0590012136c14087510e9e1d2c1918f870a4217bc31a84331f0a14c483f841b083e3e2c361873b1f1d0c8e02c800909b60a04000845d0e5e1adc4238799083e30644cf88bd06463e4245ec0010ea21d3c3a5811126b6148476284fd0af617ba423c2a708fa50aa35bc00909b611743978059000214c44238383211230a431d841f1e963e9435b8f9c908f0164004845d0e5e155c18d828100021e6420f836918311cbe3a7874b0a4a1b0c38c873b0e7a3e6445e8fa300024d6c766445d80b2002426d8281000211f4243842f0a4a211c45f872f1196305422e8c309197000414088bf0e5e23341ea88ca919b307422e8c54919730fc22e8c16917f114460a8c1d07aa305a397c0010e9a1cbc45f88cb189a0f5461c48cb8e9a1b6462c83d5188522fe61a86d918551cbe29287510e9622fc2fb81d31e9a1d343978f44917f1d347c8872f0005211e20d87510e961d34298907f0c6a17bc7d1873b0f35205e298863d12311e660008f9d26b63b2a3a1c57b0f311a4e3a8874b086617ba304cc33133230a427e86990afe30c22aec74b1832308c34c8c210e7e3e3a03ec03b00f910ce32e8f8e866b197476643238a3600040f3cec724da3d1a02cc05900123bcc19a84db0502000423e8487085e149419181e71de90cd6000838107063bdc9ad8eb486471cf43a68c15186230d42288c2b0e5e1b6477e41e78ea21d2c29881e71d6a422431a863d0bde3bda0f3c00124da3baa02cc00909b63bcc02c874f0e96079c361873b1dfd079e0048ef306360a0400087510e9e0a9c3a582b102223bec12a853b027e006402184fd1d2a0da475a901d0a823be202cc001054e11f43a582b1090e148429293f11dee3bec2178381185230cc3508bf6805f182430189a50d26311a004c059066a00bc14081e700123ac47b185030a62473c46488c7119e481484f83228013079c0048c9086473dd413f87430865079e19a80590a0600bc00482810e860c8c38c87351ee2079c75792791192231c4679205213e09fc21943238a061d2c3a687990c6a19bc8b985310ae2233c13f88c7213e232490287431e7e10cc74e41e79ebe060c7574059805e00247cb92b3005e00247cb8f69066a1d3c156874d0562157427085210e1a1c3c7c884311e1a09dc7538059050200dc40b917300e21f1484f8327064614dc0f38f92902f205c7c988438cb6174240bc03700b21434347828100020ac429b832710da481485083891d8a07443e786cc8abb00bc0048f97066a3d5c7b4868f00021d443a782a708fa0ac4243811104aa10bc77a813f048e107c00c8bfb09fa3a9c2a881771e6114f6337853c866b) (q (ReplayFast.packedGroup 6 0x3cd460182650a89015e2a9854f1e6a228c7d340558ea21d342a588c28063002400185010aae0a0431b852d00623cfc74e91730ae2233c13f8eb71e0500c600480570a5a000c31b8501050200043a5803100da48141ad80550306308c60f866f00f200dc03e93610b9a1bec5ec40798742059202ac0030a020a0400082a705623d4403e80551d7901b629686370a020a044648571269a060c794835b204500c6001850105023a7c01888c90ae215b4390871f116a3ab2018cea1000614041408001240a01f4748803124d901669a68f2680af000c0038f651e823a8c29686370a020a0400082a705623d4c0c189191192481403e8ec100ab074402586cc80630d6c0a74003800e000c7bd83611e81000e3b7842905de1d443a7874d0222000c2a584fd0c52148432b8fa280070a0400082ad056200c41b085611ed63e6c172805506b6015c7ce80590006112c8c6814c80b31d3461289930a5a4dac33f88c723663e8c2fe866f183d015e1b0853d1f4501561b0860480630444018805519e2288202acf2702f60d52018c0311e7d00ee75b8f0e806300c428282ef05021d44244848308fa04447a48f470a5a14842b989190d0e18d402b8f4c80630a0400088c9240a3d1c9ad8ebb00764d841be83030cc63d3a004c4db001203247c3400980123d9c0038f770ede3e14282828100aa3e2c01880591f1201b47df40599eaa001c7bb876f1f0a01547c5803100123d9c28282810ea21d342a5805900f218d43158f4303a207f47618f2f0fe601f203cc0071eee1dbc7c28f5500b201547c580311ece0a042ba88c9240a0e54779406d9192481403e807880ab001c7bb876f1f0a0bbc7b3875109121d3c241847d02221494510868709fa14ac2a58f890c6e3e3479785051eaa05e40c88ea480133d9c0038f770ede3e1428284db050200043a5811100123b0c0858f87071201f490288c900aa3e2c292806d144230cc5ed8f2f0b8a4d3475240559ece141403e920511920e2417280311eaa3efc7c4854b03be016402a41df8e960164619410b8ea21d2c73440558e9e1d347c780551f1a112c39a870c80ab4dac33f852f118e01545ed898b0b7646ca02ac5bd0b9a265c8d940318e423d52004c001008604f436682a705624fc2003c009000e00c402a806d1f0903260e98f4280f30324761406d9eaa01660c18ea480ab002401884db0a361a4c28d803100b2002426d828100021d443a781111f0e01547c485370b4201b427e85430a8e3e3479780791d86507c064c1d11e8501e6085850b05ce1d341c4807d10be427c8d984d70cfe1b4c3718f8b0e7a38d2036c03100123e1c02a8f890b420164285851b09b60a04000874d00324a3c0da806d24da3b0c1c4807d14fa297c4318603206101b601886b680ab00c400480550ca23e3a02ac7510a821d3431440318ea21d3403680310a8218a432a86511e9d00c6036805900620e041c18055000201e49ad864b1d9901e603c805900620e047a3407980da01640188381000e002426d87510e9a074c21980c91f21015600484db00021d341818f911d8e01548f5926c806301b402c800909b600c403c8f4506063e443a681df040218ba0efc5d11e62142c14080010e9a3b748f590c924da21b4762920500f901e6018800909b60c6c14081e700da00c403c85d10012136c18180070c7a0326799817b1d5101e6018806d00ab01e43a882b3055a1d34314862f0a9a0822018c06d0012136c140800100aa00c49ad81d31d8a032403c8eb2806301b40ef86591e8a01b40ef865900b20a0403c8ed5006221b49029361007e3baa03cc00100f23c9c197800683bf015403680070012136c14087510e9a19ec2198f990192077c2d88eb902f63a420efced302f63a4a064c31b0645015631a806d00b2001c00480c900aa19ec7cc874d0ea201b421980590502242c0ef885f213e0fea219c1fd0a9a18ca1fdc71905021d3c3a68f3b09ae10c480b92d480ab18d402a80010cb23d1476a80791e4e0cbe0bd8e9c819301b432580c883bf14c4282934a8193002426d81d31e9d015602a83bb0192222a036c06d03be001c1978f490cd63ea2197ceab1f26060c7ad432387760c8a036c1df0012016426d832f1f263d2428d83031f36142c140800124da3b2401d807d10d21f340368eaa865f01640ef800909b60c0c7cd838106360a042ab863d03cf0da46f441df8012136c02c831b03be0ee40f38281065e0c0c7c8863b06d237ba181c7510e9653b20f3c00909b601640ef81e700b200049ad800909b6074c181833587063aea181c3b90012136c18d82810645079e00484db00b20c6c0ef83b90502000433a81e709c249b419a83b900b2002426d831b05020c0a0f3c3b900b2002426d831b0502079c181c3810645079e1dc80590012136c18d82811f22079c2928f9d06060cd6763838306470da46f243038c6a0ee429b800909b60a0402181d1248e1a943908f5883cf00043a8874f022249b427e8ec70706297a0efc3b90ea21d3c088851b060613f452f83810706079c0ef8fa30cd63d1a0f3c0010ea21d2c2f781e68607146c1dc828100021d443a7874b0a8e0c8c2f7832f1e6642ec4368f47240a49b4763803b07060c0c6f290a10afe106c28686c31f390cbe1c086391c0d0c8e28d828100021d443a781110c6a0c8c1c0838303ce) (ReplayFast.packedGroup 6 0x1ad49854383893e10ba0a2c22f028908f68218343069244b205dc96909ce008400c8027019200141d0839f139a05041c1828f04860a3411e828315be268c51a845b15820ed44f780bb235a02a43ff8ed10c810ed60a892fb0e6e065a1c1c96901920ae41c143a188c60e121cfc0c912d229349f28a6b073e116c2308ac1155a12d417b8409092a0e8414682470506268c2108a351122468c08191ad014227bc1d4c215291d0e86526896914d60fa417782ed1fba44b489783430fd601a4203858d13450e7e0648adf051e29344b48a6b07d200840138a8d017a0ffc0559038872b1e840414285844e0a141c4c6e104dd0e1615c8adf051e0e0e16e885123464fcc5464365857a49521b0c2c10fc649fa1adc74b094a47421aad1610712402219ac98107c22a72197cab30e9a2aec27784f9154e1c343d4432d92a6420c49c432392e20f84549431b89460c2e04e83b4861322bc8d5927e860f0fb4262430385e20bb497f425d82e2097214aca7d257e2772140c28114e217344e742818b8617144dd425d84c62642103c4af107908061a48fea83cf0b1493441df915e131a0e9c2ef05da015c3349119067a3f6a0e7c10d021e208a0b2c217252104e6055934e821721fc1c540cd87c2297a064c969000a285a047c08f14be0fac549408f87aa0f7c538407d883e0c2203cc4e109d617ca036c04d00d901be283857080db00d499c4059883e0e54123920a80af3f5c7e94047914e03ea01dc6bf24ad00c60188c551d0615a46fd40318062314c2b28c1c8063159c2b58df8805f001458d400985625052003c3bb07723b82001c3ed1c5900060048463000600240038001230e1224153848308fa1d2c017830b0d0500be001935300130a9c00181cf085a00042879186800f000c22c8455039d000e003800300c2154c1cf9022800700c479f8003005e0a0400480070ede00c47a2863d1b4a48144648058806300bc003876f0012000c14080311ed23cc401b850b0702013c85088690f9a00ec03781771ead00ee003876f0012000c1e884db0196033476e85b11d8900c6017800900060f4426d828100021d443a6863d0a0200c4795853302f6013c9a68057118e078c8dd87cb00760e1475f926d0b62138476b87490c663db201dc25d000e000c1e884db050200043a68c15186a053414a8f7118621bac22b8c2a8063000c017863d00120a046d2920511924d3401881831e5100c61408009005e000c31e8da5240a23249a6838107a2136c0008c2f123214b438b402f800e1dbc177800900060f4426d82810ea21d3c088803b008e3dac7c8803707063b1c0178f9b0a9613f42928f9d00623ccc0bd804f1e8e16c476f80cb00de1f1c90283951ded00c60238007005e3e6c000806112123d1a017c0471ed6001c3b78f910a0a0b9400183d1050200043a5874d022217ec31d852d00da3ccc51085251f3a01e401886751232307c62f8c5d1192294461e8451005d01e60238f6b0006001c0368f3300c200043ec8553257600ec1c18ec70086074409c921508964a72036c047000600ec7b583831d8e001c3b78f91001200dc1e884db050205ec2698edf0b623d1a023c03b00060f4426d800126b6074c19a800307a2136c036403b80060f4426d8079000e1dbc00183d109b6011c0048037000e000c1e884db0502141484d8869240a1f34464808f00760c0c03e86350fb900ee047803b0011023e004800307a2136c018818303a63d62018c0070ede00240888f451e8e05ec2908a211e4d001e00183d109b6001c018808f1ef500c60038f6500623de400183d100120da426d828100020e0460a81831ea500c600480071eca00dc00183d109b60a0400081110a3600c47bd850b0702428443188d9021606d40a78f7d019218d4487873f1f05053e31c83a88217001c7b2800300623dec1c08009006e0a0428590a110be46ec28d80010ea21d3c088928f003213f42a185471f023cb403a8f5281931d443a7854109fa29c43288f828063001c3b7800307a2136c181865d1f05002600480070061002600380091d45030e1de8ed8811f074c7a0400980060f4426d80091d52074c74e407d85de000c1e884db0ea21d3c088852103a64b1427e40799ed601b60e98f3e808f3e440e98f44801300242da82ef00060f4426d828100021d443a781111d4e3aac750863d0a960e0427e85251d5a011c03691db119248141ca8e9480db3a9c299852f1d363abc030890922e630bc61887350cf5011e3908e9e8013000c14080010c723a9c750852d1d3a011c74890891216218c44780091d26373c74d81fb2575002631c8008808f000c75083810bf60f4426d828100020acc156926d0b6213842928e931d5a0ef46f28047242a018474d8213266d011e22584571d5e1c6c7044009877a0c1a001c0070006002475380318ede3a8a004c0030012001c0188f79000e149a018c00300121dbc1ad832c80070024003803100063d947b685810cae3dd2001c0310012000c0038ea30ea21d34755854b040d000e0188009000e011c7be8003000e3d4c0c18f7d011e3e0c14080010f4e307a001c0370006140400382810ea21d3431a8f4110863cb4956804f1ea61fec7c0854906ca18aa02bc17b009e2412023c0310012000c280835b01860d6c2ab828100020ab41588f5b0306015c02382771e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc400c830108c211549be842706b604ac25f4019819a00640e985fb14c61eca066c1d3019a25341ea8952819b074c1f680cc80573a1c1f683f3148100661ad83830256074c53e80190ca2196409582ef05da00ac1b48a5880570bbc17683e52236442c19d911280330d6c09581d314fa00641ea8aa280330e0c88f84af06b604ac0e98a7d0922131445c87c1115e46ac1c1802b0042006417680270c9e0b848bc829506aa085c10d81d113621fe44054383895e0d6c09581d30cae19341c183d10bf64c1c2bf82bd20f50a5614a9307160d0e0e983852686030bb4179838283a70c041ad82f105da074c636864b0c9e447a0e9c35b0ae60c041fe835b0cae1934983865b025617ec17782ed03a615d402b8a588aeb124c3d941d385da29540e99110875b3fa42c58ff286030bc417683d118da0d6c2f385b507a20c0c09583ad066a0c0448d91ab09261d64161893307c226fa27cc7b90eb113be44084c2875b26241f08aa286b702ec978832301764bc411e835b0aea13bc3a685fb09ce0bc427c82ed260e16dc25183ad0a361dfc202836708be1b0c2e68af10b7a16c22e6c5cd0ba2461438e91448ba31c6c39091528b9b45448c7871f230516f657889d30b8a2bf22dbd3070502100c8bc435b86b64bc22bac4ef25e21d3427a84e70be615d43be851a8aeb4bc4277857509ea139c2f885f30e9a17ec17782ed0a360b3c05d84bd0efe131c45988eb01f60e94833916122d642948bf913f01ae10ec3af86451589162e19d8ff88aeb13d427385750be50a061408af713b2171c53b44ef89de4f9420144ef8b6e4bc41ad80bb047a13d427784e705de0bb431681fd042a43bc2ca858b22ea0da47fb817b132916de978835b223d16c632184c68b2f00040ee458b85de0bb48b0916b067645d22c0d31326210c9619292a68aff1ecc583435b817608f43be835b0f450ebe17882ed094602741d7457b8b12040a2bac4a10be1150615e92dc89af0af484344d385e20bb41e883ad011d0c8e095832307be0fdc4a9441f892615021dac2b90922480a18dc31b12e20fcc527431b87ee0fc44a3430ba3160fac5bf427b86863f9a12ec791270108f6230845b0366118c095840508c208f4540848f038a1b1c07982b9144a0514504423d88c60bbc98c8971128e0f7c18e916b0e7e09ea0d9ca8512c22a9c055848f261d04ae185845b095e04ac542896107c202ac08191a3115a1184260848f154d04ae185812b08c6251c98c8a4482570c2c3ca84d702562a744a983f320f904ae185879509ae11840138021017a1c643a684ef09ce0bbc27c82ed07b60c74269851b063606cc92d812b26fe1e2490f82a90542165c12e873d0d9608ec8df816f076a107c3f6823d226d107e17782ed21d63f2c1a490ec876b0bbc176915b1fe20d248b7425d804213bc90f84e705de00643a082550b1a04fc10e90f921be42e412e911682571c6427784e70042006439b87310f0604ac90f816b04320ed40cd82af054a4d12095c2ef05da04ac8ac9061212a43ac896889d22ad04ae177857522da419489b909921da3fb420f824702ee04aa2bac2ef05da08f41a48fb71f663f2c44e8fee84f70bbc1769155040245a20d9c74d0a360c2c3ca84d709de0084311827b243e1dfc0d944d3866e0bbc1ff916a8367188c18584610f2a1d3427a84e709f2009c28d831b0f0a06cc2b987410d960b1c26982b48ae70bc417686530c9231b2269c741049e065c120907d135909ee230879509ce00ac010801909f2009c16986f904fa051413d87f9054616343a084d30d9515b6260855d90fe22ca29ec31d078d0c2e29e8793260e17941678611061514f629e8493153a4c644c0453d8a7a1d3428d84bd063615748e9856184e61b1a29ec5270a7a297c8e9894c8a7b149c29e455d953a2a5c542855d104114f629e8a970a7a12bc54e84c30abb0af445788b923561f041c3885d201e1a3c504943f1449154e1f692028a8b0b541da453d8a7a0f542a0c2bd240514f68e9898087270e4c16e453b85120b8229bc3d5098914be2f193068a4f124c2488a768a37128c8e8450f82064fcc05489e68a174c2c332876a89b7179496043f58bc64b021c2c2cd0bca1d92064c2cd209102ee4b480c901760e12181c4a1060502ee05d83f50f2e135e16784d3a58218442f282cf0617129400c802728b102ee05d84e709f22b9c18589a3019208ec14684d308c22ab436586a120b9134e064823b15ce139c27c82ed05e62b7c3628489091a125c2178aac86170c2c0644429847a1fac7f0430b95ce0fd4214821b0616122456f858d05de0bb4231805714990c6e17882ed0bce0c6a185c2f105da123424c8a6b0bce0c2a244c28f08bb0af421bc7e310b910ce0cf80b7286110a64e6823b15ce139c27c82ed05e64f3c53584a327ee214c8d5927f155a1184362842e87eb0fd415c80c887f70f5c95c43f5819225a41fa8adf051e10a48d282e087eb0fd44e6802b0042006401383fb15ce10cc9e78a6687f725a456b80830f220fec57643cd84460f32219c4a307ea139c27a82f105da17c41d6846308090fd6219846308c22ab44b48ad7149a0fd405d802b00420064176802727ca299c20382f720c510ce0648adf29a625a442891a30853020c3d1835b094e4f4c54643fba3322a321dac623041d0e862f293a6873f) (ReplayFast.packedGroup 6 0x3e0a03ac0551f5e3e647b180011e4a3ac479d80751026203c84b8efe80ab017402a88f51f5d0156003805d00aa3d8c0008f251d6205f401a87510562121c094873d1f5a0d6440391bb00ea3cec08985470b0e05aa094cf63060601740308001054e0ac418082531aae099478b40619ec61c6403082f31f5e1c741808fac80c31c647b180010e9e0a9c3a5874d05623e6439092d51f5a1c3c27082f080bb0c6c02e8f8306660ab4158932c80bb001c18d81130ea21d3c02e8f990a8e13f40ad818f1e9d01767b180011e4a3ac40be80350686141c78b806d0f8e203c177812880ab0ab4158805504ee01547b180011e4a3ac40be80350ea21d3c3a6805d02ae01840b1815d1dc63e0c91e815b1f320d0c2988c2517ce02a4047922082b73d8c0008f251d6205f415382b10a2e14646ea8fad145a09145fa40559ec600047928eb102fa1d443a78483090e01540308f831e2e07a47d7844f04ca10ec6048d9b02b628b41a1923d0a323e620f4c0611f063ac40008f250e9e1d342a8870f0e6e1c648598f9880ab01547d781e9029b05347c141e99e763d8c0008f251d6205f429f81e910320c8a0f4cf3b0a7e01547d78f6300023c94758817d006a0dac0f48fad06b2201c8dd8323a54a3c5a0f4c74b0e9a1cc42ce92a105e6106c7ba88b71f3101567b180011e4a3ac40be80351e7601240398813101e0d647d6881904fe098c15982ad1e2e01b403583231f06017c77180cb1e9e3e3c02a8fa9042607a40558cf486474a84516431b855a0ac413b430180021d3c153874b05620c02181c0011e4a1d3c3a5823b048a3eb439e947886030944a3c42f38e9e1d344f542f184a2494a177c0011e4a090c77f42ed87c2464211ec3f720f5074e15782a504a106ce3a5874d0e7e1e6a066c11b038102ee00385212675008600388a527d5006613e87770e6a1e82003c0210176001c00c84af0646131c45688b923461f0408180a1019a0d6c0d9832d05aa4874171892c836702ec25780070646131c45691a302060284066835b11721f0401080192632143c16a82e1243a0a4c4ce40cd8176001c1919126805722e4013c7c127ed008605d8007047a15d2003c0210176001c2478a8126322562003c02b000e1b3c2c780270db602ec25784c3261e22b48d180cd144a254c94e8382819b02ec98c80cd253a2512013c1b3004d008622a8020811f097c8ce9082800f008422a8007036602ec0478a5315662a5c50d848f07b604ae15c9202811f008422a80070b1e02ec0478a47148a280c24782b9203e4c3c1de9108811f02ec0478a09263224fa047c0bb05720d3c8844021804200ae2c780bb095e1dc44908881000e335c263849307a200ac18d83030669008605d808f12c24c64010408f8366163c36c802792f206cc2b980ba800f023c095830108b2001a010c1b30b1e2a5c36c8a84800f12fc0d9858f017612bc0038a97150a0bb48ca90f2800f009c01080bd036602ec17882f3000e146c5f681d3078a4112176c1b3152e2674171c29305c104ae04780bb095e0f441fe812b098a22b48cd845901760b8c4b091d315090b8e05d858f036612bc8798574811f023c09580bb091e06cc3d0845f08b20cbc1e6412b8176117c531408f8176163c257808f07a21314456919b0f6611641b383390176163c98781c500a6403429a81b30f421d1c25782ef05c60bb487986e301d610ec21a892915e245748b88ff3111a17f4282803700f64aaa047c58f017611649c8901f115a466c095930f03661e8405d858f095e0ce404790f3078a2a5a095c0bb075e04ac1e6c4bf0a3506ce23183cd115a06cc05d84af08c2291c269c48f09850f3623180bb0b1e466c80691a30992116c25781030ee606cc3a38a4b086a1184523848f111a0f04522433b8d6a095a19bc2b924dd06ce05d858f066e0cec18d84c7115a466c80688b90f82468c230845b05de0bb42cb84c909a60f349f2840714be2a040d982f7087645521e6d3f723463c7c05d919b201a1b3c4e289b30b3e26dc16892fb0799134e05d833706760c6c26388ad08b611842d8433b81760cec1a7c3f307b6254a19dc0bb0b1e131c456919b2346118422d84af0206132405085970b6e3c7c051833b091e0d3a19dc0bb0b1e4034367846108b600641778aa7067627a421d915f253a267c5068069051a3f7a1a7c45b150a163c05d84c7115a466c973900d0a6a22cc43b86350e8e12bc17782ed081210ec44685a30c2623741b982f722ba45541a7879709a619bc7eb45b78176131c45685b192a6165e2c791a3017612bc081919b25ce1d1c98c83c112b2258424792fc8b1f2a8c05d93191311162e1fb90048aff0fdc15b457592f215ce98c8a968a4f12b426bc49309ad13d64548fa10f41139e1fb84c6878b0064177916b078a45ea269c73f0f39001e00c800688fb0af4363442782fa1eba1c1c1391e3e279a183c4ad060d09b6136925086b70d6c4994173883a05cc0c090f086b702ac4df4355830605fc7e2433b95762a9c4388a2886030bbc176858f06d10a56050931683a7074c4a983ed14bd04ae23e874b09ea139c2f8932502550a0630780ad1f69074e1ea83e1129904ae27a874b09ce17dc23e84d305023e1a061c2b30b2d001e06180071f120f1476d40c380320bbc7be80c31eed033605b80ab1271006605d80cd0706)) (q (ReplayFast.packedGroup 6 0xc94574839514620ae41418739097604a4138826b0c0919ee25791a88a170b3c252850a8cc7284c1f68a048cab0a341438a008ca70b242a9464d92fa25b420f83df129d191615c83828c830fdc1f08a8e8c7b18f425786410c870fb41fb8a6e8c7b12bc320863713e2278c4fa863d13c119064b689751286252431ec2891ffa4e7231bc34101521622319c0a9090118be249830e8b3b0b542ce462b822e044416282508c130a1c16e460582260444856905521cd17de08b8111203517ce42891a3233616a22f8c28306c912262498488886f0a3c21b45d1892616cc2ded1f9104116de089811704f30b4c13c45b389260e1a2d8c4af09a516ae07990bc8b534d3ca2592e68b3b188c10545978926130a2c7c2b9057626d22c3c4ad0ee515d6249867c8ae702a481a456f822604449844553822e044412845498ee618e4262453f8e6609e2299d0110915062608981110311148614182e08a374fcc54c4519930a4fcc54f43a1842e0e82287c74b059e477a13bc4f1022613ec08b827704fa0b4c386450790a2119c83845058f42481a281c4af097612e472a4481a34e0b82084c283021111ee2e9847b0f1a11dc2409207054a16ca23dc2a10556481c23d85b289ff06cc3e944fd8e0a0cb205dc2d10352083c16582b5046a08dc05d8095013200b227cc3d720ed132e311816c890f120c5c283df1701120e1f983f107b62e8a21ccbc3178e1b6c5ba4425a4f62cb459b85c316751036107817f0411102e9f280fb094a17ba158c2b1000209421fecadb28250dd60d78374878b374c6de8b7723a6124c6ee83c5079b129491143c59ba602145bb8dbd07734fcc1f087de87671afc206849a875f0fcc26343838922154a1b5c85705c10d9e8d2908286b704e43fe82ec86b312a4269434f87da131a1a5c7050e02016a1a0c4af28250c3e15e830e86730b3c2529314866b21ac21240bb835208248ee80bb03b50cce2da9072865f02ac8b2432d897a1e1a192c08312c90c8e3b384770f16477c0c8431b859a53e411492070bb6016a18cc549240e16a4035430380be1eb2180c5a90a96016a179c71310621c32022c045114e0c64291876a85e316ac040837a800f001c68d42ef800e4932156c0070d5109fe00393ea84c3001c7e64253800e50ea124c00728710916003922483f7001ca2141e9800e102a0d9c00727d10656003905e8323001c95a417f800e4cea0bac00726ed05c6003928882b7001c9d2414d800e1bca093c007265502fe003932080eb001c98f4073800e48ca036c007210101ae003902880b7001c27e402d800e00b202ac4bd0dee1e1a027c055009e1cd438a404f80b6013c02a806b00da3c9c02a805b009e01ac03682b1055a09e47a68f3d0002155c0ca80750e3e098c607873b024d01b63a5874d03d201b4797834b1d3501b638a873b029a1c6403a874b0e9a14cc3cf86350ade231c8dd806d1ebe02fc78a406d80ea4a14782874d0e961e7c31a8533029a000415882a704a601d42ab8191032e01b475682451d3101ae027805b00ea155c000874b0e9a065c6118c250a4e307202ec493095a13e202dc00105620a9c128805b00aa1d2c3a6805d00d6358c6b285271abd017639d871480b7015402790230e961d3402d81e90871016e02a804f2046155c00082a70e961d341589173033610e4906832500b61cec129807317fe30042938bfc80b7017402a8001054e1d2c3a682b11aa6056c331825300d62ffc6008bd517fa016c25683a311562fda094d3f90ee101d6000812900ea3c72094c00102fe05e478c412780020ac4153825300e62fca03ac17f02ea3ca2036ceaf00023a6474f82ad05623a6c13c81712669013e027805500da19ac0d9406d809e01543a8874f0e9601d403683b30e7e354c09480011e7a3c6c0398e9d1e8605f40934129800e147c880412797ea0d1c1a08f3f25b23d0203ac001054e0ac41298739060101ce0008f3d1e3609147a5406d8e7251e2035c00100d63c7479182471dcd01ae8fd824504923bb202dc0011e363aec0dd8f46809f3d1400380011e423d5c02a87510e9e0ab43a682b11d4e05f401a805b032e3cc4027806b00ea01b47cb827904c601cc4c78c131026203c1ac8f95024e13f42a58f9302523e1433786b90c063012094c3471ed21cec0ad41278e9630440008f21006a13fc291851d024e3da47c883470b8a3e143378c0c80db3cc40008f21006a3d5c0be874f055a1d34158854f1e1a09dc130870f0e321cb42658f9480d7015402d8f310002065c7ab8f211d4e05f415682b11e1a09dc80a405b800e00047908ea7006a3d5c0be87510e9e1d2c3a681131e1a0134035806d0f8e1f14902880f213e07a41ac8f851f2a016c510923309fa3de4094852b2471016e0008f210a4614747b4805b1f2101ae753874b0e9a01d40358f69068e0bc2035c11314423d5c786804d00023c8401a817d055a0ac42918f9506b2203413f806b05de3e140658edd26f207ec9b140758e961d340f4807485e307a47c242ef8e961d340f4c66f0f3d068e0d1884882b71d3c3a585230ddd053600085070a063c8a094cf9307723de203ac4391f0a3a9c1a08f7880c3319c0558b2480bb000415982a703b60c1406140559d62017403080551f3201d40a6800121663c9203ac0011e4a01547cc805d00c23ac403a90232166) (q (ReplayFast.packedGroup 6 0x79416591df05a60b0c15e82df10a2468c16b81e504d6086c07c82cb0e9a477c16982c3057a0b7c42891a30bce1c5c1a0838313c50b0e4be89f9135628f40548287090212bc57140f984d6079407c89851606219c42991ab0bce29e424c867d0d1e17dc50f927f10ba2adc57f845315962ba41f6907c81f3079413582c301f22b8c2f38a7309220c1c45691a30df503e615e80f90585179e04e85e70a1d0b0e0f2897d126e219c428919b04be253a135c1e5058609ac3aa872d0e4227e2396c1e50eaa0b0c1358493095e474c1fe89e485870794161826b92fa24dc4338851234609aa07cc0f90e5d0b0e161872c8e5f0b7c42891a3269e1462396c4f709e213a427d94408587079457182c30e2d1c8625783fc8e2f27b454484b907f91c4e3868a9e8e1f1d5416f885101f21c3c54c89e5144626f43a2819f219d1c3e3aa91cc8e1b124c17646fb92fa3c7c4fc46f387ee478a377c2c51061194e4769280868b44cc8a183452279143e08a81110596078213bc62f12c907960f2827685b3466c918938685af24dc135d083129d079600b850f05b209ac49d82b912ca12bc16f88512346466c08182d712860a0c0f2821905aa25b44c29199129d0b5e089827d08f61b3c806898483cb005c49b826b12760ae4089894305ae089c3c88f6103ca43a216cc017125625942578113022209dc19d893b051a0ae416c88591102194c96086610481194e00b822312da4f949ce894884ef005c4b284af04ee255424790870572194c49d4277802e25d408b939912760a3c17088512346115413b895d2786250a373c12f21551b46250876a8d9b460497687868d97163410c81988d87035c02987a48d7308d497546b38d66033a35bc21723b90ca61678fc0806f00dc19446a981ae099407a4507a7ee141c8984663851e0e4a1f8c49100de2c4c037848f162e4f9432182cf08c201bc25783f10d7e198c58f8b1d16122c3419c82bb051e2c8c16e885110b2468c8cd888102064b9c26383bd1629198e0378b0927ee216444091fd098d16de15c86628a2312b4879407d807e01f2265c1831d6d08061a2820084d70b24135447b8df216da1cec79308f50bc616a84ca80770b2401d42ab89424392020c511008107ee15581fa854f0e7417840c3854e030a352c8591065198e14193268ae30b1c025431385aa50ba156c2d105590c46188831285670aa47dc41fb856607ea1f8c06f0ae20fc49fb8b0887e301bc42c888108be131c1f88b108ae3190c16793ed00de2c720a4c4bd00ce0dd41a5406f892201bc2b8814908aa30aa0a4c5710c86198c2f1814909361a9422886a9187e305c5fc83f322191aa632183cd010a0ee2352c64300de0f3404283b91871198e03786430cc6313c1e68085061a30e2331c4550ae1173e04283cc80df12440379319184d01be0378571891e4c6461b4531898e173c940433f8372214219cc7930c2101be23086430cc6178c24d82cf06724c1c9f6929f079a1e4c347808500de0ee461f406f8c86178c31a84690d4a1b6494093192032247449080a523ee1eec440824d0e46131c19f90210a62032c43988cf00de15c42808fc28d4b4c646214663a7ca190c16786630d270f841fb8c3c8cc70adc26388ad23464f0c9fb82df17ae0ae401d8bd48c87124c5908fbd27ca2f8c15d82df10a2468c32145e1835217821e5c46708d60f2c41a888905324f2a321d3f318810e4e1c984c28c531d2ca79460585aa0ad22f9c5f305b909ae08b811125b503f617088512346120407e84af04d628c22ced4f52785163e31892e88817044c08a859c87430b341d040f9815602a44f24017802e143a07bc4ad20d1005e00b80f7059a13dc27884e909f6044420583a105a203e4574943723422a2207cc0f701f2044416683a10c86005c302862b0b1d181607b80f9092229bc07b80f9079a02141868a5a8b1f12bc26288b90f8222b483d82e10572287c9c98a00881703dc07c8017059a0454088840b0bca0784042862b0b1e27b44f1864513bd163e2c784af0c6e0ff415c86628b1f284c4138ae88817005c27b84f109d213ec20589ed15d21a5ca1b440b81ee03e41e681298c860214315863713c627c44ef84af092200a615c823c802f03dc166874b022a045c15a80f9002e4c1c2f2832500520f34192864305aa3984a2d911e8053045408b82b505aa0b4c27b84e90816021431e401781ee0b3407c81150e96045c15a82d505a61e4c3c883cd010a18ac27b84f109d2005c00f802909f6009431e8a67142627b4a1b94c307de0ae405487bf05b503e61668115022217b404e81e081ef13c4274811302220f3404280f90a3e03dc3438fbb0ade1e4c3c8859481ef04a407c851f002e00941e6809f01ee021427b84f10226007c08880bd0d0e08347dd86290ca21842094c12913922a244f691af15d104a609487e110ae163c9fb89da82530f3404281290b1f12b41e68085077227941fe82bb137904a65748a9f13fa0f848a440f9802e00941e6809f01ee03e410f86110cd62b8410e40f9802e00941e6850f013e03e407b82d105aa1a4c11181130222194c2c782df032e214442b85570c0a04a48d188eb0b6a4fcc54786410c8d1a4e00b8025079a027c07b808502260444308866b04320904343c9a10772266a341c2bb07f918163b4876b0e721e82094c9c91426) (ReplayFast.packedGroup 6 0xb9417582e9092e1a841b543e3887e259c2358aeb09ee2b741fa83e315a906e60dc82d902a2088a235c967059e0ce4041879115ba12d40028a15051e172c240443f89520b3c21f846b0cc2183c19c864d0aa62ae2307c4a9059e0b941758aaf15f6123c2a984d30c1e22bc3c8886109f64c2a330c4a90e8e13dc3268aaf0cab123c2b7464d859e0b94175852f27da1e5c3478ab1091e18f644984c288d7118423584f70a9325dc98c8a9488d710fc167846b130e0ce44b7446ba6322a841678339152110fe21f93e508d60fdc22f84c711721f04459887727ca4fdc31e8549137111ae49893f710b2220426383df12a110fe235843f0aa619064ab931914fd154e25482e505d6123c26985530c5622bc38e88e6887f12a417282eb087e261c4bb89570f22123c269930b115e1a3c473443f89520bac17382e907ee162c26388ad1172226c3e0824d087e0b7c132829b0572212c2478ab1144e2ae40a28a0a88d712a417582e90e8e13dc2358a9508c229fc247888c8c7b4f94230912713a118ae17582e909860e4c456829b109511ae1ef846a8b7b124c2de885c8c1f2c0419c8aee8bef0b9417582e91ee622322f7c3e11535179e31194e08b9702ac54545958f3e020a2c0c2cf094a01141e643e387c62a2a2b7c2eb05d222322b6c0850ada0e322a9c2eb05ce09348ff83588a930b941738565069902f605e92e68a7f1afc829446b896e0b9c174846a8a3f13a454d451b85ca0bac93f86a1122513a605584e88a331a6c147849906c9143e05b84e889ff180ca1244fb8d1e108227bc2eb05ce12cc36c884525010f8e891888707c513c61eb8fb487c712dc17382e90c060f8a274c2e705d212e4914810288f716d4194446ba246180c8054433a3464fcc54d441d857a0b72205c6e101e641b21e5c2bd22950dae44a887886cf02a40558d1c815b02b41f084ab079641ec1768299259e22b20e6cfb1058e49f4a0d409f839a027a1abc7e106d50d2e5cc83d5174d0cf60028bc484b3126c35f825882ef45147fc817721e10a8e0d482a3046a077435b804300590cc6168815129210c961929163067a45c2192c34906864572180c22f28c90a06180846b05010c6e0d4821702260d5ca3743198bca1e4c983430785a2400a090c1211b1e399c3508e8886030f8430787b285df124418342d78576401a156cfdb02ee438a13fc2a923c1052642c888110a2466c25684930a9218ba07ec5c301f9005e00b814884ef005c27f4261802e0c020f7c017069507a600b83188367005c18d40bb802e02ea010c0170041001e00b80068323005c1774189802e0ab20b8c01704fd056e00b8260829b005c0f44127802e06ca08bc0170321045600b81708227005c0ad4111802e053207cc017024d02fe00b80be80eb005c03a406d802e01b2035c01700d5016e00b805a805b005c016401fa5521d9a00bc017003e0b1c088401f803e062407c4111802e0a8400f811301f204447dd8277022e0a4c14686550a7e286200bc01f022603e40888fbb04ee1cfc0f78017003e044408a811301f23eec13b84f102de13a42ca865d03ba1c548ef879d05a6007c278811301f204447dd816f09d2165420580170e1d07be0888115003e044c07c8fbb04ee13c40b784e90b2a19740ee855312ea24ec497829303dd0b0e307843284ef03e400f856e84d712440ddc2b9200d03e600f851f01f2005c49540f993562684321826b131a0c3c07c8687125503e600f8111010a06ec20f80f9200224aa135c01f061e16d41658e8483cb19ac3309306836f0d9c43341a387be181c05b83cb0a7105ce248820682534c442c0917506923fda083c80b21d206dc86240fd89320c3a07cd3f710a2468c08184af134100960b9841d216a05ec86b401f8252009400f8985129e12dc4338859110221448cd87732346259424984c5017b0ef49a7402582520af400f874501f203f410b82190c6a078c0898107022a0b7c42891a3233614640128925133626f4a5a938725ce0b4429a8a23050e503c3728a89233e068c2e58330804b04a415e91cc803f045408980f901fa188c16a8213003e009405e412981f203f40f2821713aa4fdc42891a30a3625f207ec1e5025225f407e8b0315e6468454c40fd8252079407c80fd12fa09ac3a682d5058509ae3aa84af235202ac54c423f895e1bca094c0fd092603e40f181290e9a0b54161823f12da474c547423f847e24bc2e28276847f0fdc20f4129857a124c094898515f212bc11e4129857a0b7c42c888110a2466c249830f0cfa142408384ad200e1dcc80685a10c7214d433f896d124e21ec38688f681fb0c940f2879f12ca00145098ae3057a1e8c23d8a3105060d8455484530b3a2af207cc1e501f203f43cf8325025225f44fc8b030d2e2bca094c527057a0b7c42c88810e26261207ec26b0e9a0b0c27d84e909ee13c411f812901f2079408982d70ef618ac287896513da28c450980a90506409c07e903a8a1f179c20f86410c990b5e13580f9044204a40f2832515c20b5c04e94330a1e16d431785e7895e25f44fc8a1d0b2302a43c042d789ee13a42f7850f010a18f42c8830b083e25f431b89f8825309ac16582d701f207943cf832527ca04a44be896d1292170c13b412989ee13a42f781290a1d0b5e3a682d323bd0b0e16591de81f303e43a6826b0436)))) (q (q (ReplayFast.packedGroup 6 0x1dc48d1945f269e02843b985fb07162ef40ca80bb177217f48cc85350d9e014c0f1874712b62ccc06e8223292e2dcc11380e90dca212423081a1175602e424787d7200e4b7c3d586390c761a8c09182ff0a2503765998b5f05720b7c42c8881097621448cd8853105220ec42b881d0ee2468c9a780a10ee617ec1c58bbd032a02ec5dc91990b52050c06e8b19051a046c0c3863b098d037600582b905be21448d1919b269e12ec3b985fb28be014c0f1874712b60cc45b98283044e03a4424846103422eac05c87d720ae03743d540bb859e12943a586cf0f2e2eec14792c716e6457c8688b190286057415f8b33042e02ea15fc11b030e1c6ca1582be832b12ec5af82b905be21644408bb70572065498385e3172212441e7438b92b6078c5af8bb70293002c25d82b905be21448cd87730ee214d48d1934f0aea18bc0a4841f0d2a1a7c1c543cf8a6e2e7a1c6cbb7177e12ec1c68bbd0e960f3c5dc840f1666306ca198b7317224e7445688b927264372207cbbf071a2ef41e793f710a621644148881081e1e8491b88a91755103e25282c7205616d419d93c501f50f3e1c68bbd0e9608145dd83cf05c24fdc1448b3307c7306c5b943cf858e08145dd84bb10a221648d1919b11024d3c3b992c7246e02842fd8b731756457c11782591f610e361c68bb9077b0524433438d8016124c0f184bb12b618d420f830f0cfa219c28488512346466c9a787710ee619fc29a838b877a1e3a0cacbb923322e7a0bfc2cb025a42ac0d4847523ae095c12882a9046208cc28e867702fe06521b5c4b9173d0c163c980c885d71ad418042e9893a01b43b142e78e9615dc1b182c90d6a11e423b85dd0ba60c8c08b82a90d1a1e1c30f80be85cb1a3c92b429b846e05c2131c4152899098630d839c842317ac3b541e98e120bc204dc7a30105011e1678317008e0f3204bc097013600b20bcc77703d1042e28b85150651002e005838d0a4e0e34005874706d608440bc895f154a042c2488a6527ca270c15d82df10b2220426383f308be29220bcc51f02f201542298263095a098415c82dd284a214442c91a311024d3c26383bd12a211441f98a4282f31d1c0bc810a84c71d1c085817900aa0984147854882f3255c2a993e513820aec0bc4261927a4c645034211895a1d1c32a417985be216444084c707c229fa02ac40f093e114435f849b1f620c142174047914e0ca2005c36b0016011c02a8ae5157e2bac56e817915aa0f340428967061a2a2a0bcc2cf05ca0bac19c87930422154c985908515561a3c51984210512437444c405582f2123c02a864084231e4c983930b0ba601b40efc61f09f9015622a805482f30bac17484af0422223202ac36b0016011c5668ac9158e0b3c4af805503be0a3c0bc8a0e83bf12bc3154179859e0b941758289145608bc01d8255154a1a3c257863c80ab12442478a65154a0ce4561858b05120a3c515803b141d011e1f18add008e2a2c23382bd12ce02ac0028103142a468c14791b6808f2b7415e8967000a10dc50a400b86d6002c02381df159201540bc8af480ab12f457282e705d21e546d08055153627ec2fd84ab016e0f3c913810282f305e454d421185361b1a0bccae507be131c28788ad13f6221446885fb02f1077e0ef83e312cd077e1f18abf000a285421f8453155505e617382e909560f1a023c36b0016011c582410b85d60ba4257888c808f0f8c575400b80161e443cb8afb008e118455c404795d612bc247856f053608f44c3400b808e0b3c17282eb260e4c2c9b2868f00162bac53d8ab9091e178c2108afb10c222bc57584e7130d002e985868f059e4d9402382e505d6002c55f8aa514ca123c21093811132009c4e1400ba6164c1c16793650016115c18b404788660b3c17282e9008e1e445758afb09220fac0bc8ab920e616d4085838a82f3124417282eb05d2042c1c585b506521a3c210886b098d042e43e81de808f10cc1be82cf094a4c1c98593650b6a1a3c02385530216002c55f84af0bed042e1be855305ca0bac1748aeb15722bec21083eb0216225a005c6a70a3a1c6426e82e50016136417386f70422015416a826102ea18348ad90eb22ae1bb447e912d1036098c0bc87ca88670df417282eb05d24b0435980cf01f21e5c2da85530d1e13a4210889710fe0e2c2358abf08662baa274caa508662ae2235c3e507aa2a0c219845714ad10ce30f805487c712bc28d436b86d60e364b3838d10a200140f58a14871b11ac4b3436b87c60e341b5843309d22972219c3e114b90dae1f1838d09520dac1f6849105ca0ba4219438d89520dac17282e9129612441c684338ada0f321c6c3d512a10dae21985cb06d612a427b436b8866172c4b38a69071a001430784b5093e0daa1c6c74505ca0bac17484b5109a21fc2f7838c8c1f021404680fb0596272a2f7c3d9151510ce4bf8a7515ca124425483ed05ca0ba42f784c1115e21f41c6808d13ae0b2c07d849f08662ad22f7cae5092212a41f682e505d215b22e5c493093229a22a9c553155612545344553891e124453044f78e8a15ba1b5caab06d628521f1c3e309ee12a428d84f70a3f25fc54d83e10a3d10ce24784a90aa610cc45645538bde130228dc2e905d61d142498837115e165a27bc96727ca272c9fb885108d7468c9f98a8a887f125c28d436b8e8a) (q (ReplayFast.packedGroup 6 0x6a43b680bb07c61ecc45685fb2346466ca0b854905a24b1c26e4333895a10cc26c8539092209ac6858fa107fa0ae46b54331815a0f3c1b580bb086e0cc4199846f0866129416787931b42188c3b39307094e0e7428e827709d612447018dab01560a2424044eb898a41ec45682bb23464fcc65a433181760dac359879701f2033c358826b09d618841988577822e4452228c2bb210d10de21b83ed08a110de21b8451995218e468544378922157a1e7c36b01760c64199ce2309220cc68e98e4c84d7123c2488e0e832332a41358c7e815b02b405d80051b120ae473b81910c7906ce04c802c83230dac05680bb000a362404187911cf20a3c2ef82e0815b064405d80ad079d064605d80ad0322048c8d0830d1969048e66a82bb0bdd03de2e08123038102b6056819106d61d2c05d93e501ee3a0470e82ef115a466c9c3863b1836071c30740f786d64f940c881b30f424c1c07b848f0922383c70f88a9079a35ac0eb94f081ef02ec1b58191015a4f9419881b30f424c1c257874b098a03dc45688b91836468c3e083cd0e22040417081d72256099421b41b381760dac0e380f70922388c6b591a1057215da07bc0bb095e08f48e982b91af102b60c8836b017602b410f864107ee114419980f70f424c1c88f83a5079903de25783f7059e06cc07b8461091e0aec1fe8d24815b02ec0c8862b01760dac198819108a20ccca1980ad1a32468469b4451895e12449ce81b3116622e429c87a111d61f04054930705c234dc69a85b5204a1c7c32343339c461a5c68541b3895e08f426282b9115a22e48d187c105c20d0469b8ceb272606ac1178cf8832302ec198819080f306cc03c419186d602ec199845100f206441e7cccf1c8e0aec8e6419183220c362bf93f6832312bc66885f7196a14e4240830d091e0a3c0428cc11f6231fa03cc2d5059e1d2c07f879103224c2c98386a70d6201e40b8824524b608e47e383cc83230b3c3c8930b2956064435383ce8c8b0544568445181760ccc320845109b20aec33d4641999e34cc31cc2bb0e41157e29c920301520aec635443f99521a0c685433386d60ccc9f280bb087e391c70e849123a510fe25281b30e9610fc70185cf061910fe257849107064e748e982b9117239246bc87c118360b841448db883671e4411481b329f20f3e0b886f522290cce1b580bb066613641e78d33095e14e41fe848f0572398c1d98d8a879f02ec1b582cf079e4f9421f43cf895e12441c1939d0a720ae445c80a90f8234d467582e105120a4c67c8beb106204b40e9433386d602ec3c8938109b203042af40f799aa0f3c635848f01ee0ccc660446f99a20aec31c439187ee124404685c700564e742378391004e220a31ece7d2332391231dce1d0c8a362a31cc3831c3d18be2f585db00b518ae6998e810502391a056c0ad1c9a35e4256861b8572089a30bd39f0c460b542c6879527a21e2437881148c1f3a0473f8dcc8c0f054ca5d456f8ade33522f0c3ff0ce909d613a868928510dae2f086070176334c73d82bb095e0dac8d4460d8682468c456834e8c0f4f942f080bb1c4239ec24891d31c9517de0558cb48bdf473472645e18176172c15e82df0bbf21448d193f31c89172e15e81868b93387c2448d6a8b770454a0b86b68b1316142ef45778706380a2bac4f709f9059631182d5042e06a4a0b816482ff08540bf456f99a21b6c647456d843653ba2b3c56705221caa0c1c1831f9d154e257891f068111ae1ec80ab08d50c3e25d80fd09320af4187867d05be17242dd88512346466c09c877125ce14d433f850e8a934fcc724450f8c261fa42874527a346466c97393f31c99147e3a790128a3716d40fc451791b2143a005c00b0d85003e005800e8a2b002c3da451380161e92006c00b0019143e005887a89fb002c45044f980164b7a26fc00b09bd13de00587b089d3002c3d544dd827236e226cc0a901563462235c589269d115e10b85e087c70bb41f1445198d602b465a443f9a16380c056c607015910de6e88dcd232636e2219c3e107da380a179d40b05e50cc61f08330881f0b0482843e3898a12b472643cf99aa31ac9098cce85030f84140438d85b221421c5c2bd0e410dae0558e4a86630fdc72342a3822a0a8a17fc4b90c0e02dc841922709f1005600a8418844f465c93241a38352538430b85fb014213e20d0cf9f23f2134a074c113041d02ee5db84af034202ec074831917722edc11381a316964f945c8939d11721f04248879117761d345cf83df20f60b8415c828907c62d7a0d1c0bb01d22edc0d083191772068c5cf422781d2068498385b527022e4405d831917724e74457887d173e173c99140e986d62edc5de81a101d22ee415e905127ca2e42074c1a1044e2d2c0d480bb042e1514050942d01d1089e07491a321062e7a0d0cbb7166606845dc93f710b222045cf83df098d06860d08bbd16660aec05d87930a5e2e44248920307aa2e7a0d0cbb71666065615d818789261b1a074c8ad0b2d02ee5df80bb1696023c5cf40dd857a21bc8ca900e818706a41688c1b0cee502c061815f022902ee5db8bbf071a0e2c5de819509762d7c15c82df10a2466c3b985fb23464d3c050877110b2220442b881d10a620ec41480bb17721e849ce8b9127ca002c5af82b905be12ec428919b10a620a441d8857103a) (ReplayFast.packedGroup 6 0x31e00684bd0e9a100c22c90a520ce05a416a92f70f16111c8f380c726aa447a0b4c4031fee013406080c702d2447c8b0822103a205bc032842704861344094818f21dd11d69f284411ffa067625784c28133037c87d81ff03a22034020806480ab100c3d1913e801b015404c93e517361244006819d09b62f341f584af038e2da412fc2b920f50676006834f0d1e026402a8bd127ca2e6c248874b175212ac29b88ad116222e48d187bb0f82420ca698b5516d2306c5be82890e560674591856b08b22e2a04cc45508b601549f28815001a4e4445c87c1013211d42dd8527094e20549c888b90f8222b48cd825f16b6534c5d2447599ae4e4436d8b65057215da04cc05527ca205480f8cd7272222b400684a50b5206741e685fb0d9e0d3c9f280550596132404c822f04a209f49c181d102c64c1c23a87a0813300349f2805516de02640478b4089931b6c9468ba50992023c5a845bb96f2534c5ab4577915a216c45c400d88b600322b7cb8f07aa2e72006c45508b21e7402a93e5120610c4257930f098622b445788b92346466c8d587c10aee4e1ca2f86cf00a600342b785bb245e17e48358fff22a2035c01986a90fea498c46d87c901be0a4499945bb84f616ea006d19b25ce00345e745bb8596495c94e822f04fa079c37f92bb24ea0a048e145a9859603642a4457797a62f449c28bb48adf1b548a78b7a89bb2d9493f8bb0894f2cfca698b5088df124c2478bb28307060c0bb44178d6a414a188c3f707c20fb4703427b85960c5c18842019fea080413d915487970fcc1f08df4818f101c18580c6875b0f841f68e0c864b131c3f280d485030c941d640c79fee4114063900883930fcc1f083ed1bc9058631783288047008c20b87f680ab0724a1981610502124c248843f00aa38da140c455050205848e983ca83af0fdc31b419d83ce04b427283cd033a1e8498385db03ae4ebc03a854724c10f2e8268d2285030724a19816123a60a040e38e0d1cbe0bb61f6841e8503072406c8453286605848e98e5d18860bb41498ffc82c311540e4943302c212442478281039250cc0b08441038e1d2c248848f01b2114c04c8c1b208e21449c68da882c30724a19843102c2071c1e584a705de0d6c23782bd1c15129e38c835b086222b445788b92346466c8d587c106824d3c97380a5001a34821e5c1c72722078c1ad8431115a22bc45c91a3233646ac3e0934f270e4b9c05283cb05c24e4c253416182c20d6c25681c9098622b445c91a323361f041a08d1f258e33d411781e705c62fa20b0c4ad03920584261835b086222b445788b92346466c8d587c1269e4e1c97380a50d9e0f2c94e8e5b258e37020b0c4ad039250cc8668099879a025406c8099005a0d3c2298161260e13243d04161a336468c2ed81d700ea05842d444c9a3364b9c2fd91a3042e17942d4816108eb116493a85e088a706a410a91d708a611d42644453842a04b498041c98ade1374248857727ca35d42298e3529a621440e48e0c8aef4f9421f44dd8ade116c25791d309b915be22a856f08b64f94248848f095a38546b484410572534c1fe88511a12466c2938fd48adf115422d8431095a0d6c26188ad115e22e48d1919b23561f041a0934f270e4b9c05283cb0ade15dc2938ce929a6347a2bbce5b29a636022b7c56f1afe14846df456fa9a64b1c6a7455f87ee35ba237c35b0e3212b41fe823d1a0e34741f684db08de34822aec2bd0479152607d81b3812a06ca293c2cb03520b4428f85270f424c2c98385eb0d91149e2f283a10652149436444eb8bca1ada21fc48f087d137672e8d830572198a26cc2350c510f2e1e5800c8993025401644a79a4205346e0446f895e1ecc2628539115a22bc45c80a523561f04006d19b270e468c26485b328e6107433f8509272600321a7d30b065217943d042819a120a0470041db8352085c0ed42ed869e12ac17684d3087f124470c434f869e383221bc3e107da3822219c217035212f416a862305e21c0438285ba87c7116418543d9972e0fac5e443cf8d1e4fb20e9c1d324310cce093937e80f3129403c412381561202056c123015a0dac05d80051b120ccc72293f323462144a6983f51cf10e7614793948667048c056836b0176386c72283d9066612e40558ccd011a15ea18dc797059a17941c282290d4e0c6a15fc143057d0cce25282cf000a362415c85e50632136c3b58e7d1cf212eca6983fd10a234c48cd83a10d6e4e1c021929f0db653946e543318c460e746d0847726fe1bd43788577017e52a20c8c229022d04e62ae838e8247064409c80ad06d602ec1988123059e0ce42f1832907ea0ccc1e793f710a221648d1919b0a4e220480692c70bf648dc367837527e64d3c6dc8e39014252b403643cfa63232d2199ccd11b8a1522091c2cf0672048a198c36b027202b41fa81910bc602ec19884ad079e0ccc26c849b09020a3c98c8d78879f33443418d3486670ccc2478e3905023492199c4ad06660f8414082d718d50cce2288cb486630b3c19c8d370c7233520c8d3e5027302b4198833306d602ec1e78191092232a470193f7234a04e20c8c433095a1db426282d7115a06448cd8205201a1b3c94e856e879f12b421f849107da157a199c331015a0dac2f282cd0176136c19982170d6e02ec2198085079e12441dc8e02879f))) (q (ReplayFast.packedGroup 6 0xc7614982da81130db41e9831d0a7a0f242fd808889e30db430184f08c5f12c497e44338a8e10ca29ec4b106da0f4c29e40c3858a030a2a5c54b24cd18ae149855a82131bac08446178f7a534a26fc5b909bd183e168851e8c0f36b4a374559859a17ac373454b8606152a26cc1a905a213622a5c54b20460832193c5590aca0c9a2edc2cb06b9129e5b683f71b5d110e1108b4487ab1e4c13084dd04ef138413b43858e06049c05f84a684ef187c13b422987c238020c8c26101920e14114819108ee0f52199c2610f260ccc2ee920687ab1a9c3c3861f00b50a7e3ca86230c2e110c14f436388ee0bc2191c2c50e9a1e4435a83630452176c19141f187aa07c20d6c1ad0b5108565a98b51040a2d3a0d1c215034518160a886ca8133421404c87a288f311e480745f7814212022f7c3e11c15178615d82b9164d177e32580068b830af482845bb8512162a0aac2190c4205522d4c2d124690ad600082b48b270aec67341d18f2607422c6cc992326322a2bad123109e4c8a2b6c8c1258d15361f583ed169d0f961f283d507da2e0229bc3e507da2caa243c3ed06950c46255831087b30aec15e8cae8663000c1ec425985920962188c4910a6d01c6038848680470c4401141918f22064203cc33100f1152610c8606839b0abc0e644eb859a13aa18dc47106350cc63c883308a1b003405642e78f220b9a03ec50d00f90c8e3c883228a4f0aec35244f785761f8a02cc03f00b1138e16685e50ed511e68ca92c6875b1e4c13082c909ba01d423c87650bba02fc0f7944c82fb0eb40be44dd859201d43b344d18922123c70944cb85f60be42ba44c99a020514677408d811a4ea2253c2c90d7a1d921bcc56505ee0d4a0d8c379036105060a0849d80860f32241d03308650ad60d482b488eb2d4405b8ba4855b0ab48834181830242fa0f4c49103d1111e5e592e917a510ce0858592884f2f341f58b9a803f1d2c98384a5003e18ba1f1c0a5014613da1bfd2070eca127498e42b582ba0a8c15a43678ec2176c3fb42a3846e057c15143658922123c70a432588ee4a8a13dc4bd06fd08e61f083f3182d074e6108c25258e300a0c1c12d03a505ee35c81b282ef05dc0c18fe502f643a2110c3f707da343a108c5850ad907fe2c6856c83e302dc29c41e987d6484a0e8c4bd1b4105f65cd83d5175105a67218e3f258e36da09bc4a1000d049634c867c813b0f7c5b1401782e2005a04cc4bd03d101c61f0848307ee37ba031d11f206e032c7ed405587da38d2022c3ed0aa501061f983f71b3d00d616686b10421003622a800c8047008c1ef83d51729008e5d183eb17190036006803508b6008c6b084af00820c642378168808300340118d6105a6421438484bd06fe116c16587a3031e006431681a90a3e016c31786e706525214a3740198a9a0062011c45b001a00d41658023286620540208319086612bc0388099098622b445c91a30f820a2420e8ba721062d4a020c459001a008ca1980410b020f8c2018035102a116c02286cf0e021c14225862f06521a3c9988201170e2dac144822a808b0034a1984a50b520f341f18035097a015402281d100cd011626388b10f7622b4417943308060b2c06080710132018c04e816d0552079c12a859b008a1a3c100828b170902760a185fb2302153427293310402470c0f88b4280ab02542d484bd0e9a111426a90230656479c1bd806702da138c154859303ce08843db80448083116422d87a3001a008ca198403006a12f40da8487008209ec02a92f704a6458409b943d214a3fdc0328129009a05f4916402388b6003401a8023063207fa011c45908b600d400681ff031e12f4252874d080a011c04e8023102a121c16583250916135420a823906ba03040b18063024a08048e1930e86bb1d340d48604864b0bfc1bd409d813a17b41d842ff812a0f320ffc46f095e05a6261846f115e22e48d587c102d22f3ca698b6682d31374917838682c70b2c2a44041801a50cc185840708b61e8c020913e818f0a241b2407196de01c45a04099974a2d44038c0b7261d011658e8b1516160bfc589403588b611540b4800d063200d40c783cd013a1294165804508060c4425e874d004606cc04a837b0916105422c8447088a01c40318125040202641bf83a702c618b204cc2391a96031c04c41258216151c91e40c785aa40e42c58366813305b4314854d035218b2038d375018206a41d382390c5100d6006943302d20c64201858107c60f340428d61098e22b48d181ff0132031c0928071094a16a41e68459006901c616a93f30c6e33d41448d1e806b0214024823b063212f43a681b502da479c20a844500c6153431788410652093c1ae806504020c9401a817d101201c2092c3cd010a12942d4804904760c6416581b50e021c143bd862f0652001c35e93a3049e0194192803502fa116422581250b262034100927681330f3411d81b520b644bc84780d7007e02620ffc0850529074631282530c4e17ac003418f8bb60244194416988aa05a2001c3f7000505a600682cb02d210cc9f28441033a22b445791a323560d048e98d211a3e4e1468b416988ea1e8c9f280c78622031a020c23b210a12f40da843108b2101c13d90a51fee419c8b080d7009a00cc06f87e711b607fc03b87c7101a03d42658041282245d4032818d0d99) (q (ReplayFast.packedGroup 6 0x32ca06cc2c906710126056845b009101f61fb855280ef124c2478e4080930854056800d043e012403b85f50f46449421280a9206e10ac9238fb1088207b42a9407788aa0f340428023095e003431b8815098a22e43e0825127ee358459b92131679012616380ad01b2128c07d8097028e11543d1908b20b20124056800d00ee07b4237856080ef035c042837d0c6e447c23783a30a724444057803f01be1f9c90080770a26219407a897b12e601f40634147801a11540a381ed04ce2cc45d791e51739099e247930f016e12bc006908705762cba0f6c4af28260fdc8d18851115a4fdc2698cc4828f115416384a301f60214257800d0c6e051c6b0825108da123c5d88b3116e2067c9fb82bb03f20a244288855109216d4138882f0f76099c134832903da1a3c3928bae84a3131483d88b905761f0459c853b1651051e3d0814709bd0856030867d167d00ce17d8033084507662a6844283831a3c265842080c3172c030412d85ca16ca030c12d08c20182096c12d0a1a12a41628061038e4f944fb8b531a5a1934689840907da130410388ad115e03cc07580f12346466c4308d010992040c92b8d4901461a3c3a39387203e108442585350dc6168c265412d80c211840308719025a18d410282150c9a474c690412d843e0b1c0968d2d04a22d2469486910d6a0f3407f82eb10a20fdc36883a51a5e33dc0d8d39321f504b60968c7301fe0bac63a8c630b3e055e22d80ac825b123c257812d0d6a0cec1e68329023202142da81c109de20b2096c4af16a6350c15d823c80c3172c030409fa3a6347a045cb4923a6345a030c06102ae027c0968d350116124424781b11a22187c695408b93e612bc31a84c3261e0714457805301d603cc43e886119fe0e1401d8d471a561d1c66b901f08121ba4371888d00f6168c1e0861311ba23941b984e909f21f6c26580b908420fb40458509071d04b609681b1091e124423480ad0816076494089230f820c2c735943304a10c2e30f803b19e509469fb8c6883b3340c01d8d2e83630b2431e83391cd504b60d884af098622e43e081c5059202b42ff80f31a0600ec171924303b204b45f841b1838a18f41c28319015a03cc18541598c7a187a0abc061013e12bc22a81571a56123c26188b90f820034344415783be115416480d9094a0f3400681d904a20c2c117925728da012c3568159091e39ac634809727ee055c1c64159895e130c80f88ad0bf60b640ab8159005a02fc0d880068617318c3238cf684a31b542b683cf1cd5076663a86471a5d01861858061013f19545a94061895e02b40308d41013e130c0e288b901e61f041e282e327ee08bc5f781e718dd027e234848f081634a401d83c480c302b4030809f16a234442488391038a31c407981d919fd027e056809f03b20ecc735825083b30f3425282c9248601fc0ec84de84a302b40e280f316824c64343409f813e00ec1288b45168212441f5866084a3162c273828911721f04320409f9cd61a4436385ff0b560aec631807f18e90186a198061007619fa030d43300c2123c5a4830d18d1018698786c70576018203fc22f05920f34418825128da01fc04f430b8616350c0068b530afe19ea185c68d0f420cac006821f08b2101c185911e86571a343d084550592036425086390ed21d9c2ec80750a561e8425087670ed210c410f8459079a0c5c82c8fdb2116025c1d29111009a0cac88f88f1068e44642b187e68d232d24684839118d11a3622a8d610d1a12bc73584c311721f04006864111721f0434488b90f8214ea346cd6108aa12bc3468d411a5233f4247828907260aeca198c6e8d1b3584006867f8cfe1a1a344d3f718e11a1e68f8cf50b762d1a33fc3df098e22b445c91a30f824fcc9fb8b248cfb4c64674467ba7ee31ca330c0f3040d195698c8d208c9b124c2478d2c8c8f0aec24786c68c834fdc631463f859218422afc3ed0abd0f861fb83e08c77422c88c843b2255060e45482c50c76060a31ec793115104ce0998a2e8c771afc961849a8c3f0b2430f456d851215b231cc4a10bda137a30fc6bf11524fb43d043e187c235f2301cb9d16620b0c5da45ff8db2335a2f4c071098d16e644088208b4f124c410859388aa02b2294c2bd0b25021e34d872711fe240444d91ab010d0ba616986f929990a862f586bb065109de15c86db29c620e43b8420d875a154410642618bc61e4c130833905d20a8430f87890a8619c2036c79304c209dc0364505857217ca208cd5d082205c226fc2c9205614120b6c22f28ca0b240b642638d9e4a720b6d29d0d7a049e250817906ea049a087c34d021e363a00bc2d5097a137c0b686270c4a04dc03a85e904c6005a26fc2cf094a1c043828179002e0dd42f48136852f067c9fb882b28d509be14b826e82830b3c25292cb02810f5686a903f0a510f268da9386875b09849bf8da108ee01aa19fc33f05b901b6130879305d201b42ee83c9017d077e3c981df07590e16130879307aa49743838384878f048497c434d851a0a3c62a4051869a0144274933e86df08941374323859a0c8c35a926a864f221425e843107ae0db403385fb078e0c9c394863f0d221b7c2df84de834b0dbc2ff85b9034a169a29ec26f052e09c21e9d49927ed0f26093923a821f0a4c5fe410d821a043c4244135826a00b20a5c2930295) (ReplayFast.packedGroup 6 0x1e8c1799106809f1e8c163815b098e22b48d1804f27860dac25e84590f16166c26780ef080a0e42027c3c518222f5c11f8b0e809708bc02782c900960f32027c22f058e4a740258fb1087900469dc86ff002205aa00ac2c701b2031c02783cd28c215c415482af046608c400a850b0d1e07940498459008e020431f9307080204a409e80e301c904f62038473208e0b5c6124081809e0f34a3080c7058e03642b882a9055e08cc11880150126116402381e50a161af4089824f094a1d2c33786650102037412093bf020e039422180e2820f31b419281d481cb131c23681c91029038e45c87c1271a4fdc64340dd8472131c10088ad2336074a040c7d909aa084c0409350812707941e684650832142c35e811301ba18fc98385810cce024a06ec74b0cde12fc049839b0b01024e1b4946701c5005602783cd0ae208c411982af0552518425282c701b2031c00a8459008e037431f93070bba02fc9ad81130126082c2a381810502411c6018c210daa309206ed4170c4218742ef4015894a106400a863f00364d0a00ac4bf282e00542d7838d01c9013e16380d9018e1e74159804f1f62506c0e6845508be096c04282a9095e0dac38880dd287a507c2cc8547020e190c26188ad234652d49e18c1281bb0aa43ce80dd02ee1f64140820906561734127835481bb1e7432180dd09860a0409488ad0fb20f4432d919b04260a54185404f858e0364027943d027a4fec22081f7095e0f94261404f818e0b1c06c82b303ee1e741cc8459009e03bc0bb87d9062607f40f98281065617349398fc907fe128c07d8085095507de2578643098622e43e081f705bd0e6615980c70f3a0b1c06c846504da32440bb81f30fb207f4119823108321e741368c91097e10b41b4867124e20e646f38256885b0f4426383e591721f0417982e085670b1c06c80c70566506c0e6845508be096c154823306be50f42cc81130fa10d7e388879d062e03740c0824f07610c5e2a5828085670b1c06c80c7056650f418b84590b3213b437f86210a8e0c8446282a904150c5e3ce836b0e2211941af863a827b4ee409e86d685670b1c06380d904ea1164077879d056603743db818106260c5c310816b00224bbc1d8c5cd0657172c6ff43178cf219cc1ff93fb25c10c4e21e8233277d03762578c031846308406e8c2481df0c5c07742b3809e0a040948449088a0ffc25193fb0a6603ea13ac79d06d61c4413687b70fb218ea136c36b095e190c26188b90f824fdc5ee8be10b562f5a06cc2d1045e4a74928815f24ae490c9f8868100020912063c0d9018d096e21680ee81b30b5416481df070a1e4c31e80d908ca36849bf83ad08ee50342a785510a86481c2c083cd06d215c4333832a818f188c16a874d05660b1c12d868f04da0ec4a0d81cd08aa10b422f86af0d82093c1f280c726ba19ac88a40c78c4610bc06382750482199418943e58fb20c0c10942758e9a031c120827505e20c94179842905c2214c42c91ab110216cc26383e51bd5031e11c86430402031a217c6230cde36849bf8313020e11343218281018d0ec612d82d505660b1c31186ff085e0abc93984a1287a148c28e866f08fe119425e82f1099e0ec223fc3690916038a217c2c70ae210f41b1c36301f509b6117826d2539096e16a82b3058e188c3a6925704ae23143e792712816096c10983130fb219ac337866506d20ec422a849f085e09d423f43b187220ec404282f3085212ae8ea86c700ef11bc1dc807685e70a4c14382f2876303ec1d8848d08da22e43e082e108da22e43e0839105264e34179c5cb1bc1096e12b9271118a0b5415982c7076e04f494784e1094219bc12d8455093e10bc179847f88fe0bc2250c62305aa04ec179937e84b70284245825b072212849878467090112869878493091e0a4c739448b88b242341b442b38c460b54163848b056615c49f8941b01f648241b142b3855e0acca0b8fb10dfd122e31182d524ae095c462854528320edc949447584321512063cc031846031c61044438402110c0e48ad888db130c26384ab03920f945c64443852610a21c8c239098e080445791ab072101660388405227e4584852906722fa035c02c435586aa454c849843b227503a610c80e8885721c42888b78884b123c1ac84091125101e5f28bd70ada2f8200ac2c90e9623e4245801527710f660af8c9a879f2ca41ad8c8a8783338464986d519bd0e960fe831283134b340c44209a30a45c421d90a6830344840c08fda82b747f43498b1c80e7055416381330412083c30e80730d82056a099c2af026607ea1d1c2c90bc64fb425086bd0d5a044c1ba86750afa001a1c8cc2318424e1460c438d8c46188432581370f390dce0bb928f020d0cee5d783df17390cae157823302e2082a185cb0f10e22c8a024c049174d08e611c90d316210b9673a859f1b9109466ee83f716f5051e67186d5192d01261ed8b88808b02b422d8215009209442868147092201142b0414783be11540a34251842a0944024850d08aa12bc17283d907fa2e645cb81a1171d0b960ef814684a3094405642679c82023c73a425188b60854024825108aa1434133826980ee4c642374267895e41349878273016e11d45ce81a1174d09460ef861f028f00342578147209a4c3c05b8b2f03db0aec3634147891e180c1fe93190576))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec003804500c21ad41e6820506520bac04284610b6a036424781f91662075c66240719c26499470c4041808208ec0388007008a12a4030807509260b1c7d8808501da02040729242810312a404082bb009e0ff45bd40ed96760ff431b83f308be475203ac0410476001c03080450952413426181c5115e22e407991ab0f820b1c9fb8b29025a2cea020c071093616d411d803b000e01140308fb1010a010424880d8808301c47d88085093616d411d800700c207e40388fb1010a08ec003804500c201040278b39195a18dc0ac8074808300ec5948c890c6e117c0ac804081b312a482684c3038a22bc0798829260a2ca2038c0d90476001c02284a900c201c4074c15b0d0611ba038c23b000e01840228071045e036425484c3209a22e43e087cf27ee1a3c2e88b3a81b30b2411d8007008a018403880d9079a490c04280e5823206f2071c0a92455036607780c78476001c030804509524c3c261904d016e22e43e093f7165d01c62548071091e05b41e9868316e101c625484c3005601c2039d30f038a02dc0798b6e80e341340e280f3165100467fe8820800f001c230801080bf4f0c025401180be001c00893c101c602b4038819d0926036404084c7009e2dec22f83f31b4501c607180ad000e00449e082c7018e086402f84af115a22bc45c91a323561f049e181030142055403884750e22245c03982a90f9e1a3c2d993f7192d038e22a8006818f004402f80072782031c0718455015a07b424983d304a2131a071c00700be00449e080c708aa02b4410849301b3338c0278c96818f22b445c87c127ee468c00380112782017c2578455015a4f0c1e28c971652124c2ae40778002490a03accdf07ee2ce2038c1330d5e231202fc00708c2001c7d886bf002203b49cc88c5055208cc02f81591cca03a202fc00700224e6435f88c501da04c47d882570552021424d88a90f424ff420894170316472c13f80a1248e490422f83ab00be01c410084c7262e22e40138b2a80b3117c038401d8a92086400e400780ea031c02c80ad000e08140ba817701c50076163879501b222ec6d0400780b202b403a82c70022038c24680fb010a039403b8219058e0ce42f1861127da0e8c3568657072e12fc1ba8bed000e106400e815481cb12442478365009e4f046d440dd879a037400d924080b3116c06380750022038c247826927820aec0e8805917622dc423c8bb480b34fdc98c805881c707b4063c0e302b6045c05680c702ea05aa063c117015a038c0ad8075095e004410c84c3115a22bc8d191ab278603940638180822f116c071815b00ea0b1c00880e5097a0bc4987843d01420abc23a40e582b612bc08b84c3278222bc0a391ab057a15dc0c040e380ea0b1c102801101c602b40778219261e071405080f301ba523c07240e381c603be2478b31263232ca071c07503a20814071801104324c3c0508155027604f407785e3074604dc32b8374827b0f3c64c40ef895e01d410281d1098622b48cd80ef19624b1c65640ef80ea081400881d1095e130c456821901dd04ee25293070ba61372077c4590a6e0ffc0d88b3d23a632fa03ac0ef02ea04f409d80ad00ea07b40bbc493091e0f4c6e4407581de04ec0ba813d015a056c0e280f300e905d6163822f05a2062492b413d88b603ba09dc4a501fe0f340d5902b054e116c25f88f881df03bc0ba817681df05dc09d80ef027a02b40f6848f07a62dc418683c482ef04ec07784af02ee056c26181c5115e46ac00880ad01e619140c0cc97191a4e1464a4177827603bc09e80ad02d6123c0b6ccc7009e32320b5c4af0986071445680f3234605aa09ec16d00fd04ee077813b027a05d613481ec827b358400b81ed091e12442688365102a16ec6d4413b81de12f46b082d5095e04f40ad87a3098604ec3c588af1162189436791ab0f7607bc0ba868f01da00420bac38719c6325c1448726827b03bc00b813d091e1244653413d9ac212bc26188ad234604f40b5cb2927e6322a09ec4af098622b48d1813d166e4fcc65c413d895e130c45c87c1027a14ec59c413d895e130c45691a327e6162c1448cba81df03bc00882bb027a4f040f6848f02d60f1423c8e6c82d7123c9fb837700b104f60f6848f176a0c3473840ef895e03bc08b815b19ae098c09e415b8926123c664413d895e045c2e58146822f332c6738ce50a520682077c0110f424c2c34780ef2782045c2478cc70ada323208bc1c50782163466b86d504ca162c59c40ef99c2339459e858b05124f0464c40e5993217fc64a40e385a21fbc00840dd8c461e4c106911481b31e542a2937f055e0a940d793f1022d031e117930f01424a742a282a50879024e1f181a681030f4c6f040758b96325a02cc851233605a2027c0f3081611a40e2404b9b824fcc5bd401581e609c2008c011009600541e684a5044651842b882a9055e08cc02787a109be4c2c45386bd081a505c1db805902ea0dca02cd41727fa243c9b8836901b9013ea0b86270c4a05c403a8775000d004602580150446013c008941b08aa117c12d859b06bd004611187a3058e016422c859b01de07dc15681810fb20c4c14083b1049e004202cc2230f4609b413a82ad287a4b4a027c01504461e8c02582d528ae013c7d8941b039a115422f825b04660c5ca0b80590d8205c2027c04f0446) (ReplayFast.packedGroup 6 0xb6975802c83430fac83d4191859a17943c9837f032105de249812a80a30a3419f40338aca0bdc0bb8051092a00ca0cec2af0c0d06561be8486813b02742b7401f8596007a0b5c15d02d506463c983ac83131e5c0c84187842a33b20c2c1b50055011611d804480c308ec03041818e960d9a0bbc3e706f105ae10b82a2824b125c0924169809e2dea028c05106a5024e8d1934f012621220adc2910ba90566367930c82af2d949408b6880d301a42b4835082731c8c810824c8267459c86090da80830fac09c939c80570104257802b0922055c099816a82af1244015815a8083055c0158041000e2cb463c8cad29a621448d193f31949055e257802b0082055c0ac849102d205ae18884c507da2cba0b4c00702ae497c83c415b800e056c5934159965a32bc24991d31949055e0b482b902ae1244363415782ae00ac02084af02d20ae459683fd18ca01e4658813119120efc0dc815905b105a60158041000e31e4593849102b7474c63d415982be03e2015c15b00550556256839281bb12bc331402b8056115406e411b8772382206ec4af057601040f6848f102a46a40558e0080db12a4331402b82b6056402080070056046c01581590082001c03680cb09122e5c21b907c81972e6498c8e0a80db0aec0c38d7280570564065802b0576010400380ad0952037416f885110b2468c44093c302aa01b40b4415589520aec0b5817707fa088426340dd819601041e6801b015a0b3c003814102b2127c01582bb03021e4c19983ad01ba4dfc92084ed0a8605541d282df004a21641f885b88303001c0208159079a02140b5817727ee0ee442c888109ce381a0bbcb9702db008c886416b9ade0c345ac416999e60ff45b6415988c2032a08dc5c91c41032e020815902b6046c257802b0576010400380cb04d6387c3318d6a8197010425782bb000e032c16784a503da123c1b28d69009e0a3c6d483331c26162c40a415b892207b208dc02b0082046c0acc44103d9046e25782bb008201e4065c2df10a2468c8438103102a02a4735402b8576010400384af005602b49fb83fd0706214442b88592346466c40e888102064f0c050815902b64b9c8069281098e17ec3678d711a2236c406592fb21a2046c618415b80824fdc42891a327e60aec1c18e0c82b3118401580ad057601049fb838310a221648d1888127e602f61ac8e00805712bc0208007015a02f4230802b02b203a424884c281d303a45ac4159973604f62488820817b12bc05e41378b962e6205ec041102a114202cc5a30c26209447140498aae5122020c049027a01040ad8177017a016422f816d02b204da02cc049008205dc257800700b2497c0b4885123464fcc0b5800724be320c642849304790166024813d0082056c0bb80bd000e1d4c0c082b905be21448d180588303139c64140bd800e22b445c91a30f8202f209bc3af026d05ae65e8493091208f466f415b809204f4020816b02ee117c0b682b905be21448d193f30302056c65d4181875e328a0b6c007075e31da0b5c0410092001c45688b923461f040bb80bda7e605aa020c049000e2c9c0b68b3d017a05dc59c848916760b3c19c8b370082131a0bbc461027905b60248007164e04f42308b3902b743d42c9413d809204f40ad84af02da0ae40bb415b800e22b445c91a30f824fcc0ad417785be21448d193f309a632ca0b6c00709a631f20b5cc7b29a632ea0b4c00724be0b7a0adc1eb18f504f60248b31095e134c05ec0070bc241e2024c0bd00924fdc42888592346220409e85a700b34fcc26383f300b2117c6f9405987a2016209ec04927ee21448d193f310b2220442991ab027a001c0ad84af02d212242698d7682d335fc93f8e3e82b712bc05e804927ee2164440885123464fcc27384d31c7a0564720404982b602f4257802b0b2e131c1e8804900b3098402c404988be01220adc0bd005612bc26184d3098e11bc1678339067505661678338817b065409e8007017a056422a80bd27ee21448d18007027a466c25782bb07fa216444093f3020602840ad8853105220ec42b881d0b0e17ec0ad900d0d9e128c27384d31c8238f46bb8d1702d238fc167915f051e434415f8c3682b7134c7214159a7ee21448d193f310b222048cd80ad02b2056c94084c707e6117c6f8415b898e117c1e54159a7ee2164440835910a2468c9e184af020602849f98857103a466c15d83fd02b24a04806858709ce131c6c38d2b1cda371c36785fb0196457c8688c490237050c08d828d030905661ac8e42817b056c22a8007027a02b40ad8159057641e40b583bf017a131a0b5c4c707b6117c5c5415b827a0aec003815b02d616c45ce416b91721f048de82dc82b700ac9fb8851000e16c45d88bb516ba02f48864159974a2ea487a8b5a827b055c230815927ee2164440835910a2468c9f9813d0b9639020acc13d08c20aec23786c6828f0c241ac413d87ea4fdc42c888108c617a205ed1a3233602f209dc49103e104de64f8489194104ce15c907880230a3c00841318506005208bc2d500ce084c36781430b6d03be15c86c681db042487a8db081d343d45cb40e5a1ea2de206cc10916f5031e2ff8ba481030f84040409d87da08a2040c09d16b501d615d831c80830fdc1ef8b2e800f010411d8007008a12a40308075018e118407440758082)) (q (ReplayFast.packedGroup 6 0x22b4054860d095e000c03986972032387436c83591c5a118403840738682200c3f080a90c1a000c71b8e3100fa0fdc015843f01a20b3404e4039895e00e40398215169e103c5a240418926000c2de85ff16d100e600680bb095e000c0398b55126a2d4c5a78b4503b21d1c01582cd273a124429c90250f6622b445791930dc61ba42fe91a310c2517c07880eb086a22341b880b90fae13a427c85bf05fa010404280390846486c5a44073895e000c0398b9b16b2186c5ca4073895e124403981e901de2d8a039c00316d2109c12f405f80062f445e481e9172d00ce0748b9a8007017c00382c500661d3400182d50c4605942d681a9042e069c2eb9417049215441b1400380be001ca198003042a02041c5811b0102124c001821500be001c039850c8237046c02f8003042a05140f88b968103046c00182150102017c003850d006618341a091a3115a0d64095847102ed04ae719863d1c29020608d8003042a017c003850d006602040958471120620fc5bd412b979e017c003850d00660b9c095883f16f1046e02f80070a1a12a426b805f000e14340018215023604d4306804f2632369a09ac05f000e000c10a811b00660e1411780a9032a40140f382930c864c3a08dc05f000e14340018215010205a402f80330632001a040c05f00660e145cc813b174d017e040802b0066085c31192170142017c22b82cb03ae486c220930e813f0b2c0d991dc810300ac02f8003042a027c0018080813f000c10a805f16ce06dc5ad4081871604da02fc3190067027c3a680330102001c16a829d02361434a198023098e22b48d1841f00bd027e040800706461d3401982d5053a046c003943308a6008c26380070a1a22b48d193c311721f0445691a3000e143404f849102564fcc6d3409f826a0b8c04f8b78826b2c3c8e98c0482370b140d6822f24864abc09a40818236000c040841f026f2d9c98c8d808237032c001811b1ade2d8c24891d31af9046e01582cf026e486c04282a1006601e400680ad004605ac1dc800d015a12a40018b590922046c9ce416b80062d6c6bf804f02d6353a09bc03300f2003405680030362208408dc8ad1172468c44287c1001a02b42548003261e4f0c050811b23a62d645b28b5705c6068c586411b9afe353c17183a917f100ce0198003042a00ac286811b02da04dc1c583410c1a468c4568359286605de2308e16826f00ac0b6943302da046c2868033026e172c5e54137920605dc1f5813682ef12bc20f84c5115a468c9e1814516f505b608d800302da085208dc033000608543c8825d0182008c201904506460742019c003042a00ac019811b286605b60e985cb16cd046e015850d0236208424884931206139c717411b842a00ac286811b115a22e48d187c1235a4f0c43382e1179e2dec149822f03ce2c8208dc11b0922124c6b9411b9042046c457807d23562d642a08b66806700ac9f28032823741345b14033800600ac28680330922046c6b784d11c5a00ec02783c48237085401582cd0a1a046c095813986820fdc3e1412b892220545cb803b009e2db208dc491095e2d640d880a907ee15ec04ec085243500ce00182150056143441088ad234646b48418ba30006085445691a30056143484191ad013a22e43e084af115a468c08180af0a1a040407593c3235a22cc43b88af10c201fc1d98b7916da2dc44a082e307d610240198b0f02721a3c272409d80062d6a025c35908120cd2001c00308c20034015804b015a4f94254811b028e02740bb411b8006062422082b9032a41ea025c02b015a4f9401584a9004605b422084c5115a468c0258147025638f49f98bae8097110401182b90236012c5e591d31cad012e2548441098a22e43e08521115a468c15c8539009608f419b80a107522c820b6c4030046000c3c8831f223d04ae15c823d081e2e3a08dc4410952046c5e583fd1a85046e11e81a11731000e065816d000607dc015831906620b3c0fc812b0922486c042811a825705b4198812a83f3003405684a9057205b45cb849120f507de065816d05720d943634127824e0574868829b04f105b6065802b00061294182816c83db12a414782b9102a0e4a0d2c68f08f60e3a0b5d21b010a0d740d482d50826147c0d9817102ba0a5413f40218ab2008209cc42505f61024248882111621eec456889b23460fac09d81a527ba081c02980af0a2a21d409c86d30dba132a065d3e5005501b6248806c801b0034015409fa3a636fa001c02b001a02b406582c10b7a051c9f2816b00060e0c70a400382d600ac06582c1001a02b42de809f27ca0b2c249921b03ae1e8c4108003115e22e420191ab0f82419c3ab824705c1075e0d482d503ed05ae01580cb0582003405685bd028e027c9f282cb0bb60b542548b971762103c90d813103da02540eb862302d507de3118217282d027e065802b001a02b42de849327ca07dc1c5809e83ef16f45cb8b5103e304ec5d240cb8056032c5e781f109224f9471941f1a3a6396a0b5c16b034d032e0f8849127ca032a0f8c00d002202b2010d4e102a200820f6cbcb0b7a2f220ebcb790b7a2dea0eac50d0055074e1a0904d2346124c45684e71b29074605b80a916b507262da82bb0c3106c6248848f1ad106be1dc8e0c822304449db41ab87da369a0d3c21723d906561a581950bdd) (q (ReplayFast.packedGroup 6 0xc0ea84a9057200a41c18e308067474c0ea84a90056000c019804500a6071c72e804f1b85014e001855f0cc2356a022c4a900060ae401481311bbd00ce00180811b0600a472c401f842e06a4168851f034e057c15a811503b90026004846103aa01142cf80070056007c019846f00a6053423e8b7a80a711bc23e8b66808b00cc003802b003e07540018b6917a650cc0a6849316fa03cc0be82068067001c015801f00060c6c0e393e516c62da45ac849123262d6a00fc01f0066118423782b90e8e001c0f1800d039e05240ea802b000e0364a72846f05722c8414681548067007c0ea800317a6051c2308bb4803f001c015831b08c200ac9f28815003e0ae40119006803f000c21383b51735002600f803303aa12a4003802b0012032c48185ff172e2d945e7859f057a41445bc8bc90077085c0614009800e00ac0d482cb03aa000c5b48bd3007600242e84033803e001c0ea81e30066032c48185ff12e605245e7401f803e0b3c3a58007000600ac0ea81a927ca00ec02288ad00a613d409e8b5880a720549c84045800e000c8cd842b1836055a01dc00700062da45e885a9009e2df200fc1d5003e00cc11d82cf094a001c001802b0196486c150834f010a1aac01d81130096167c072403b80061e8487a9307174a2f245cb85b50ae900ce11d800317a200cc0ea401f83aa011400f823b000600ec1ac88ad23360b3c252800700561794271818f0352085c1d0946f263a10ac097860f00b5007e00187a100a6007c0ea405380061e849838bd1005607542f681ec8067032c15c806d0065012e2f284e30352085ca70946e808b000c5e88bb5091e0ae406e401fa61608ec98e800300760d64456919b0056001c0d4801f05a210aa020c4ad0051004617780bc801b12bc8574007801a001c230801080730b043a384af115a22bc8cd810d23561dcc3b8805d0eae1ba437185a10d3e143a003c1d50056003400393e508c200e41a0860d100a24840209281278e38ca020c60d00060e2c71b40398596240c01c85ff08fa2f3a01cc00317a62f4402085d1009e1a3c92b8b7c800f003400386b30072004610a80030056032c286804500220ae487a83831a21004610a80031a2a00446a3404596aa43d45a84039801a001c01c804506822014490860d0d6612bc01580cb0a1a3e8494085911ae1011601c834123462144306800d000e1acc001802b01963e8471a94d31ae900e6006800700721acc001802b019614347d08045092200ca022c02b0a1a023c0634039801a001c359800317a200ac065850d1f422e6c5b4801189220042006c039000e003402580530c9a18d4015850d008a022a025c03900960032029c003009608546a48d2f028e0752025c341234622b44288003005614341ac886704cd011610a809d00e500360158039001a011428694330096023c5d38b5b028e2e72022c003176a2f4c01580030a1a50cc0a38b68801b0034022404b842a2d240a38b52801b11bc006847d1765003601582cb001a0dac2cf874708de12bc1ac8409115e223498781c519ae407c430807b0b46014c07586e90dc6012c2e58b9912f62dec0e09256809711bc2e586c705722d9a022c00d06d611bc0018bb517a600ac0a3835905962da445781c5235603cc0968b7c8073032c01c403b96ba2ec487a8bb48073003405684a5095e001c01584db09c61a3c01c87470076011410a8e6b0bfe34ac68889f30812109402583ed261e409480f888d05f20bec06d86e90dc6168c1f184fc808b02a480c930f0db20d9201dc8150bfe4c3c0e28cd7203e2d445cb8bb112e6014c07586e90dc6182c05780d0807312bc001843f098622e43e08039209a01f46a34039895e000c21f800d098622e43e080ad038a03ac9878bb517362f444c18b55084a012ca6980af05f6002c3f380de800f12bc01c800700c2011401d805f068218348d18805115a24841ac80a70b3e4a040388cc3095e18341a088051242468c4568359014e167c9408071000e39b420b838b1cdd01c600382c5000636bc03893a11c59029e00380031c62330c738405f807600e40308045000e017c0538cc3175d029e0018bcd000e123c1ac85ff115a22e45e4919b0f82105c433844680bf01140018bcd0b3e2ddc117896b00c2001c1628b95092217fc02f80a7175e0d6420488af1172335c80f930f038a21843e086e30dd2182c05980af01d6132c21088670d1e0c045e5403b8072018409c8061008a001c25780b901d2167c0f492651242220466180070076240c410403b807614fc5b640e98172011400384af000603a45e98cc3000617045cd40e9800e000c01d853f16fa2e6c21380f302e502e60228061095e02e40f49265124222041ac8b8f01d20ef45d940b9808a000c5da835911721f0405c80e910ce2f4a074c007000618e205cc003095e2e6c05c85c117a502e60018045091e07140798b7d0103001c1628003094a490c9c184de80e71d1c257848f08120d6c66b930f203e223437480a300b100e6065803900e6020405c8d0f2342341a068c4cb084902e610a809d892203ba040c0031a2a35142488215095e00a203ed4d3042901ce00680030682183405487ff100a46ac49080730ea6124c242836b0aa638c46b78a6d20324b9c16081850dc61ba430587570eb21a7c28b814e80e70d0440289212346) (ReplayFast.packedGroup 6 0x23ac3dd8011175a486c2098481014200dc01cc0970556049a01bc00317822cd45c985c70386117c5c1401180061a742b3872b00922c6a004c003057212d4004813116e900260018bc3000e4f945c982cf06ba0a3c25a84d9046e2e84004921b054206cc0b8815d0bee09fa004c003059e0d7411b8bc303222f045d6818f0d3a002419b8b1b273e156402d40098006214442a88850f76068c2b38b1a800f000c00480070021008e8c48756800f000c0048007004600e400280030012001c011803900aa2dd402f8b3500061d149e18805006e149a02fc00328662e4c00182bd27861ffc8d191ab10a215043048bc127562c6a02ac0030076017407f8b75009f167c5e3403980062d846aa80f3096a02a40828803100a1f840e5800316c202a46c8804f1b261d1c01c852709b63202027c0031b222d843c8804f010614bc6bd8c81011a35b2011c003000e002401182c720ea495c175868f007600140018bad057a125c300403b80060cf2011c00316c246b48d1885110ce000c5b091ad0ffe20a46c880231b2600e41fa84db258235b40e48c808073000ca384023800636443c8804f00bd001e0018009000e00460c380051699001e004800700a60042003c0030012001c01c803b058e08bc92b92430232008c0028003057a2f0c5e38055029601b2011c0030d1e002401d800708360af400280228073000c01c82c7045e490c02e8119178a2f0c5e383cd2502021449181bd0f822cd4171806d83ce2c6a01cc0031b1e2d840718d92800f002400380390023000c008803b00d30014030c003057a00565e18b75096a0a2400a40118006004402e8bc5175a01041e6849b166a021428d405d80060012020c003178a2f0c5ba8bad03060f3414486e106de0962008c0031b1e2d846aa94c30dc209bc0084039800600e40038009008200ec16392430232001402ac003058e2cd45d680612435010601c875305a6002401d822f0dde01740f381cc8077000c15e904116c100e6003800900d200e4a19803a8073000c1658d911b0a0c649f2921b010a00e2003c009008201540018d8f16c2001c6aa40418082002403480030ea6106c02c82c7045e20c419084f323e603ec2518005166a4f3c5c940698012017c00182c72486046419e8005079a2cd4030c0850379017e0018c8116c20aec820404180120104029875308360b4c02c805d859608bc21e87d480b3000c0928d8e80830024020805380a601560018005178616ac5ba40538006363c2d58d54809f000c5b08d910632020a020c00300120104a198b611b2235ec25a83fd06320a648708d8c8083000c01d804106323642020c00300762d846c68d911ada02a48d688030fc2173c47d403b800601fc19e403980062d846c68d6d01520fbc25a857a806f02dc5d04033a6922e82015c28f06c100a600191d88047000c5d68bc71786125c3294011a68e46b2004c00900060ae45a684b5280a46a2006c0f70b8e0fbc0e180cd071e00dc06a4009857212d41fe800305720b7c42891a321062e82003c0a907a9000692180010b51000e01593e503aa00ac004800d0922123c24980030b3e001c6d48db300221acc7d080ed1a9900460ea80030b3e003424884931b6600ac2538531056e36c416f81c705723532003c009000600342498491000e00ac0d482cb05a2539428f806f0022085c01d83150cee21440af82e3066e04546b981b120e635c2008c00d000600ac00394e500de124c24881d5002238bc1fb8531056e38cc19b814d1ae5004600680030056001ca72806f0922020401182b7066e35bc8d08d6680070034248802b0596000c21f921b010a000c0d7400d83aa12a4003802b03520b2c0c281e3000600cc3a3859f001a0d6c43080290c6a085c0088041009e014c3d990250a72131401c85fb0a6a1b8c05080a3115a083c8d182a928be03ac21a884b0b46016430988dd045a207c42482bd1ab228ec9fa84f904aa0b9417c84fa80a700440ea803306b6167c0d5403986b607542cf84a9000e078c2628039013a36ca027c0410022075401985ff0b3e36c41768de08083004401481d50066003443e85ff0b3e1d1c254802b09b636c41f682ef0f66409429c88ad0a6a1b8c05280a32346517c07584351096168c04e8052802300ac0038029042e00cc0ea85ff06b606a41688315115a0bbc00884611c1100a60ea8033001a21f42ff859f095200ac0038029078a0fdc1de8041204a1ecc29c84c50dd21b8c2fe80a5014622b445991a310ee517c075843b009e37846ac817f182201a42318da2809f07540158053038e35344ff804f08c23542029c1d50056000c1a78db1146e355c35f804f1b8d00a601981d50bfe0d6c01580070052014c198814d0abd014e0298007204a1b3c2e5929d1b0100a60198053000e0d6c0ea84a903c600a402a846103760fb40398e1280ab17fc00381e3104200e47474053800e00ac0d482d1094a136431480230f6614e42fd80a104fe05740b1404f8996173c0d28424806700cc8e9800302fa107c72f40338066474c01581d50006136c02980f3009e01541034053800e00ac16584eb012a0e8425284e30a4a01140018dc2808b06a4168851f0226007a019c1d5095200cc022883f0006378c6da85c11bbd0116019800700560b2c001804500a601dc60d40539b2e35d407e8d98808b)))) (q (q (ReplayFast.packedGroup 6 0xc004800500060024006803b0002001c5e18061045e4f04a0d8b1b0c562eb2000c003001a0024163800703520004034803a8027000c04d400d8012001c3a9874b079a0034009822f278215c2009c00300121d4c02e874b001a2cd415d8014801b002402e823b000e306c02980408013000c004800716c2004c0068021003e3552010c003086200d495e8d911b2600840018a1103c6115c1878d6c801b002400680031aaa03cc25a8d8f0dc2530c29e400d800600245b0800d004332049fb885123464fcc6bd400d800600246c7801316c200346bd8d93015648aa00fc0030b3e4f0c6c991a300f221444338d908027000c004801316c2363400384b52962000c5b080791b2251f40e54013800600246c78b610106001c3d187a105aa12d400f8c81035218a400982251aaa530c1c4401f80060aeca3e91a88027000c5b08d7b024600840874009802600dc009800900062dd4160859c8027004c0038009004e007c0248605096a01449fb846100950146001845717be0a340918cb68093000c0038013004e18140048b1b051a0d8402d401f800e004c01380090092007c00192bd00a24f3c9fb88011c09014600181e31956271c1878cdc803f4af416882cb0352085c28f801f08c2000c0258337188a3164908927e8093000c3a28b930932012459a92bf121a2e841b6862f00b501260018007257a2f1c16882c1059606a410b851f003e014458d40278006004c00382d100121d4c02480270b2a0ba437c83a7012e4f9416084b500be4fdc025949d2435017e00193d9196d009e0018bc127ca2cd401386a100b711845d640278b8a428c01389148093000c009800700120b043a980490b2a0ba437c83a700b638a425a805f28e612643ad405f800624543e0890d23464fcc9fb8cb680b70b2c0d9921b05820b7c025c00310a2214c8d191ab27e64272024c003000e2f045c98541096a243448a88850f820cdc58d804927ee2cd2024c00303462e82009c00300120b0400994c300920b6c42891a30b3a000c882404980062f0c5ba86e1096a03cc0434029893217c2009c003000e00a402484570012004c34d8e111785004e0038029009200243a9801300be000c1a684570096016c25a81231ca1016e00184b527ee048c1b088550f761cac61d8e3b0ad6117c6f6404b80063364147841d10a2468c2c140138006001c5e1828f096a012c58d8013178e1b6444f404b8006001c1478457166a01d41b08855175a1eec22f815b17050126001802900121d4c024869b0242389c02593cf19b1012e0018413000e0b441658217001a486c74581b302ba19da024c003009200a40048753000e012c02d805f069a019400184b502463812032c4f7257d017e10c815100261e748948199272e1a142c286c480b7000c1608cd919560a3c24c92548097000c00382d10052002416082cb0352003428f804b069a495424c8e2721ea38aa025d4e102a208440894049800600a400482c1000e2f0c5c9869b09321d5c4868915110a1f045d084b100922cd403a8b1b251602245c1404980062f0c0068653178d00a600180090ea61e8c0418bc30d3600a401cc0030ea61e8c0418bc3178206fc9f28b348053000c3a987a301062f045c985c31742100c1eb87f0803f53840a881ff0225004e31182d50432054418388a504161c1c2c481fa801b001c31182cb0352176c2f38217003e075c11a9177013e004c86c81da8013000c0038009001a1db40148bc50b2a00e40848dd68073000c3028c5711d20cda014c00d005200dc001810916e900a600682b90012001c2188029006a06e41df403585a2033c96080f90d62174c310815f0af21bf4088827f0aaa118c1814029800e12940068009006a0c6c9f284030052000c0d482d10c5208940da81e329ca00e40248e4f18a602ac14691648093000c15c84b30e8e46a492791a105be028c0328a8718762144146811d109209c4a1285a501d6024a01cc49d027d00a60018b9317822e8489184f1124602843e083a9066e2c6a006c003001200345e282b9096a000c3bc91a8801b001c25a800c80230324041400d800601e45e382b900064f6472a4009801200e4001800d002243d4708400d800612cc3b68431001a530c01482b925e9004600180108073000c87a8e88801b000c165800705a206a428f876d094a18a41a7800d072a004687a8bc2801b179410b83a10096067409781128013000c0048011001a3a2c66e828f2371003601b8003001a3a2466d828f185900360018007059e129419984b5001a3a0c727828f0245003600184b505720b3c8d482df01420294055885310ae21547288cb7105221f43f088eb0f76012471d921b0826021400680391c090126001869d2162159c36792fb1875004600180092282001c16581a900223a2c7468395069e179410b83a109d60a14a37812f012a01146ec4011802200de00182b9096a04c49ec8dba8023000c0088e8905720a3ca7e8e528023000c00385db046a0b2c16a81a90a3e06449f2801124360a8404281b302e20574a708213069a028417094bf10a2493c101401180060644041843105960b540d4851f0bb608d420c818f094a176c11a83cd012a06cc1bd9249074d00260018bc517862f1c004814100220a145ba401180062cd45e1828f059e129425a800706662f041ce885710aa) (q (ReplayFast.packedGroup 6 0x2fc00d806b0d0a003400780110cce07cc0054011804a133402b400f804e08740098fd1207a0092006c19b0432193c333832d0252008a004c003000e0004056845908aa0024013800d1222008400f400d800600240138007000202b422c8455000a00342fc879d0242450c7f184bd001e0bc4367844b22720d0c1158dfa801f0874881400d8012009c0038001015a116422a80050f2605040238011001a142c347800e804f000c087400f8006009c214844b2046090413e800e804f000c5c18dfd065e37b2007cc55001e08aa006c0030f26009402b844b20461edc13e8c551636530c0064025800632746af86151839008632e810b06524c742cc4011800a002410e8001015a115422c8047000e1e4c00980030046043c87b83491fa1002600180070c6a00040568455000a05bc00482190cca19ac32c866f0022065c01085f90f3a048413d94c320de450c8488fe3228e453489e91390a0201341e140218006001c004866b000202b400284550c6a05bc33286590cde00440cb821908b21e4c0239023004610a4100801900420f746bd4023800632746fe8d05058637b2008c003028243042fc879d024209eca619143226641748a3914d068a44f4296803f070237da004c003000e0004056845908aa0014004931b2986008c0c9819b2046054c334865d003e000ca6180070c6a0004056845908aa0f34023832924821a3c87d902d00220eec87c40238006050400fc5f90242440a004c003000e0004056845908aa001401181930336408c2c286690cba194400485f90f3a048413d94c32205002600080ad000a115422c8007004618d43c983cd008e0ca4042868f0d921a0408380030182007c0128009004235b42358d92804b000c2f08b4d00324d22011c003028243042fc879d0242440c7ec910f298600541a3827b0cae447200fc0030022005400c8021030e007c6b6402180060a3c15c8d3b27623a2a00fc0a907d240ba00cc00316c20a3c5e140158006357c1478dfa8023000c87f90b721f643dc7e8834707f1001e0018001015a1154002801101062d845e18b35175a2f04147869d27ee241c003401180060004056845908aa001438a87a30f42011c00880310446166c009c003021e43f2008c003097a05041678011043e0b542418197028607cc0a890230d16530c22784290d9e357c2db8d9c8023064c219819a801f000c62a8c590db6302a002c001015a116c002400b800604a40128c1c8013140c170885123460052002c001015a0014004800b0f3a003c009821708aa0072007c003001200145b08bc3178a004422b800e8023000c0048bc516c22f0c01c800f8a322e4a005c009000a0b2c00080ad06ba12f404c800f0026002a007c2170c460bc408f92168017000c5e28b6117861a6c00080ad01322dd401c8029172500260018005000202b40d482cb0012002c1ca834f042e17941d084eb28de010c2928095008a530c22a80030d921a140168153001a363c2828e8a801b000c0068d7b1b26509c6aa400d80060ae4a6985f301cd002e00484a5001a00149f28001015a12f4007818f00160ca42f581ef00ce05c420a82ff0301002e00184a505960d7418c800d03521d7434286c90ab2149408781e1010a002c7fd400f8002164a005c00305960d74342868f06321b242ac82e108b2215401888108013000c00293e505962d845e182b9051e2e8425c8009069e2f1c347800b074213ac08c8525012a09dc0228b748017000c5e38ba1097213fc5e0400980062e845b08bc3051e2e4c00080ad06322f0420183d7001211545d6869d2279002600182cb06ba089418c8bc116c22f0c4b184a503520004056868f097a12e414782b929a609c4428885310ae21548d1883b11d61eec08180c50496028405a80b101ae00f4005800f09d214543f3926310da038407a832702f2045a002d3e500060014004801300221e740608503002a468c42880192806061ca698d3a803b000c1e340118012001400080ad0182000c009801d2986004405482e10902214c23384b9235635ec729885d1ca10076001908504f6115432c81210bf215cc0c38d3b1a7a00ac69340118006061c69d8d0d1a7a126422e4009a7ca0022006c0030021002600180050012530c00685030c660072006c009000a0c6400194c3000202b41e68003010a0034a518d38801b0d5c006401d8006061c69d8d3f0c2e33ea006c003015252fc22c800d15a63892006c00311f64e6a004c001015a0014004800d02f60f3200cc0030436043c170400d8006140c00a91a310a200340f58d8e802b000c9f7400d80060b8ca6981871b262ff405481592031002600080ad08aa0c6413d9085031e0064316400580062d845e1828f057200145a640078006116439585651705001600180328003000c004800500060024003800102ea2dd402780030012001c000817516ea03cc25a801f166a003413980150202141c8d18bc110a200743048b1a803f000c0048005000600249f28007002a00040ba8b9316ea0af424c80f3003e2f1c011868f09ca1f3c58d8225050e491200fc0030012001c000817516ea03cc25a801527ca2e4c00f810501420af497182d5053e094c90e8bc1238a2c6a00fc0030ffe20148d589210a822f0414f8871178d0056006803b001100360048007000205d43a980548003) (ReplayFast.packedGroup 4 0x9c15d83c880571e5c1cf8008804b12dc009401f8012017400f4007804a00ac0038d61000202b2012c025005a00c4012402b80560094017803180ba0042017c02b004a00b6144805d004500ae003822f00ba00440068293002a0b1c0f393c124860064010811905764fdc0cf8297037a12ec42885b5010a089c16c80d3079a007c0c5818d0bf61e74339402985a21c2c1ec4003800600ba013c0030871009600194c28047000c5ba402180062d3200fc003178100760018b928037000c5d6401980062cd200ac0031635004e0018ba08023000c5e1400f80062f12006c003178d002e3828166800b00140f3823108a5002600080ad08b6001e0018005000202b422a80070012002c00685f90242004417a800e8023000c22a81210bf21164008801522ce3ffc1a3917d0cda0072008c00308aa048495b400d8006002c0048007000202b422c8455000a129416783cd008e4c2c983852f03ca024498e86490cbe01ac93a800d060e07d2006d3df001a018c00c400d800644d489f80631fca0d1c5c1400b8006002400080ad08b2115400585f90242003417a8003024217e4002800fa2a241ac09982431b0a01646c8400da2a200548b3918306923ffa005c009000e0004056845908aa00143a584a5059e0f340a0804726164c1c2978091263a))) (q (ReplayFast.packedGroup 3 0x115400040038006003c003855b0021002e0178020800b116c00040038012007c002800d0006071c01680188007007c002800d004a004401380070ee2163c49180210f82000a002c00901fe007c0118007000a0084170802b10a1001600484a50002115400d93ad010a03fc0088017003a1254001885310aa21f43dd80050032171c1fd8012800b000400484bd00160b5407f80110e9647240028233002a0584347828a800700249fb82e3003200140014001800202ea017c08f002500b61bb80128057468c8418012803f007c015802d0f26009c00680070c624e1a016c007003e002400084a5017603240ef8019001a) (q (ReplayFast.packedGroup 1 0x912003c009000600046b0800b001900160018009000235840068025000a001c15e841d25ea214436791a3253a004c84180208007000422d80030036) (ReplayFast.packedGroup 0 0x2402e8009058e000c11780010f9e0ac49f88005001e1ab400382d10052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37420 : (runProg 6 (evenMask 217) (s37420,get4 s37420 0) p37420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h32 h64 h76 h78 h80 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u32 (R u29 (R u15 Z1556 15) 29) 32)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R Z6947 u24 24),(R u1 Z3 1)⟩,⟨Z1184,Z4422,Z1184,Z1184⟩,⟨(R (R Z2079 u72 72) u103 103),Z5351,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2792,(R Z5789 u103 103),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R Z7329 u75 75),(R u65 Z227 65)⟩,⟨(R Z1412 u75 75),(R Z4624 u103 103),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2319 109),(R Z5438 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u113 Z2921 113),Z5859,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31),Z3859,(R (R Z7639 u24 24) u92 92),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31)⟩,⟨Z1733,Z4727,Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z5530,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3037,(R Z6244 u75 75),Z3037,Z3037⟩⟩,⟨⟨Z1005,(R Z4044 u72 72),Z7835,Z1005⟩,⟨Z1936,(R (R Z4860 u72 72) u103 103),Z1936,Z1936⟩,⟨Z2663,(R Z5630 u103 103),Z2663,Z2663⟩,⟨Z3255,Z6596,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,Z7087,(R u65 Z27 65)⟩,⟨(R (R Z1252 u72 72) u96 96),Z4476,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R Z2157 u44 44),Z5379,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2820,Z5805,Z2820,Z2820⟩⟩,⟨⟨Z300,Z3733,(R Z7368 u75 75),Z300⟩,⟨(R u93 Z1484 93),(R Z4647 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z5471,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2965,(R Z5992 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z900,Z3885,(R (R Z7677 u24 24) u64 64),Z900⟩,⟨Z1783,(R Z4797 u72 72),Z1783,Z1783⟩,⟨(R u113 Z2555 113),(R Z5564 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3067,Z6380,Z3067,Z3067⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4294 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1962,(R (R (R Z4878 u72 72) u103 103) u112 112),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z5669,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨(R (R Z3315 u96 96) u112 112),Z6684,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3581,Z7141,(R u1 Z45 1)⟩,⟨Z1317,Z4556,Z1317,Z1317⟩,⟨(R Z2212 u44 44),(R Z5395 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z5821 u103 103),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3773,(R Z7514 u92 92),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1507 29),(R Z4676 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5488,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z2992,Z6068,Z2992,Z2992⟩⟩,⟨⟨Z934,(R Z4001 u72 72),(R Z7718 u92 92),Z934⟩,⟨Z1825,(R Z4814 u72 72),Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z5581,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3100 u92 92),(R Z6460 u24 24),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z1118 u24 24),Z4343,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1993,(R (R Z4894 u72 72) u112 112),Z1993,Z1993⟩,⟨Z2747,(R Z5685 u103 103),Z2747,Z2747⟩,⟨Z3339,(R Z6800 u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z7248 u74 74),(R u65 Z130 65)⟩,⟨Z1368,Z4595,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5417,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2879,(R Z5838 u112 112),Z2879,Z2879⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3823,(R Z7572 u24 24),(R (R Z481 u12 12) u14 14)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R Z4701 u112 112),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2506 113),Z5505,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3009,Z6156,Z3009,Z3009⟩⟩,⟨⟨Z981,(R Z4028 u72 72),(R Z7747 u64 64),Z981⟩,⟨(R u108 Z1855 108),(R (R Z4833 u72 72) u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2642,Z5614,Z2642,Z2642⟩,⟨Z3198,(R (R Z6531 u64 64) u92 92),Z3198,Z3198⟩⟩,⟨⟨Z1146,Z4374,Z1146,Z1146⟩,⟨Z2039,Z5324,Z2039,Z2039⟩,⟨Z2773,Z5705,Z2773,Z2773⟩,⟨Z3395,(R (R Z6833 u68 68) u92 92),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R Z7015 u64 64),(R u1 Z10 1)⟩,⟨Z1195,(R Z4440 u103 103),Z1195,Z1195⟩,⟨(R u45 Z2084 45),Z5357,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2801,(R Z5793 u103 103),Z2801,Z2801⟩⟩,⟨⟨Z251,Z3688,(R (R Z7335 u24 24) u75 75),Z251⟩,⟨(R u32 Z1420 32),(R (R Z4630 u103 103) u112 112),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u109 Z2325 109),Z5445,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u113 Z2934 113),(R Z5866 u112 112),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3866,(R Z7643 u24 24),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R Z4784 u72 72),Z1737,Z1737⟩,⟨(R u49 Z2527 49),Z5552,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3044,(R Z6260 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4048 u72 72),Z7846,(R Z1015 u24 24)⟩,⟨Z1943,(R Z4866 u72 72),Z1943,Z1943⟩,⟨Z2670,(R Z5638 u112 112),Z2670,Z2670⟩,⟨Z3259,Z6616,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,Z7099,(R u65 Z31 65)⟩,⟨(R u29 Z1260 29),Z4488,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u108 Z2173 108),Z5383,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2834 u103 103),(R Z5809 u112 112),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u15 Z308 15),Z3741,(R Z7390 u75 75),(R u15 Z308 15)⟩,⟨(R u93 Z1489 93),(R Z4654 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z5475,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2976,(R Z6012 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z907,Z3962,(R (R Z7686 u24 24) u64 64),Z907⟩,⟨Z1791,(R Z4801 u72 72),Z1791,Z1791⟩,⟨Z2574,Z5568,Z2574,Z2574⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6408 u92 92),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4304,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,(R (R Z4882 u72 72) u103 103),Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z5673,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3319,(R Z6700 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7165,Z88⟩,⟨Z1327,Z4567,Z1327,Z1327⟩,⟨(R u108 Z2220 108),Z5400,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2867,(R Z5825 u103 103),Z2867,Z2867⟩⟩,⟨⟨Z357,Z3794,Z7531,Z357⟩,⟨(R u93 Z1533 93),Z4687,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5492,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z2996,Z6088,Z2996,Z2996⟩⟩,⟨⟨Z958,(R Z4014 u72 72),(R Z7725 u92 92),Z958⟩,⟨Z1834,(R Z4819 u72 72),Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z5586,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6480 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1124,(R Z4350 u112 112),Z1124,Z1124⟩,⟨Z1999,(R Z4898 u72 72),Z1999,Z1999⟩,⟨Z2751,Z5691,Z2751,Z2751⟩,⟨Z3355,(R (R Z6807 u68 68) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z160,Z3641,(R Z7285 u74 74),Z160⟩,⟨Z1376,(R Z4603 u112 112),Z1376,Z1376⟩,⟨(R u45 Z2298 45),Z5424,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2883,(R Z5845 u112 112),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z524 15),Z3827,(R (R Z7587 u64 64) u92 92),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4706 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5513 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3016,(R Z6184 u74 74),Z3016,Z3016⟩⟩,⟨⟨Z985,(R (R Z4032 u72 72) u112 112),Z7770,Z985⟩,⟨(R Z1867 u68 68),(R Z4837 u72 72),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2647,Z5618,Z2647,Z2647⟩,⟨Z3208,Z6548,Z3208,Z3208⟩⟩,⟨⟨Z1167,Z4396,Z1167,Z1167⟩,⟨Z2043,(R Z5332 u103 103),Z2043,Z2043⟩,⟨Z2777,Z5757,Z2777,Z2777⟩,⟨Z3413,(R (R Z6847 u64 64) u68 68),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7055 u75 75),(R u65 Z19 65)⟩,⟨Z1199,(R Z4449 u112 112),Z1199,Z1199⟩,⟨(R u109 Z2115 109),Z5361,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2809,(R Z5797 u112 112),Z2809,Z2809⟩⟩,⟨⟨Z270,Z3707,(R (R Z7350 u75 75) u92 92),Z270⟩,⟨Z1428,(R Z4635 u103 103),Z1428,Z1428⟩,⟨(R u45 Z2331 45),(R Z5449 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2949,(R Z5956 u68 68),Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3875,(R (R Z7651 u24 24) u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1759,(R Z4789 u72 72),Z1759,Z1759⟩,⟨(R u49 Z2532 49),Z5556,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3048,(R Z6280 u75 75),Z3048,Z3048⟩⟩,⟨⟨Z1028,Z4268,Z1028,Z1028⟩,⟨Z1948,(R Z4870 u72 72),Z1948,Z1948⟩,⟨Z2674,(R Z5645 u112 112),Z2674,Z2674⟩,⟨Z3291,Z6656,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R Z7113 u24 24),(R u1 Z36 1)⟩,⟨(R u93 Z1286 93),(R Z4494 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z5387,Z2189,Z2189⟩,⟨(R Z2838 u103 103),Z5813,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u15 Z315 15),Z3760,Z7493,(R u15 Z315 15)⟩,⟨(R u93 Z1495 93),Z4663,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2393 45),Z5480,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z2983,(R (R Z6028 u64 64) u68 68),Z2983,Z2983⟩⟩,⟨⟨Z923,(R Z3991 u72 72),(R Z7691 u92 92),Z923⟩,⟨(R Z1814 u103 103),(R Z4806 u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),(R Z5572 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u108 Z3081 108),Z6428,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u93 Z1088 93),Z4312,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1973,(R Z4886 u72 72),Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z5677,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3325,(R (R Z6747 u64 64) u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R Z7172 u64 64),(R u1 Z92 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4577,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2270 108),Z5405,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2871,(R (R Z5829 u103 103) u112 112),Z2871,Z2871⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3800,Z7543,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1590 93),(R Z4693 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z5496,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3000,Z6115,Z3000,Z3000⟩⟩,⟨⟨Z967,(R (R Z4019 u72 72) u103 103),(R (R Z7731 u64 64) u92 92),Z967⟩,⟨(R Z1843 u44 44),(R Z4823 u72 72),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2616 113),Z5591,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6496 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1133,Z4359,Z1133,Z1133⟩,⟨Z2030,(R Z4902 u72 72),Z2030,Z2030⟩,⟨Z2757,Z5697,Z2757,Z2757⟩,⟨Z3373,(R (R (R Z6818 u24 24) u68 68) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3647,(R (R Z7320 u24 24) u75 75),(R Z165 u12 12)⟩,⟨(R Z1386 u31 31),Z4608,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u45 Z2304 45),Z5428,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2887,Z5849,Z2887,Z2887⟩⟩,⟨⟨(R u15 Z530 15),Z3843,(R Z7622 u64 64),(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z5522,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3026,(R Z6200 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z991,(R Z4036 u72 72),(R Z7786 u64 64),Z991⟩,⟨(R u45 Z1880 45),(R Z4842 u72 72),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2651,Z5622,Z2651,Z2651⟩,⟨(R (R Z3234 u31 31) u64 64),Z6564,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z1173 u24 24) u31 31),Z4406,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2047,Z5339,Z2047,Z2047⟩,⟨Z2782,(R Z5765 u103 103),Z2782,Z2782⟩,⟨Z3420,(R Z6854 u68 68),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7060 u75 75),(R u65 Z23 65)⟩,⟨Z1234,Z4458,Z1234,Z1234⟩,⟨Z2133,Z5375,Z2133,Z2133⟩,⟨Z2813,Z5801,Z2813,Z2813⟩⟩,⟨⟨(R u78 Z290 78),Z3715,(R Z7364 u75 75),(R u78 Z290 78)⟩,⟨(R u29 Z1470 29),(R Z4642 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z5453,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2958,(R Z5976 u68 68),Z2958,Z2958⟩⟩,⟨⟨Z883,Z3881,(R (R Z7659 u24 24) u64 64),Z883⟩,⟨Z1763,(R Z4793 u72 72),Z1763,Z1763⟩,⟨(R u113 Z2551 113),(R Z5560 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3052,Z6352,Z3052,Z3052⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4280,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1956,(R Z4874 u72 72),Z1956,Z1956⟩,⟨Z2678,Z5652,Z2678,Z2678⟩,⟨(R Z3311 u112 112),(R Z6672 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R Z7120 u92 92),(R u1 Z40 1)⟩,⟨Z1304,Z4504,Z1304,Z1304⟩,⟨Z2208,(R Z5391 u103 103),Z2208,Z2208⟩,⟨Z2843,(R Z5817 u103 103),Z2843,Z2843⟩⟩,⟨⟨Z323,Z3764,(R Z7503 u24 24),Z323⟩,⟨(R u32 (R u29 Z1501 29) 32),Z4671,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z5484 u103 103),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z2988,Z6052,Z2988,Z2988⟩⟩,⟨⟨Z930,(R Z3996 u72 72),(R Z7702 u92 92),Z930⟩,⟨Z1819,(R Z4810 u72 72),Z1819,Z1819⟩,⟨(R u49 Z2588 49),(R Z5577 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3089,Z6444,Z3089,Z3089⟩⟩,⟨⟨Z1105,Z4331,Z1105,Z1105⟩,⟨Z1983,(R Z4890 u72 72),Z1983,Z1983⟩,⟨Z2737,(R Z5681 u103 103),Z2737,Z2737⟩,⟨Z3331,(R Z6793 u68 68),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R (R (R Z7237 u24 24) u64 64) u74 74),(R u1 Z103 1)⟩,⟨(R Z1358 u74 74),Z4588,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5411 u112 112),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2875,(R Z5834 u103 103),Z2875,Z2875⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),Z3813,Z7559,(R (R (R Z455 u74 74) u75 75) u77 77)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R Z4697 u112 112),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32)⟩,⟨(R u49 Z2497 49),(R Z5500 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3005,Z6136,Z3005,Z3005⟩⟩,⟨⟨Z971,(R Z4024 u72 72),Z7738,Z971⟩,⟨Z1847,(R Z4829 u72 72),Z1847,Z1847⟩,⟨Z2633,Z5596,Z2633,Z2633⟩,⟨(R Z3182 u64 64),(R Z6516 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1140,Z4364,Z1140,Z1140⟩,⟨Z2034,Z5317,Z2034,Z2034⟩,⟨Z2768,(R Z5701 u112 112),Z2768,Z2768⟩,⟨Z3385,(R (R Z6826 u24 24) u68 68),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3663,(R Z7324 u75 75),(R u1 Z195 1)⟩,⟨(R Z1408 u92 92),Z4618,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2314 109),Z5434,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2891,(R Z5854 u112 112),Z2891,Z2891⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3854,(R (R Z7634 u24 24) u92 92),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1729,Z4718,Z1729,Z1729⟩,⟨(R u113 Z2518 113),Z5526,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3032,(R Z6220 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z998,(R Z4040 u72 72),(R Z7811 u64 64),Z998⟩,⟨(R u109 Z1917 109),(R Z4846 u72 72),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2659,(R Z5626 u103 103),Z2659,Z2659⟩,⟨Z3243,Z6580,Z3243,Z3243⟩⟩,⟨⟨Z1179,Z4414,Z1179,Z1179⟩,⟨Z2051,(R Z5344 u103 103),Z2051,Z2051⟩,⟨Z2786,(R Z5779 u112 112),Z2786,Z2786⟩,⟨Z3428,(R (R Z6873 u64 64) u68 68),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,Z6951,(R u1 Z4 1)⟩,⟨Z1186,Z4432,Z1186,Z1186⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5353,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2795,(R Z5790 u103 103),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z232 65),Z3679,(R Z7330 u75 75),(R u65 Z232 65)⟩,⟨(R u32 Z1414 32),(R Z4627 u103 103),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u109 Z2320 109),Z5439,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u113 Z2927 113),(R Z5863 u112 112),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31),Z3860,(R (R Z7640 u24 24) u92 92),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31)⟩,⟨Z1734,Z4730,Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z5531,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3038,(R (R Z6248 u24 24) u75 75),Z3038,Z3038⟩⟩,⟨⟨Z1009,(R Z4045 u72 72),(R Z7841 u64 64),Z1009⟩,⟨Z1937,(R (R Z4863 u72 72) u112 112),Z1937,Z1937⟩,⟨Z2666,(R Z5631 u103 103),Z2666,Z2666⟩,⟨Z3256,(R Z6600 u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,Z7089,(R u65 Z28 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z4482 u103 103),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R Z2158 u44 44),Z5380,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2822,Z5806,Z2822,Z2822⟩⟩,⟨⟨(R u15 Z302 15),Z3735,(R (R Z7369 u64 64) u75 75),(R u15 Z302 15)⟩,⟨(R u93 Z1485 93),(R Z4648 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5472,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z2966,(R Z5996 u68 68),Z2966,Z2966⟩⟩,⟨⟨Z901,Z3886,(R Z7680 u24 24),Z901⟩,⟨Z1787,(R Z4798 u72 72),Z1787,Z1787⟩,⟨(R u113 Z2556 113),(R Z5565 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6392,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4296 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1963,(R (R Z4879 u72 72) u103 103),Z1963,Z1963⟩,⟨(R u49 Z2693 49),Z5670,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6688 u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3582,(R Z7144 u64 64),(R u65 Z67 65)⟩,⟨Z1321,(R Z4559 u103 103),Z1321,Z1321⟩,⟨Z2215,(R Z5396 u103 103),Z2215,Z2215⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z5822 u103 103),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3774,(R Z7516 u92 92),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1509 29),Z4679,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5489 u112 112),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z2993,Z6072,Z2993,Z2993⟩⟩,⟨⟨Z936,(R Z4002 u72 72),(R Z7720 u92 92),Z936⟩,⟨Z1828,(R Z4816 u72 72),Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z5582,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3105,(R Z6464 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R Z1119 u24 24),Z4347,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1994,(R (R Z4895 u72 72) u112 112),Z1994,Z1994⟩,⟨Z2748,(R Z5686 u103 103),Z2748,Z2748⟩,⟨Z3341,(R Z6801 u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3635,(R Z7249 u74 74),(R (R Z139 u68 68) u75 75)⟩,⟨Z1369,Z4596,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5419,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2880,Z5839,Z2880,Z2880⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3824,(R (R Z7577 u24 24) u64 64),(R (R Z482 u12 12) u14 14)⟩,⟨Z1659,(R Z4702 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2507 113),Z5506,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3011,(R Z6168 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z982,(R (R Z4029 u72 72) u112 112),(R Z7758 u64 64),Z982⟩,⟨Z1856,(R Z4834 u72 72),Z1856,Z1856⟩,⟨Z2644,Z5615,Z2644,Z2644⟩,⟨Z3205,(R (R Z6532 u64 64) u92 92),Z3205,Z3205⟩⟩,⟨⟨Z1148,Z4386,Z1148,Z1148⟩,⟨Z2040,Z5325,Z2040,Z2040⟩,⟨Z2774,Z5707,Z2774,Z2774⟩,⟨Z3397,(R (R Z6836 u68 68) u92 92),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,Z7029,(R u1 Z11 1)⟩,⟨Z1196,Z4443,Z1196,Z1196⟩,⟨(R u45 Z2095 45),(R Z5358 u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2802,(R Z5794 u103 103),Z2802,Z2802⟩⟩,⟨⟨Z260,Z3689,(R (R (R Z7342 u24 24) u64 64) u75 75),Z260⟩,⟨Z1422,(R (R Z4631 u103 103) u112 112),Z1422,Z1422⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5446 u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u113 Z2939 113),(R Z5867 u112 112),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3868,(R Z7644 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,(R Z4785 u72 72),Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z5553,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3045,(R Z6264 u75 75),Z3045,Z3045⟩⟩,⟨⟨Z1016,Z4253,(R Z7848 u64 64),Z1016⟩,⟨Z1945,(R Z4867 u72 72),Z1945,Z1945⟩,⟨Z2671,Z5639,Z2671,Z2671⟩,⟨Z3260,Z6620,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R Z7106 u64 64),(R u65 Z32 65)⟩,⟨(R u29 Z1261 29),Z4491,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u108 Z2174 108),Z5384,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2835,(R Z5810 u112 112),Z2835,Z2835⟩⟩,⟨⟨(R u15 Z309 15),Z3756,(R Z7489 u24 24),(R u15 Z309 15)⟩,⟨(R u93 Z1490 93),(R Z4655 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),(R Z5476 u112 112),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z2978,(R Z6016 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z908,(R Z3986 u72 72),(R (R Z7687 u24 24) u64 64),Z908⟩,⟨Z1811,(R Z4803 u72 72),Z1811,Z1811⟩,⟨Z2575,Z5569,Z2575,Z2575⟩,⟨(R (R Z3078 u44 44) u64 64),Z6412,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4306,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1969,(R Z4883 u72 72),Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z5674,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3320,Z6704,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R Z7166 u64 64),(R u1 Z89 1)⟩,⟨Z1329,Z4568,Z1329,Z1329⟩,⟨(R u108 Z2223 108),Z5401,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2868,(R Z5826 u103 103),Z2868,Z2868⟩⟩,⟨⟨Z360,Z3795,Z7540,Z360⟩,⟨(R u93 (R u78 Z1534 78) 93),Z4690,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2490 49),Z5493,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z2997,Z6092,Z2997,Z2997⟩⟩,⟨⟨Z959,(R Z4015 u72 72),(R (R Z7726 u64 64) u92 92),Z959⟩,⟨Z1837,(R Z4820 u72 72),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z5588,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6484 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1125,(R Z4351 u112 112),Z1125,Z1125⟩,⟨Z2001,(R Z4899 u72 72),Z2001,Z2001⟩,⟨Z2752,(R Z5693 u112 112),Z2752,Z2752⟩,⟨Z3357,(R Z6809 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3642,(R (R Z7291 u64 64) u74 74),(R Z162 u12 12)⟩,⟨Z1380,(R Z4604 u112 112),Z1380,Z1380⟩,⟨(R u45 Z2299 45),Z5425,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2884,(R Z5846 u112 112),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z525 15),Z3829,Z7588,(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4707 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z5515,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3018,(R (R Z6188 u24 24) u74 74),Z3018,Z3018⟩⟩,⟨⟨Z986,(R Z4033 u72 72),(R Z7775 u64 64),Z986⟩,⟨Z1871,(R Z4839 u72 72),Z1871,Z1871⟩,⟨Z2648,Z5619,Z2648,Z2648⟩,⟨Z3209,Z6552,Z3209,Z3209⟩⟩,⟨⟨(R (R Z1169 u24 24) u31 31),(R Z4401 u112 112),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2044,Z5334,Z2044,Z2044⟩,⟨Z2778,Z5759,Z2778,Z2778⟩,⟨Z3415,(R Z6848 u68 68),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R Z7057 u75 75) u92 92),(R u65 Z20 65)⟩,⟨Z1200,(R Z4450 u112 112),Z1200,Z1200⟩,⟨(R u109 Z2116 109),Z5362,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,Z5798,Z2810,Z2810⟩⟩,⟨⟨(R Z272 u14 14),Z3708,(R (R (R Z7352 u64 64) u75 75) u92 92),(R Z272 u14 14)⟩,⟨(R u32 Z1431 32),(R Z4636 u103 103),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u45 Z2332 45),Z5450,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2952,(R Z5960 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3876,(R Z7652 u24 24),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1760,(R Z4790 u72 72),Z1760,Z1760⟩,⟨Z2548,Z5557,Z2548,Z2548⟩,⟨Z3049,(R Z6284 u75 75),Z3049,Z3049⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4273,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1950,(R (R Z4871 u72 72) u112 112),Z1950,Z1950⟩,⟨Z2675,(R Z5646 u112 112),Z2675,Z2675⟩,⟨Z3292,Z6660,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R Z7114 u24 24),(R u1 Z37 1)⟩,⟨(R u93 Z1287 93),(R Z4495 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2204,Z5388,Z2204,Z2204⟩,⟨(R Z2839 u103 103),Z5814,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u15 Z317 15),Z3761,Z7495,(R u15 Z317 15)⟩,⟨(R u93 Z1497 93),Z4664,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),(R Z5481 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2984,Z6032,Z2984,Z2984⟩⟩,⟨⟨Z924,(R Z3992 u72 72),(R Z7694 u92 92),Z924⟩,⟨Z1815,(R Z4807 u72 72),Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z5573,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3083,Z6432,Z3083,Z3083⟩⟩,⟨⟨Z1091,Z4316,Z1091,Z1091⟩,⟨Z1974,(R Z4887 u72 72),Z1974,Z1974⟩,⟨Z2731,Z5678,Z2731,Z2731⟩,⟨Z3326,(R (R Z6755 u68 68) u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R Z7207 u74 74),(R u1 Z99 1)⟩,⟨(R Z1355 u92 92),Z4580,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2271 108),(R Z5408 u112 112),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2872,(R (R Z5830 u103 103) u112 112),Z2872,Z2872⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3801,Z7544,(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1592 93),(R Z4694 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),Z5497,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3002,Z6120,Z3002,Z3002⟩⟩,⟨⟨Z968,(R (R Z4020 u72 72) u103 103),(R (R Z7732 u64 64) u92 92),Z968⟩,⟨(R Z1844 u44 44),(R Z4824 u72 72),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2617 113),Z5592,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3158,(R Z6500 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z1134,Z4360,Z1134,Z1134⟩,⟨Z2031,(R Z4903 u72 72),Z2031,Z2031⟩,⟨Z2762,(R Z5698 u112 112),Z2762,Z2762⟩,⟨Z3375,(R (R Z6819 u24 24) u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3649,(R (R Z7321 u75 75) u92 92),(R Z166 u12 12)⟩,⟨Z1401,Z4614,Z1401,Z1401⟩,⟨(R u45 Z2306 45),Z5429,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2888,Z5850,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z531 15),Z3845,Z7625,(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4714,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z5523,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3029,(R Z6204 u74 74),Z3029,Z3029⟩⟩,⟨⟨Z992,(R Z4037 u72 72),Z7789,Z992⟩,⟨Z1894,(R Z4843 u72 72),Z1894,Z1894⟩,⟨Z2652,Z5623,Z2652,Z2652⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6567 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z1175,Z4409,Z1175,Z1175⟩,⟨Z2048,Z5340,Z2048,Z2048⟩,⟨Z2783,(R Z5766 u103 103),Z2783,Z2783⟩,⟨Z3422,(R (R Z6855 u64 64) u68 68),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R Z7062 u75 75),(R u65 Z24 65)⟩,⟨Z1240,Z4460,Z1240,Z1240⟩,⟨Z2136,Z5376,Z2136,Z2136⟩,⟨Z2815,(R Z5802 u112 112),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z291 78),Z3716,(R Z7365 u75 75),(R u78 Z291 78)⟩,⟨(R u29 Z1472 29),(R Z4643 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2360 109),(R Z5465 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2959,(R Z5980 u68 68),Z2959,Z2959⟩⟩,⟨⟨Z894,Z3882,(R Z7661 u24 24),Z894⟩,⟨Z1765,(R (R Z4794 u72 72) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R (R Z5561 u103 103) u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3054,(R Z6356 u24 24),Z3054,Z3054⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z4282 u103 103),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1957,(R Z4875 u72 72),Z1957,Z1957⟩,⟨Z2679,Z5666,Z2679,Z2679⟩,⟨(R Z3312 u96 96),Z6676,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R Z7126 u92 92),(R u1 Z42 1)⟩,⟨Z1307,Z4505,Z1307,Z1307⟩,⟨Z2209,(R (R Z5392 u103 103) u112 112),Z2209,Z2209⟩,⟨Z2846,(R (R Z5818 u103 103) u112 112),Z2846,Z2846⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3765,(R Z7504 u24 24),(R (R Z347 u72 72) u79 79)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z4672,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5485 u103 103),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z2989,(R Z6056 u24 24),Z2989,Z2989⟩⟩,⟨⟨Z931,(R Z3998 u72 72),(R (R Z7704 u64 64) u92 92),Z931⟩,⟨Z1821,(R Z4811 u72 72),Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R Z5578 u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u108 Z3090 108),(R Z6448 u64 64),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z1114,Z4336,Z1114,Z1114⟩,⟨Z1984,(R Z4891 u72 72),Z1984,Z1984⟩,⟨Z2742,(R (R Z5682 u103 103) u112 112),Z2742,Z2742⟩,⟨Z3333,(R (R Z6794 u24 24) u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z7240 u74 74) u92 92),(R u1 Z104 1)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4590 u103 103),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5412,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2876,(R Z5835 u103 103),Z2876,Z2876⟩⟩,⟨⟨Z469,Z3818,(R Z7565 u64 64),Z469⟩,⟨(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R Z4698 u112 112),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64)⟩,⟨(R u49 Z2500 49),(R Z5501 u112 112),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3006,Z6140,Z3006,Z3006⟩⟩,⟨⟨Z972,(R Z4025 u72 72),Z7739,Z972⟩,⟨(R u108 Z1849 108),(R (R Z4830 u72 72) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2639,Z5597,Z2639,Z2639⟩,⟨Z3183,(R Z6520 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z1142,Z4366,Z1142,Z1142⟩,⟨Z2035,Z5318,Z2035,Z2035⟩,⟨Z2769,Z5702,Z2769,Z2769⟩,⟨Z3390,(R (R (R Z6828 u24 24) u64 64) u68 68),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3668,(R Z7326 u75 75),(R u1 Z207 1)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4619,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2315 109),(R Z5435 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2892,(R Z5855 u112 112),Z2892,Z2892⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),Z3855,(R (R Z7635 u24 24) u92 92),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1730,Z4719,Z1730,Z1730⟩,⟨(R u113 Z2519 113),(R Z5527 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3033,(R Z6224 u74 74),Z3033,Z3033⟩⟩,⟨⟨Z999,(R Z4041 u72 72),(R Z7814 u64 64),Z999⟩,⟨(R Z1920 u103 103),(R Z4847 u72 72),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2660,(R (R Z5627 u103 103) u112 112),Z2660,Z2660⟩,⟨Z3244,Z6584,Z3244,Z3244⟩⟩,⟨⟨Z1180,Z4415,Z1180,Z1180⟩,⟨Z2053,Z5345,Z2053,Z2053⟩,⟨Z2787,(R Z5780 u112 112),Z2787,Z2787⟩,⟨Z3430,(R Z6876 u68 68),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R (R Z6981 u24 24) u64 64),(R u1 Z5 1)⟩,⟨Z1187,Z4434,Z1187,Z1187⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5355 u103 103),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2796,(R (R Z5791 u103 103) u112 112),Z2796,Z2796⟩⟩,⟨⟨Z247,Z3680,(R (R Z7333 u24 24) u75 75),Z247⟩,⟨Z1417,(R Z4628 u103 103),Z1417,Z1417⟩,⟨(R u109 Z2322 109),Z5441,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u113 Z2928 113),(R Z5864 u112 112),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u31 31),Z3861,(R (R Z7641 u24 24) u92 92),(R (R u15 (R Z750 u13 13) 15) u31 31)⟩,⟨Z1735,Z4731,Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R Z5546 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3042,(R (R Z6252 u75 75) u92 92),Z3042,Z3042⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4046 u72 72),(R Z7842 u64 64),(R Z1010 u24 24)⟩,⟨Z1940,(R Z4864 u72 72),Z1940,Z1940⟩,⟨Z2667,(R Z5633 u112 112),Z2667,Z2667⟩,⟨Z3257,Z6608,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R Z7094 u64 64),(R u65 Z29 65)⟩,⟨Z1254,(R Z4484 u103 103),Z1254,Z1254⟩,⟨(R Z2159 u44 44),Z5381,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2828,(R Z5807 u112 112),Z2828,Z2828⟩⟩,⟨⟨(R u15 Z305 15),Z3737,(R (R Z7376 u64 64) u75 75),(R u15 Z305 15)⟩,⟨(R u93 Z1486 93),Z4651,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5473 u103 103),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z2970,(R Z6000 u68 68),Z2970,Z2970⟩⟩,⟨⟨Z904,(R Z3943 u103 103),(R (R Z7681 u24 24) u64 64),Z904⟩,⟨Z1788,(R Z4799 u72 72),Z1788,Z1788⟩,⟨(R u113 Z2557 113),Z5566,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3074 u64 64),(R Z6400 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),Z4297,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1966,(R (R Z4880 u72 72) u103 103),Z1966,Z1966⟩,⟨(R u49 Z2694 49),Z5671,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3317,Z6692,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,(R Z7151 u64 64),(R u65 Z68 65)⟩,⟨Z1322,(R Z4560 u103 103),Z1322,Z1322⟩,⟨(R u108 Z2217 108),(R Z5398 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z5823 u103 103) u112 112),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3780,(R (R Z7521 u64 64) u92 92),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1531 93),Z4680,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5490,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z2994,Z6080,Z2994,Z2994⟩⟩,⟨⟨Z941,(R Z4004 u72 72),(R (R Z7722 u64 64) u92 92),Z941⟩,⟨Z1830,(R Z4817 u72 72),Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z5583,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6472 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1121 u24 24),Z4348,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1996,(R (R Z4896 u72 72) u112 112),Z1996,Z1996⟩,⟨Z2749,(R Z5688 u112 112),Z2749,Z2749⟩,⟨Z3351,(R (R Z6805 u64 64) u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z147,Z3637,(R Z7259 u74 74),Z147⟩,⟨Z1370,Z4599,Z1370,Z1370⟩,⟨(R (R u108 Z2289 108) u112 112),Z5422,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z2881,(R Z5843 u112 112),Z2881,Z2881⟩⟩,⟨⟨(R Z483 u12 12),Z3825,(R Z7582 u92 92),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4703 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z5507,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3012,(R (R Z6172 u74 74) u75 75),Z3012,Z3012⟩⟩,⟨⟨Z983,(R (R Z4030 u72 72) u112 112),Z7761,Z983⟩,⟨(R u108 Z1858 108),(R Z4835 u72 72),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2645,Z5616,Z2645,Z2645⟩,⟨Z3206,Z6536,Z3206,Z3206⟩⟩,⟨⟨Z1160,(R Z4390 u103 103),Z1160,Z1160⟩,⟨Z2041,Z5326,Z2041,Z2041⟩,⟨Z2775,(R Z5753 u103 103),Z2775,Z2775⟩,⟨Z3399,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R Z7030 u64 64),(R u1 Z15 1)⟩,⟨Z1197,Z4444,Z1197,Z1197⟩,⟨(R u45 Z2096 45),Z5359,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2803,(R Z5795 u103 103),Z2803,Z2803⟩⟩,⟨⟨Z263,Z3690,(R (R Z7344 u75 75) u92 92),Z263⟩,⟨(R u32 Z1424 32),(R (R Z4632 u103 103) u112 112),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2329,Z5447,Z2329,Z2329⟩,⟨Z2942,(R Z5868 u112 112),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3873,(R Z7646 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1750,(R Z4786 u72 72),Z1750,Z1750⟩,⟨(R u49 Z2530 49),(R Z5554 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3046,(R Z6272 u75 75),Z3046,Z3046⟩⟩,⟨⟨Z1019,Z4254,(R Z7850 u64 64),Z1019⟩,⟨Z1946,(R (R Z4868 u72 72) u103 103),Z1946,Z1946⟩,⟨Z2672,(R Z5643 u112 112),Z2672,Z2672⟩,⟨Z3261,Z6624,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,(R (R Z7107 u24 24) u92 92),(R u65 Z34 65)⟩,⟨Z1278,Z4492,Z1278,Z1278⟩,⟨(R u108 Z2176 108),(R Z5385 u112 112),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2836 u103 103),Z5811,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z310,Z3758,(R Z7490 u92 92),Z310⟩,⟨(R u93 Z1492 93),(R Z4656 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z5478,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2979,(R Z6020 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z920,(R Z3988 u72 72),(R Z7688 u92 92),Z920⟩,⟨(R Z1812 u103 103),(R Z4804 u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z5570,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3079,Z6416,Z3079,Z3079⟩⟩,⟨⟨(R u93 Z1082 93),Z4308,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1971,(R (R Z4884 u72 72) u112 112),Z1971,Z1971⟩,⟨(R u113 Z2714 113),(R Z5675 u112 112),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3322,(R Z6708 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,(R Z7169 u64 64),(R u1 Z90 1)⟩,⟨Z1330,(R Z4572 u112 112),Z1330,Z1330⟩,⟨Z2232,(R Z5403 u112 112),Z2232,Z2232⟩,⟨Z2869,(R Z5827 u103 103),Z2869,Z2869⟩⟩,⟨⟨Z366,Z3797,Z7541,Z366⟩,⟨(R u93 Z1535 93),Z4691,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),(R Z5494 u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z2998,(R Z6100 u64 64),Z2998,Z2998⟩⟩,⟨⟨Z960,(R Z4016 u72 72),(R Z7727 u92 92),Z960⟩,⟨(R Z1839 u44 44),(R (R Z4821 u72 72) u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2614 113),Z5589,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6488 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1127,(R Z4352 u112 112),Z1127,Z1127⟩,⟨Z2002,(R Z4900 u72 72),Z2002,Z2002⟩,⟨Z2754,Z5694,Z2754,Z2754⟩,⟨Z3359,(R Z6812 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3644,(R Z7311 u75 75),(R Z163 u12 12)⟩,⟨(R Z1382 u31 31),Z4605,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2300 45),(R Z5426 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2885,Z5847,Z2885,Z2885⟩⟩,⟨⟨Z528,Z3830,Z7599,Z528⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4708 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R Z5516 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3020,(R (R Z6192 u74 74) u92 92),Z3020,Z3020⟩⟩,⟨⟨Z988,(R Z4034 u72 72),Z7784,Z988⟩,⟨(R u45 Z1873 45),(R Z4840 u72 72),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2649,(R Z5620 u112 112),Z2649,Z2649⟩,⟨Z3211,Z6556,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1170 u24 24) u31 31),(R Z4402 u112 112),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2045,(R Z5335 u112 112),Z2045,Z2045⟩,⟨Z2780,(R (R Z5763 u103 103) u112 112),Z2780,Z2780⟩,⟨Z3417,(R Z6850 u68 68),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7058 u75 75),(R u65 Z21 65)⟩,⟨Z1228,(R Z4451 u112 112),Z1228,Z1228⟩,⟨(R u109 Z2121 109),Z5373,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2811,Z5799,Z2811,Z2811⟩⟩,⟨⟨(R u78 Z281 78),Z3710,(R Z7353 u75 75),(R u78 Z281 78)⟩,⟨(R Z1437 u12 12),(R Z4639 u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2334 45),Z5451,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2953,(R (R Z5964 u68 68) u74 74),Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3879,(R Z7654 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,(R (R Z4791 u72 72) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z5558,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3050,(R Z6288 u75 75),Z3050,Z3050⟩⟩,⟨⟨(R Z1037 u92 92),Z4276,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1951,(R Z4872 u72 72),Z1951,Z1951⟩,⟨Z2676,Z5648,Z2676,Z2676⟩,⟨Z3295,Z6664,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,(R Z7115 u24 24),(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),(R Z4496 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,Z5389,Z2205,Z2205⟩,⟨Z2840,Z5815,Z2840,Z2840⟩⟩,⟨⟨(R u15 Z318 15),Z3762,(R Z7500 u64 64),(R u15 Z318 15)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4667,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5482 u103 103),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z2985,(R Z6036 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z926,(R Z3993 u72 72),(R (R Z7696 u64 64) u92 92),Z926⟩,⟨(R Z1817 u103 103),(R (R Z4808 u72 72) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),Z5574,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u108 Z3084 108),Z6436,(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z1095,Z4318,Z1095,Z1095⟩,⟨Z1975,(R Z4888 u72 72),Z1975,Z1975⟩,⟨Z2734,Z5679,Z2734,Z2734⟩,⟨Z3327,(R (R Z6766 u68 68) u75 75),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R (R Z7216 u74 74) u92 92),(R u1 Z101 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4584,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5409 u112 112),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2873,(R (R Z5831 u103 103) u112 112),Z2873,Z2873⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3810,(R Z7545 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1594 93),(R Z4695 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2495 49),Z5498,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3003,(R Z6124 u24 24),Z3003,Z3003⟩⟩,⟨⟨Z969,(R Z4022 u72 72),Z7733,Z969⟩,⟨Z1845,(R Z4825 u72 72),Z1845,Z1845⟩,⟨Z2626,(R Z5593 u112 112),Z2626,Z2626⟩,⟨(R Z3180 u64 64),(R Z6504 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1135,Z4362,Z1135,Z1135⟩,⟨Z2032,Z5314,Z2032,Z2032⟩,⟨Z2763,(R Z5699 u112 112),Z2763,Z2763⟩,⟨Z3382,(R (R Z6820 u24 24) u68 68),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3651,(R Z7322 u75 75),(R Z167 u12 12)⟩,⟨Z1404,Z4615,Z1404,Z1404⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5430,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2889,Z5852,Z2889,Z2889⟩⟩,⟨⟨(R Z536 u12 12),Z3849,(R Z7631 u64 64),(R Z536 u12 12)⟩,⟨Z1712,Z4715,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z5524 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3030,(R Z6212 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z993,(R Z4038 u72 72),(R Z7807 u64 64),Z993⟩,⟨(R u109 Z1905 109),(R (R Z4844 u72 72) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2653,Z5624,Z2653,Z2653⟩,⟨(R Z3237 u31 31),(R Z6568 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z1177,Z4410,Z1177,Z1177⟩,⟨Z2049,Z5342,Z2049,Z2049⟩,⟨Z2784,(R Z5767 u103 103),Z2784,Z2784⟩,⟨Z3424,(R Z6857 u68 68),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R Z7064 u75 75),(R u65 Z25 65)⟩,⟨(R (R Z1248 u72 72) u96 96),Z4462,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2145,(R Z5377 u112 112),Z2145,Z2145⟩,⟨Z2817,Z5803,Z2817,Z2817⟩⟩,⟨⟨(R u78 Z293 78),Z3719,(R Z7366 u75 75),(R u78 Z293 78)⟩,⟨(R u29 Z1477 29),(R Z4644 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),(R Z5468 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2962,(R (R Z5984 u24 24) u68 68),Z2962,Z2962⟩⟩,⟨⟨Z897,Z3883,(R Z7664 u24 24),Z897⟩,⟨Z1770,(R Z4795 u72 72),Z1770,Z1770⟩,⟨(R u113 Z2553 113),(R Z5562 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3056,(R Z6360 u92 92),Z3056,Z3056⟩⟩,⟨⟨Z1042,(R Z4284 u103 103),Z1042,Z1042⟩,⟨Z1960,(R (R Z4876 u72 72) u103 103),Z1960,Z1960⟩,⟨Z2680,(R Z5667 u112 112),Z2680,Z2680⟩,⟨(R (R Z3313 u96 96) u112 112),Z6680,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R Z7127 u64 64) u92 92),(R u1 Z43 1)⟩,⟨Z1310,Z4506,Z1310,Z1310⟩,⟨(R Z2210 u44 44),(R Z5393 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2852,(R Z5819 u103 103),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3767,(R Z7506 u24 24),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R Z4674 u112 112),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u109 Z2420 109),(R Z5486 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z2990,(R Z6060 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z932,(R Z3999 u72 72),(R Z7709 u92 92),Z932⟩,⟨Z1822,(R Z4812 u72 72),Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R Z5579 u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u108 Z3092 108),(R (R Z6452 u24 24) u92 92),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4338 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1987,(R Z4892 u72 72),Z1987,Z1987⟩,⟨Z2743,(R Z5683 u103 103),Z2743,Z2743⟩,⟨Z3335,(R (R Z6795 u68 68) u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R (R Z7245 u74 74) u92 92),(R u65 Z126 65)⟩,⟨Z1360,(R Z4591 u103 103),Z1360,Z1360⟩,⟨(R u108 Z2282 108),Z5413,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2877,(R Z5836 u103 103),Z2877,Z2877⟩⟩,⟨⟨Z479,Z3820,(R (R Z7567 u24 24) u92 92),Z479⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z4699 u112 112),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨(R u49 Z2502 49),(R Z5502 u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3007,Z6148,Z3007,Z3007⟩⟩,⟨⟨Z979,(R Z4026 u72 72),(R Z7740 u64 64),Z979⟩,⟨Z1850,(R Z4831 u72 72),Z1850,Z1850⟩,⟨Z2640,Z5611,Z2640,Z2640⟩,⟨Z3195,(R Z6524 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z1143,Z4368,Z1143,Z1143⟩,⟨Z2037,Z5320,Z2037,Z2037⟩,⟨Z2771,Z5703,Z2771,Z2771⟩,⟨Z3392,(R (R Z6829 u68 68) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3672,(R Z7327 u75 75),(R u65 Z221 65)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4620,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2316 109),Z5436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2893,(R Z5856 u112 112),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),Z3857,(R (R Z7637 u24 24) u92 92),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨Z1731,Z4724,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z5528,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3034,(R Z6228 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z1003,(R Z4042 u72 72),(R Z7816 u64 64),Z1003⟩,⟨Z1924,(R Z4848 u72 72),Z1924,Z1924⟩,⟨Z2661,(R Z5628 u103 103),Z2661,Z2661⟩,⟨Z3245,Z6588,Z3245,Z3245⟩⟩,⟨⟨Z1181,Z4418,Z1181,Z1181⟩,⟨Z2068,(R Z5347 u112 112),Z2068,Z2068⟩,⟨Z2789,(R Z5782 u112 112),Z2789,Z2789⟩,⟨Z3460,(R (R Z6877 u64 64) u68 68),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R (R Z6991 u64 64) u92 92),(R u1 Z8 1)⟩,⟨Z1193,(R Z4439 u103 103),Z1193,Z1193⟩,⟨(R (R Z2082 u72 72) u112 112),Z5356,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2797,(R Z5792 u103 103),Z2797,Z2797⟩⟩,⟨⟨Z250,Z3684,(R (R Z7334 u24 24) u75 75),Z250⟩,⟨(R u32 Z1418 32),(R (R Z4629 u103 103) u112 112),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u109 Z2323 109),Z5444,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u113 Z2933 113),(R Z5865 u112 112),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z830,Z3864,(R (R (R Z7642 u24 24) u64 64) u92 92),Z830⟩,⟨Z1736,Z4732,Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R Z5551 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3043,(R Z6256 u75 75),Z3043,Z3043⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4047 u72 72),Z7844,(R Z1011 u24 24)⟩,⟨Z1941,(R Z4865 u72 72),Z1941,Z1941⟩,⟨Z2669,Z5635,Z2669,Z2669⟩,⟨Z3258,Z6612,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R Z7096 u92 92),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),Z4487,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2165 108),(R Z5382 u103 103),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2831,(R Z5808 u112 112),Z2831,Z2831⟩⟩,⟨⟨Z306,Z3738,(R (R Z7387 u64 64) u75 75),Z306⟩,⟨(R u93 Z1488 93),Z4652,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z5474,Z2382,Z2382⟩,⟨Z2973,(R Z6008 u68 68),Z2973,Z2973⟩⟩,⟨⟨Z906,Z3959,(R (R Z7684 u24 24) u64 64),Z906⟩,⟨Z1789,(R Z4800 u72 72),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z5567 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6404 u24 24),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z1065,Z4300,Z1065,Z1065⟩,⟨Z1967,(R (R Z4881 u72 72) u103 103),Z1967,Z1967⟩,⟨Z2705,(R Z5672 u103 103),Z2705,Z2705⟩,⟨Z3318,Z6696,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3586,(R Z7162 u64 64),(R u65 Z71 65)⟩,⟨Z1323,Z4564,Z1323,Z1323⟩,⟨(R u108 Z2218 108),Z5399,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z5824 u103 103),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z354,Z3793,Z7523,Z354⟩,⟨(R u93 (R u78 Z1532 78) 93),Z4683,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5491,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z2995,Z6084,Z2995,Z2995⟩⟩,⟨⟨Z957,(R Z4012 u72 72),(R Z7724 u92 92),Z957⟩,⟨Z1831,(R (R Z4818 u72 72) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z5585,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6476 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1122,(R Z4349 u112 112),Z1122,Z1122⟩,⟨Z1998,(R (R Z4897 u72 72) u112 112),Z1998,Z1998⟩,⟨Z2750,Z5690,Z2750,Z2750⟩,⟨Z3352,(R (R Z6806 u24 24) u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z148,Z3639,(R (R Z7271 u64 64) u74 74),Z148⟩,⟨Z1374,(R Z4602 u112 112),Z1374,Z1374⟩,⟨(R u45 Z2297 45),(R Z5423 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2882,(R Z5844 u112 112),Z2882,Z2882⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3826,(R Z7585 u92 92),(R (R Z485 u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4704 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z5508,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3015,(R Z6180 u74 74),Z3015,Z3015⟩⟩,⟨⟨Z984,(R (R Z4031 u72 72) u112 112),(R Z7767 u64 64),Z984⟩,⟨(R u108 Z1861 108),(R Z4836 u72 72),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2646,(R Z5617 u103 103),Z2646,Z2646⟩,⟨Z3207,Z6540,Z3207,Z3207⟩⟩,⟨⟨Z1161,(R Z4392 u103 103),Z1161,Z1161⟩,⟨Z2042,Z5330,Z2042,Z2042⟩,⟨Z2776,(R Z5756 u112 112),Z2776,Z2776⟩,⟨Z3412,(R Z6840 u68 68),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7054 u75 75),(R u1 Z18 1)⟩,⟨Z1198,Z4447,Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z5360,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2807,Z5796,Z2807,Z2807⟩⟩,⟨⟨(R Z268 u14 14),Z3691,(R (R Z7345 u75 75) u92 92),(R Z268 u14 14)⟩,⟨(R u32 Z1426 32),(R Z4634 u103 103),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u45 Z2330 45),Z5448,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2946,Z5869,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3874,(R Z7649 u24 24),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,(R Z4787 u72 72),Z1752,Z1752⟩,⟨(R u49 Z2531 49),Z5555,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3047,(R Z6276 u75 75),Z3047,Z3047⟩⟩,⟨⟨Z1022,Z4266,(R Z7852 u64 64),Z1022⟩,⟨Z1947,(R Z4869 u72 72),Z1947,Z1947⟩,⟨Z2673,(R Z5644 u112 112),Z2673,Z2673⟩,⟨Z3263,(R Z6628 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R Z7110 u24 24),Z35⟩,⟨(R u93 Z1281 93),(R Z4493 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2187 u74 74),Z5386,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z2837 u103 103),Z5812,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u15 Z314 15),Z3759,Z7492,(R u15 Z314 15)⟩,⟨(R u93 Z1493 93),Z4659,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5479,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z2982,(R Z6024 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z922,(R Z3990 u72 72),(R Z7689 u92 92),Z922⟩,⟨(R Z1813 u103 103),(R (R Z4805 u72 72) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),Z5571,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3080,Z6420,Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1083 93),Z4311,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1972,(R Z4885 u72 72),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z5676,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3323,(R Z6712 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R Z7171 u64 64),(R u1 Z91 1)⟩,⟨Z1342,Z4576,Z1342,Z1342⟩,⟨(R Z2241 u75 75),Z5404,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2870,(R (R Z5828 u103 103) u112 112),Z2870,Z2870⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3799,Z7542,(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z4692,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2492 49),Z5495,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z2999,(R Z6108 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z962,(R (R Z4018 u72 72) u103 103),(R (R Z7729 u64 64) u92 92),Z962⟩,⟨(R Z1840 u44 44),(R Z4822 u72 72),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2615 113),(R Z5590 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6492 u24 24) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1132,Z4356,Z1132,Z1132⟩,⟨Z2003,(R Z4901 u72 72),Z2003,Z2003⟩,⟨Z2755,Z5696,Z2755,Z2755⟩,⟨Z3372,(R (R Z6817 u64 64) u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z164,Z3645,(R Z7312 u75 75),Z164⟩,⟨(R Z1383 u31 31),Z4606,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2303 45),Z5427,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2886,Z5848,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z529 15),Z3842,(R Z7611 u64 64),(R u15 Z529 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4711,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z5519,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3023,(R Z6196 u74 74),Z3023,Z3023⟩⟩,⟨⟨Z989,(R Z4035 u72 72),Z7785,Z989⟩,⟨(R u45 Z1879 45),(R (R Z4841 u72 72) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2650,Z5621,Z2650,Z2650⟩,⟨(R (R Z3233 u31 31) u64 64),Z6560,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z1172 u24 24) u31 31),(R Z4404 u112 112),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2046,Z5336,Z2046,Z2046⟩,⟨Z2781,(R Z5764 u103 103),Z2781,Z2781⟩,⟨Z3418,(R Z6853 u68 68),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R Z7059 u75 75),(R u65 Z22 65)⟩,⟨Z1231,(R Z4452 u112 112),Z1231,Z1231⟩,⟨(R u109 Z2122 109),(R Z5374 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2812,Z5800,Z2812,Z2812⟩⟩,⟨⟨(R u78 Z282 78),Z3712,(R Z7362 u75 75),(R u78 Z282 78)⟩,⟨(R u29 Z1469 29),(R Z4640 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),Z5452,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2957,(R (R Z5968 u68 68) u75 75),Z2957,Z2957⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3880,(R Z7658 u24 24),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1762,(R Z4792 u72 72),Z1762,Z1762⟩,⟨(R u113 Z2550 113),(R Z5559 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3051,(R (R Z6292 u64 64) u75 75),Z3051,Z3051⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4277,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1954,(R Z4873 u72 72),Z1954,Z1954⟩,⟨Z2677,Z5649,Z2677,Z2677⟩,⟨Z3301,Z6668,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,(R (R Z7117 u24 24) u64 64),(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),Z4501,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2207,(R Z5390 u103 103),Z2207,Z2207⟩,⟨Z2841,Z5816,Z2841,Z2841⟩⟩,⟨⟨(R u15 Z320 15),Z3763,(R (R Z7501 u24 24) u92 92),(R u15 Z320 15)⟩,⟨Z1500,Z4670,Z1500,Z1500⟩,⟨(R u45 Z2396 45),(R (R Z5483 u103 103) u112 112),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z2987,(R Z6040 u75 75),Z2987,Z2987⟩⟩,⟨⟨Z927,(R Z3994 u72 72),(R Z7699 u92 92),Z927⟩,⟨Z1818,(R Z4809 u72 72),Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z5576,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u108 Z3086 108),Z6440,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z1102,Z4324,Z1102,Z1102⟩,⟨Z1976,(R (R Z4889 u72 72) u112 112),Z1976,Z1976⟩,⟨Z2736,(R Z5680 u103 103),Z2736,Z2736⟩,⟨Z3328,(R (R Z6770 u68 68) u75 75),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R (R (R Z7227 u24 24) u74 74) u92 92),(R u1 Z102 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4587,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2276 108),(R Z5410 u112 112),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2874,(R Z5833 u103 103),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R Z7556 u64 64),(R u1 Z408 1)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z4696 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2496 49),(R Z5499 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3004,Z6132,Z3004,Z3004⟩⟩,⟨⟨Z970,(R Z4023 u72 72),Z7735,Z970⟩,⟨(R u108 Z1846 108),(R Z4826 u72 72),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2628,Z5595,Z2628,Z2628⟩,⟨(R Z3181 u64 64),(R Z6512 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1137,Z4363,Z1137,Z1137⟩,⟨Z2033,Z5315,Z2033,Z2033⟩,⟨Z2764,(R Z5700 u112 112),Z2764,Z2764⟩,⟨Z3384,(R (R Z6823 u24 24) u68 68),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z194,Z3656,(R Z7323 u75 75),Z194⟩,⟨(R (R Z1407 u75 75) u92 92),Z4616,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2313 109),Z5433,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2890,(R Z5853 u112 112),Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3852,(R (R Z7633 u24 24) u92 92),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1723,Z4716,Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z5525,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3031,(R Z6216 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z997,(R Z4039 u72 72),Z7810,Z997⟩,⟨(R u109 Z1906 109),(R Z4845 u72 72),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2654,(R Z5625 u103 103),Z2654,Z2654⟩,⟨Z3242,Z6572,Z3242,Z3242⟩⟩,⟨⟨Z1178,Z4413,Z1178,Z1178⟩,⟨Z2050,Z5343,Z2050,Z2050⟩,⟨Z2785,(R Z5774 u112 112),Z2785,Z2785⟩,⟨Z3427,(R (R Z6862 u64 64) u68 68),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R (R Z7067 u64 64) u75 75),(R u65 Z26 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z4466,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2156,Z5378,Z2156,Z2156⟩,⟨Z2818,Z5804,Z2818,Z2818⟩⟩,⟨⟨(R Z296 u72 72),Z3722,(R Z7367 u75 75),(R Z296 u72 72)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),(R Z4646 u103 103),(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5470,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z2964,(R (R Z5988 u68 68) u92 92),Z2964,Z2964⟩⟩,⟨⟨Z898,Z3884,(R (R Z7666 u24 24) u64 64),Z898⟩,⟨Z1782,(R Z4796 u72 72),Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z5563 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3061,Z6371,Z3061,Z3061⟩⟩,⟨⟨(R u29 Z1044 29),Z4288,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1961,(R (R Z4877 u72 72) u103 103),Z1961,Z1961⟩,⟨Z2681,Z5668,Z2681,Z2681⟩,⟨(R (R Z3314 u96 96) u112 112),Z6683,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7137,(R u1 Z44 1)⟩,⟨Z1316,Z4512,Z1316,Z1316⟩,⟨(R Z2211 u44 44),(R Z5394 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2861 u64 64),(R Z5820 u103 103),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3769,(R (R Z7511 u24 24) u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1505 29),(R Z4675 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z5487 u103 103),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z2991,Z6064,Z2991,Z2991⟩⟩,⟨⟨Z933,(R Z4000 u72 72),(R (R Z7711 u64 64) u92 92),Z933⟩,⟨Z1824,(R Z4813 u72 72),Z1824,Z1824⟩,⟨(R u49 Z2591 49),(R Z5580 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u108 Z3095 108),(R Z6456 u24 24),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4340 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1989,(R Z4893 u72 72),Z1989,Z1989⟩,⟨Z2746,(R Z5684 u103 103),Z2746,Z2746⟩,⟨Z3337,(R Z6798 u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R (R (R Z7247 u64 64) u74 74) u92 92),(R u65 Z127 65)⟩,⟨Z1362,(R Z4592 u103 103),Z1362,Z1362⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5414,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2878,(R Z5837 u103 103),Z2878,Z2878⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3821,(R Z7569 u24 24),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R Z4700 u112 112),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨(R u49 Z2505 49),Z5503,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3008,Z6152,Z3008,Z3008⟩⟩,⟨⟨Z980,(R Z4027 u72 72),Z7742,Z980⟩,⟨(R u108 Z1852 108),(R Z4832 u72 72),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2641,(R Z5612 u112 112),Z2641,Z2641⟩,⟨Z3197,(R Z6528 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z1145,Z4370,Z1145,Z1145⟩,⟨Z2038,(R Z5322 u112 112),Z2038,Z2038⟩,⟨Z2772,Z5704,Z2772,Z2772⟩,⟨Z3393,(R (R Z6830 u68 68) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3675,(R Z7328 u75 75),(R u65 Z226 65)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4623 u103 103),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2318 109),Z5437,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u49 Z2895 49),Z5857,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z3858,(R (R Z7638 u24 24) u92 92),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1732,Z4726,Z1732,Z1732⟩,⟨Z2522,Z5529,Z2522,Z2522⟩,⟨Z3035,(R (R Z6232 u64 64) u74 74),Z3035,Z3035⟩⟩,⟨⟨Z1004,(R Z4043 u72 72),(R Z7817 u64 64),Z1004⟩,⟨Z1930,(R Z4859 u72 72),Z1930,Z1930⟩,⟨Z2662,(R Z5629 u103 103),Z2662,Z2662⟩,⟨Z3254,Z6592,Z3254,Z3254⟩⟩,⟨⟨Z1182,Z4421,Z1182,Z1182⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5350,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2791,Z5786,Z2791,Z2791⟩,⟨Z3462,(R (R Z6882 u64 64) u68 68),Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37420 ok37420)
