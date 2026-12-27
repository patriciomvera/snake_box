import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s38604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507192107217) (lf 8560262142076933308496) (lf 57349)) (node (lf 204817) (lf 3539291) (lf 204817) (lf 204817)) (node (lf 106115288719529) (lf 7822131139562495524888) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116066455) (lf 85221680726024) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1140957195) (lf 16577896665) (lf 1140957195) (lf 1140957195)) (node (lf 828759099802173604) (lf 92369916723224) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 17114325151) (lf 8855211861385427648542) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 792723704772952100) (lf 15101305045) (lf 15101305045))) (node (node (lf 114908697059469) (lf 2105537) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403519221903) (lf 1008905279020490804) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668971721) (lf 900825489865244736) (lf 128107668971721) (lf 128107668971721)) (node (lf 1089999768121016482) (lf 792710503452475400) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 100615985488007) (lf 3457327) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339638579237) (lf 1144006673993547792) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 7896107279136445759534) (lf 15101206733) (lf 15101206733)) (node (lf 1071986469458493610) (lf 6789077440436839301140) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 1335435) (lf 9445818464107209818288) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 3162479) (lf 1466531) (lf 1466531)) (node (lf 499763) (lf 7895981166252251250712) (lf 499763) (lf 499763)) (node (lf 53332287234073) (lf 698136016963354636) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 918813498284261508) (lf 17248755897) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055082509) (lf 774708756708950046) (lf 26941055082509) (lf 26941055082509)) (node (lf 1153027620096901296) (lf 8264961087021922041886) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321375) (lf 1062940781927301158) (lf 15101321375) (lf 15101321375))) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 1080969471201927232) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947084) (lf 1144037461929738336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547813) (lf 828759092217905160) (lf 16443547813) (lf 16443547813))) (node (node (lf 5972893719) (lf 3211577) (lf 5972893719) (lf 5972893719)) (node (lf 103915996881045) (lf 7822203192758487072784) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 8265060178308352278580) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 7305739397988488773654) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1006706695) (lf 16443662517) (lf 1006706695) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 3187075) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575925) (lf 7822284261949826400280) (lf 4362575925) (lf 4362575925)) (node (lf 14564368537) (lf 698139315632504846) (lf 14564368537) (lf 14564368537))) (node (node (lf 96216999387271) (lf 140753864720572) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304007577765) (lf 1144003926154002462) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 8265060166213724373022) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 106390194929471084095537232) (lf 891813891691561016) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 117110136283269) (lf 3162391) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783081) (lf 5829855753602429288464) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966988999) (lf 7527136367765052981292) (lf 14966988999) (lf 14966988999)) (node (lf 15638257831) (lf 1044953867785797640) (lf 15638257831) (lf 15638257831))) (node (node (lf 101165338640532) (lf 3227975) (lf 101165338640532) (lf 101165338640532)) (node (lf 93696104730989123407855638) (lf 7379562399781945344016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416787) (lf 7822320312737077985344) (lf 16443416787) (lf 16443416787)) (node (lf 132507192058031) (lf 9076734923155465437220) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 891803995751956615) (lf 13798732086115580952630) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 127005875364007) (lf 783715955024183312) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523358271) (lf 9371954879332323426328) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 792718756500865044) (lf 1810635) (lf 1810635))) (node (node (lf 1140973577) (lf 2105473) (lf 1140973577) (lf 1140973577)) (node (lf 61027123601455) (lf 783720897659125804) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729259986953) (lf 1080958479844114476) (lf 57729259986953) (lf 57729259986953)) (node (lf 876647) (lf 1044953871208480856) (lf 876647) (lf 876647))) (node (node (lf 47832447049751) (lf 3227941) (lf 47832447049751) (lf 47832447049751)) (node (lf 7084346957107568115856) (lf 6641539514444890226704) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1071978770662473870) (lf 9372026947921477763116) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15638257865) (lf 7674638245168773726220) (lf 15638257865) (lf 15638257865))) (node (node (lf 122608365592727) (lf 3473749) (lf 122608365592727) (lf 122608365592727)) (node (lf 9076653869361651925158) (lf 8265096187314162008080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 9372026958916594040896) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926084202545) (lf 8560262124484747264048) (lf 70926084202545) (lf 70926084202545))))) (node (node (node (node (lf 90119) (lf 132507192074417) (lf 9445831958406169002064) (lf 90119)) (node (lf 794641) (lf 3490145) (lf 794641) (lf 794641)) (node (lf 12416639145) (lf 9371657641756916432920) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 91269867290632) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 3020038157) (lf 17249001657) (lf 3020038157) (lf 3020038157)) (node (lf 1044936280432255140) (lf 864780748853870616) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8657575993) (lf 7527055295275178770462) (lf 8657575993) (lf 8657575993)) (node (lf 1810645) (lf 972867689868099620) (lf 1810645) (lf 1810645))) (node (node (lf 114358941237388) (lf 17248952545) (lf 114358941237388) (lf 114358941237388)) (node (lf 131404458746023) (lf 900819985864613942) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679563) (lf 1080969474960392256) (lf 1679563) (lf 1679563)) (node (lf 7047258149) (lf 1044912086343319560) (lf 7047258149) (lf 7047258149))) (node (node (lf 7895918115861830975622) (lf 3244337) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 64325255864357) (lf 7084324422609508073488) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 8265105211006091182126) (lf 16174948553) (lf 16174948553)) (node (lf 62129722466349) (lf 7674674278363839266836) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 872488965) (lf 7986913395) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 3375473) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11585104751533025017898) (lf 8264925054926368129048) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12691792317210438467608) (lf 747682759690207244) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 918828891648401540) (lf 1153056760913395896) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59926403915789) (lf 819741998096760862) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295867593) (lf 7822284265248361283614) (lf 14295867593) (lf 14295867593)) (node (lf 2089183) (lf 1153012774474874918) (lf 2089183) (lf 2089183))) (node (node (lf 1677893651) (lf 3227913) (lf 1677893651) (lf 1677893651)) (node (lf 35737416605713) (lf 963882476215304259) (lf 35737416605713) (lf 35737416605713)) (node (lf 15906480331) (lf 7822203208151649861676) (lf 15906480331) (lf 15906480331)) (node (lf 7986815079) (lf 1044931877552914440) (lf 7986815079) (lf 7986815079))) (node (node (lf 3825410069) (lf 3391803) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 7084360451406527102992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 9371954894725486215220) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574823) (lf 9445669796933746163734) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 1543626759) (lf 2007253) (lf 1543626759) (lf 1543626759)) (node (lf 56628540203047) (lf 3383707) (lf 56628540203047) (lf 56628540203047)) (node (lf 499765) (lf 9371810764144247308312) (lf 499765) (lf 499765)) (node (lf 14564270233) (lf 792718756098211854) (lf 14564270233) (lf 14564270233))) (node (node (lf 11745239183) (lf 70927023792239) (lf 11745239183) (lf 11745239183)) (node (lf 130303739076749) (lf 98967322124340) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503794375) (lf 8855392005370522796062) (lf 15503794375) (lf 15503794375)) (node (lf 141302345441489) (lf 1071957876786708536) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7822230218758660702340) (lf 3375389) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 6641512492847125954576) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040681671) (lf 8855301941074556616748) (lf 16040681671) (lf 16040681671)) (node (lf 16577781959) (lf 1153049056546455560) (lf 16577781959) (lf 16577781959))) (node (node (lf 118759605084310) (lf 3457353) (lf 118759605084310) (lf 118759605084310)) (node (lf 105015777091751) (lf 8265006115321614434320) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368533) (lf 8265060184905422045248) (lf 14564368533) (lf 14564368533)) (node (lf 16040943791) (lf 9445804912619148918820) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 9740205138888510980100) (lf 17114783975) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322021408760414342) (lf 864770297789153296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228243487) (lf 810740302507048990) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 1044920335634071572) (lf 1826971) (lf 1826971))) (node (node (lf 44533509398543) (lf 70926084087873) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026049777679) (lf 954857689941966892) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745161) (lf 963865989043896366) (lf 57730333745161) (lf 57730333745161)) (node (lf 942147) (lf 1062977065811017832) (lf 942147) (lf 942147))) (node (node (lf 84023517546408279848181766) (lf 3211559) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8855301943827497287824) (lf 7822131135164449013776) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 44535388905489) (lf 7084369475098456277038) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175145161) (lf 7674674273965792755724) (lf 16175145161) (lf 16175145161))) (node (node (lf 999903581552459918) (lf 3424599) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9076653868811560468630) (lf 8855401004873196158992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 8265105227498765598796) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926084186161) (lf 9076870037741356564528) (lf 70926084186161) (lf 70926084186161))))) (node (node (node (node (lf 1106053) (lf 132507057856721) (lf 9076897092324469669996) (lf 1106053)) (node (lf 6510092313) (lf 3178857) (lf 6510092313) (lf 6510092313)) (node (lf 12953526453) (lf 900812294651969560) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 114359611817992) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 81000834017446539126980612) (lf 17248985321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 954852741401444376) (lf 11611234443) (lf 11611234443)) (node (lf 106115557171377) (lf 7084360459103108497438) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523620447) (lf 1098968479434702884) (lf 8523620447) (lf 8523620447))) (node (node (lf 114361021636748) (lf 3187075) (lf 114361021636748) (lf 114361021636748)) (node (lf 8781505959783715651750) (lf 900825483422752832) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663115) (lf 1008916278968844360) (lf 1663115) (lf 1663115)) (node (lf 15906709733) (lf 675621309442588680) (lf 15906709733) (lf 15906709733))) (node (node (lf 7896026205551422750854) (lf 3424565) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93091568025198314593337364) (lf 8264916043329066860560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948497) (lf 7379562419573154644020) (lf 16174948497) (lf 16174948497)) (node (lf 132507057873069) (lf 7674737328758622568468) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 2483200005) (lf 16577880243) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 3195253) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548443) (lf 7379508360984463310872) (lf 1548443) (lf 1548443)) (node (lf 15101272279) (lf 936833944040112140) (lf 15101272279) (lf 15101272279))) (node (node (lf 81604190059559036492267526) (lf 1040507) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651596) (lf 900809546275553310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295867525) (lf 9371810767442782191646) (lf 14295867525) (lf 14295867525)) (node (lf 6510338137) (lf 936845489918836784) (lf 6510338137) (lf 6510338137))) (node (node (lf 5704458261) (lf 3522827) (lf 5704458261) (lf 5704458261)) (node (lf 11215908654132681342992) (lf 1144030862041055299) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027432077) (lf 7527082324569524437036) (lf 14027432077) (lf 14027432077)) (node (lf 7449927751) (lf 936849882931986440) (lf 7449927751) (lf 7449927751))) (node (node (lf 3825410057) (lf 3522875) (lf 3825410057) (lf 3825410057)) (node (lf 1499191) (lf 8264952072126085890064) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 8265006136212335362102) (lf 64327403610133) (lf 64327403610133)) (node (lf 13503521126143666995246) (lf 7674674287159932289060) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 4764917767) (lf 16443547829) (lf 4764917767) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 3506559) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581245) (lf 8855337958876459368472) (lf 1581245) (lf 1581245)) (node (lf 761931) (lf 972862741193359374) (lf 761931) (lf 761931))) (node (node (lf 11745222791) (lf 115457138711704186097745982) (lf 11745222791) (lf 11745222791)) (node (lf 8707709976289488486540) (lf 109962438402120) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430036103) (lf 8855446048566051340318) (lf 14430036103) (lf 14430036103)) (node (lf 1153045214564942032) (lf 1062958374113345606) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 17044108140563) (lf 3490077) (lf 17044108140563) (lf 17044108140563)) (node (lf 132503030833321) (lf 7822104113566684741648) (lf 132503030833321) (lf 132503030833321)) (node (lf 14966907023) (lf 8855337969871575646252) (lf 14966907023) (lf 14966907023)) (node (lf 1908841) (lf 1153052355081388040) (lf 1908841) (lf 1908841))) (node (node (lf 1269899) (lf 3490125) (lf 1269899) (lf 1269899)) (node (lf 135802102669463) (lf 7822320286348798918672) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416725) (lf 8265096213702441074752) (lf 16443416725) (lf 16443416725)) (node (lf 9372026984762366017710) (lf 9076861025044543668262) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1138699) (lf 16577781943) (lf 1138699) (lf 1138699)) (node (lf 128104447402149) (lf 963849490866397200) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575599) (lf 918826693564137502) (lf 12953575599) (lf 12953575599)) (node (lf 999920077649821850) (lf 747682760361295894) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 3288473613) (lf 17249067201) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122137102) (lf 918829986595848227) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564270279) (lf 900818892795478068) (lf 14564270279) (lf 14564270279)) (node (lf 1990885) (lf 1153049058358591592) (lf 1990885) (lf 1990885))) (node (node (lf 87421443301511) (lf 3326247) (lf 87421443301511) (lf 87421443301511)) (node (lf 7717953587) (lf 9371657637358869921808) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192777) (lf 8855256906177794457646) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855486620552901755048) (lf 9002983962463372509196) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 532511) (lf 3178841) (lf 532511) (lf 532511)) (node (lf 35737953558553) (lf 756691609017630744) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653084887) (lf 9371954912317672259668) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129454063665) (lf 9445669815625443835960) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 1138823) (lf 132506789224625) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 3309929) (lf 319523) (lf 319523)) (node (lf 106115288604825) (lf 1144006674530418712) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287348761) (lf 130852286480392) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 112709673787525) (lf 16443580601) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 1008889885857701912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9445602264933595545776) (lf 9371756724247253647390) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523603999) (lf 891803996086911014) (lf 8523603999) (lf 8523603999))) (node (node (lf 10134659219) (lf 3293443) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 963875879145463872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1008923975550238806) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443613413) (lf 972858889278226440) (lf 16443613413) (lf 16443613413))) (node (node (lf 31337759301653) (lf 3424567) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916265447589) (lf 6715398548333900709904) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579089) (lf 8265006135112823734324) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057823917) (lf 9076861015148939018260) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 11074183301) (lf 1675403390463279188) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 3277175) (lf 125906229502117) (lf 125906229502117)) (node (lf 1466539) (lf 7084369463003828371480) (lf 1466539) (lf 1466539)) (node (lf 14564384921) (lf 1071941932861472780) (lf 14564384921) (lf 14564384921))) (node (node (lf 87420906365067) (lf 17248919741) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577771) (lf 1008895937332641822) (lf 130304007577771) (lf 130304007577771)) (node (lf 125358554284164) (lf 8265042151815214858270) (lf 125358554284164) (lf 125358554284164)) (node (lf 70925010280529) (lf 1071953478740197424) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 117108257235091) (lf 3162383) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526761) (lf 1080987063388209219) (lf 97318524526761) (lf 97318524526761)) (node (lf 15906480269) (lf 7084369473998944649260) (lf 15906480269) (lf 15906480269)) (node (lf 6912794663) (lf 972891874627551240) (lf 6912794663) (lf 6912794663))) (node (node (lf 101715094462613) (lf 3522881) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424767508503) (lf 7822239221555506102288) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308436063486623764) (lf 8265105215404137693238) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16175194347) (lf 8560226089090658467876) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 13355835527) (lf 13798732086116386390102) (lf 13355835527) (lf 13355835527)) (node (lf 100616656707719) (lf 711647910458277904) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 8265096191712208519192) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 1098963530759962638) (lf 1007691) (lf 1007691))) (node (node (lf 9346855575561) (lf 1153061708850118846) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189349415) (lf 139649252352126) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874311) (lf 864785697729937452) (lf 57729796874311) (lf 57729796874311)) (node (lf 876645) (lf 1044949473161969744) (lf 876645) (lf 876645))) (node (node (lf 47832447000599) (lf 3522847) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751733905) (lf 9371630615761105649680) (lf 106114751733905) (lf 106114751733905)) (node (lf 999913480043151502) (lf 8265105209906579554348) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1621353597059760200) (lf 7674584201973245181964) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 7822338300747308433424) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 8855401031261475225664) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084202601) (lf 7969885249331675054128) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 11476770955) (lf 140204310323415) (lf 11476770955) (lf 11476770955)) (node (lf 101716705222821) (lf 1143993478645309456) (lf 101716705222821) (lf 101716705222821)) (node (lf 12819292319) (lf 7084324430306089467934) (lf 12819292319) (lf 12819292319)) (node (lf 794717) (lf 1044920335768289302) (lf 794717) (lf 794717))) (node (node (lf 5435957257) (lf 141304358904001) (lf 5435957257) (lf 5435957257)) (node (lf 105015240155303) (lf 819754099167117364) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906183) (lf 864791195288076342) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892515) (lf 1108015258960576620) (lf 1892515) (lf 1892515))) (node (node (lf 118207768879239) (lf 3506477) (lf 118207768879239) (lf 118207768879239)) (node (lf 12282388627) (lf 864783497096069136) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632368042000) (lf 7896071250339426730030) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906726091) (lf 7674584203072756809742) (lf 15906726091) (lf 15906726091))) (node (node (lf 6509813785) (lf 3391835) (lf 6509813785) (lf 6509813785)) (node (lf 1405158271937314840) (lf 6715326495137909162008) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 118211661586583) (lf 96767426125872) (lf 118211661586583) (lf 118211661586583)) (node (lf 111225898279995991730552880) (lf 7969930297422576746566) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))))) (node (node (node (node (node (lf 90117) (lf 132507192107185) (lf 8707836094666878156880) (lf 90117)) (node (lf 532505) (lf 3318163) (lf 532505) (lf 532505)) (node (lf 106115288719513) (lf 7895918115857467949080) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061571270) (lf 85222083428360) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 24740152582155) (lf 16577896633) (lf 24740152582155) (lf 24740152582155)) (node (lf 1044931881915957412) (lf 783709902542848024) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1581121) (lf 6641611579735509680158) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 828752501791981604) (lf 15101305037) (lf 15101305037))) (node (node (lf 114910844559503) (lf 17248952545) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403384971431) (lf 1144013269854871604) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874766045382) (lf 918839888374759488) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1876069) (lf 828739301008310280) (lf 1876069) (lf 1876069))) (node (node (lf 118208171532423) (lf 3506479) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638579221) (lf 6420241635954756255760) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948557) (lf 8265060175009817395246) (lf 16174948557) (lf 16174948557)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1335443) (lf 9445818464106941382832) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3260783) (lf 1351717) (lf 1351717)) (node (lf 499755) (lf 8264916047727113371672) (lf 499755) (lf 499755)) (node (lf 103971162662587912732344344) (lf 698139315498287116) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 7527046280383705464964) (lf 15638143161) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416805) (lf 783713201077731358) (lf 59926672416805) (lf 59926672416805)) (node (lf 581699) (lf 8855256897381701435422) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 1071947981182058534) (lf 1827031) (lf 1827031))) (node (node (lf 14161436819) (lf 3547567) (lf 14161436819) (lf 14161436819)) (node (lf 35737416622097) (lf 1144019869408149568) (lf 35737416622097) (lf 35737416622097)) (node (lf 12249124504285601153036) (lf 6641611587432091074604) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1876133) (lf 891809487940616200) (lf 1876133) (lf 1876133))) (node (node (lf 31337759301641) (lf 3277113) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702322458773) (lf 8264925050528321617936) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 8265096207105371308084) (lf 14430150867) (lf 14430150867)) (node (lf 15906480301) (lf 7674674279463350894614) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1543577607) (lf 16443662549) (lf 1543577607) (lf 1543577607)) (node (lf 8412526037914533249156) (lf 3219847) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575917) (lf 7896071238244798824472) (lf 4362575917) (lf 4362575917)) (node (lf 15101272265) (lf 698140415144149006) (lf 15101272265) (lf 15101272265))) (node (node (lf 9731956871) (lf 140753327849660) (lf 9731956871) (lf 9731956871)) (node (lf 103915728511117) (lf 1144001175226966046) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 8855355976573503766558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 936849887965347896) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 810731505810817156) (lf 3277079) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318524493969) (lf 756688309945827344) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040730823) (lf 7822284272944942678060) (lf 16040730823) (lf 16040730823)) (node (lf 16577847527) (lf 1071975465952673800) (lf 16577847527) (lf 16577847527))) (node (node (lf 118757524684948) (lf 3260743) (lf 118757524684948) (lf 118757524684948)) (node (lf 93696104730988573316399126) (lf 7527136352371890192400) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916693) (lf 7896107289032050409536) (lf 14295916693) (lf 14295916693)) (node (lf 17114734831) (lf 9445669804630327558180) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 40133852274697) (lf 17114783987) (lf 40133852274697) (lf 40133852274697)) (node (lf 6715398561535624495238) (lf 810737552788455440) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228309039) (lf 9372026936926361485336) (lf 4228309039) (lf 4228309039)) (node (lf 1810587) (lf 891797948303196180) (lf 1810587) (lf 1810587))) (node (node (lf 26939175854089) (lf 70927023743073) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026184060943) (lf 810742495423397932) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333810761) (lf 810743601713020974) (lf 57730333810761) (lf 57730333810761)) (node (lf 942183) (lf 1062968269717995608) (lf 942183) (lf 942183))) (node (node (lf 84022336846697872777953286) (lf 3260709) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497320616) (lf 7084261372214724771856) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1712209) (lf 7084360467899201519662) (lf 1712209) (lf 1712209)) (node (lf 15638257833) (lf 8560081960708442816524) (lf 15638257833) (lf 15638257833))) (node (node (lf 855771350710796430) (lf 3490133) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9076653869361651925142) (lf 8855391997673941401616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 8855355999663247949896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856716849) (lf 8781623053369664536624) (lf 62129856716849) (lf 62129856716849))))) (node (node (node (node (lf 155655) (lf 141303419363505) (lf 9076861052532334362712) (lf 155655)) (node (lf 794689) (lf 3514795) (lf 794689) (lf 794689)) (node (lf 12416639129) (lf 810740302104395800) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 96767425511432) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 5167521805) (lf 16577798361) (lf 5167521805) (lf 5167521805)) (node (lf 1400875) (lf 864774695835664408) (lf 1400875) (lf 1400875)) (node (lf 8657575985) (lf 7822203200455068467230) (lf 8657575985) (lf 8657575985)) (node (lf 1810637) (lf 1044925283906158628) (lf 1810637) (lf 1810637))) (node (node (lf 936845489248256140) (lf 17248952513) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403384938639) (lf 1008906378532118582) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 1144019869743693888) (lf 15772262603) (lf 15772262603)) (node (lf 7852630117) (lf 1062926485121237000) (lf 7852630117) (lf 7852630117))) (node (node (lf 7896026205551489900690) (lf 3309873) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 64325255864341) (lf 7379472327789397770256) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027399313) (lf 8855446057362144362542) (lf 14027399313) (lf 14027399313)) (node (lf 13429734148749317144620) (lf 7969822183543728963604) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 1409359877) (lf 16577896691) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 3408241) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564861) (lf 8855220865286147522584) (lf 1564861) (lf 1564861)) (node (lf 12691792317210304249880) (lf 792718755963994124) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 1171471) (lf 1108019664322756792) (lf 1171471) (lf 1171471)) (node (lf 90671650296583557193433100) (lf 864777994168983582) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758963845) (lf 7896071241543333707806) (lf 13758963845) (lf 13758963845)) (node (lf 1826975) (lf 828759098861748272) (lf 1826975) (lf 1826975))) (node (node (lf 3556941843) (lf 3260681) (lf 3556941843) (lf 3556941843)) (node (lf 62126769446957) (lf 1008918473160097859) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758980237) (lf 8264925065921484406828) (lf 13758980237) (lf 13758980237)) (node (lf 7047274567) (lf 1071953475719790600) (lf 7047274567) (lf 7047274567))) (node (node (lf 5972893717) (lf 3440955) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 7379508356586416799760) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 7527136373262611120182) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 9076861016248450646038) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 2617368583) (lf 2007221) (lf 2617368583) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 3408255) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 499757) (lf 7822320290746845429784) (lf 499757) (lf 499757)) (node (lf 8265118743802991411352) (lf 828747553117241358) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 10671480971) (lf 115457138711704186634747998) (lf 10671480971) (lf 10671480971)) (node (lf 6936768500368374268044) (lf 100066832859171) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512007) (lf 8265105202209998159902) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397716005191888) (lf 936857584546742342) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 954862087049461892) (lf 3391773) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030849681) (lf 7084234350616960499728) (lf 132503030849681) (lf 132503030849681)) (node (lf 13624729743) (lf 9371810775139363586092) (lf 13624729743) (lf 13624729743)) (node (lf 16577781927) (lf 1071986461069115400) (lf 16577781927) (lf 16577781927))) (node (node (lf 118759605084308) (lf 3375437) (lf 118759605084308) (lf 118759605084308)) (node (lf 105015777091735) (lf 8855301925681393827856) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704738771093) (lf 8855355995265201438784) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114718439) (lf 7674737338654227218470) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 9740205143286557491204) (lf 17114783959) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 900809545336029200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341871) (lf 819747501761806366) (lf 8523341871) (lf 8523341871)) (node (lf 1728715) (lf 1062934734143586324) (lf 1728715) (lf 1728715))) (node (node (lf 1140957193) (lf 2105599) (lf 1140957193) (lf 1140957193)) (node (lf 91277957943850287122169894) (lf 1008900880973979692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12101532535098593321030) (lf 1008901985317683246) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 106994141370981130044981282) (lf 1071984265065775208) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87421443301523) (lf 3227943) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827363070096) (lf 7895918111459421437968) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62128917192781) (lf 7379517380278345973806) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175145129) (lf 7674737324360576057356) (lf 16175145129) (lf 16175145129))) (node (node (lf 8191210140077751713934) (lf 3473751) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1515577) (lf 8855446040869469945872) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 8855446073854818779212) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129722499121) (lf 7674737348549831868472) (lf 62129722499121) (lf 62129722499121))))) (node (node (node (node (lf 1138821) (lf 132507057856689) (lf 9445840980998586548332) (lf 1138821)) (node (lf 6510092305) (lf 3211625) (lf 6510092305) (lf 6510092305)) (node (lf 101716973658265) (lf 963862689435271192) (lf 101716973658265) (lf 101716973658265)) (node (lf 48934106603593) (lf 118757658394632) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 95117487743115) (lf 17248985305) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 954846689523949592) (lf 15772000427) (lf 15772000427)) (node (lf 141300197728433) (lf 7379508364282998194206) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510338079) (lf 1107975678689460260) (lf 6510338079) (lf 6510338079))) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 8781442908838841073806) (lf 918839882200670272) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 1008918477992099916) (lf 1679437) (lf 1679437)) (node (lf 16443580645) (lf 828743699054886920) (lf 16443580645) (lf 16443580645))) (node (node (lf 1253401) (lf 3506485) (lf 1253401) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 8855211853688846254096) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912724066449) (lf 7527136372163099492404) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906726093) (lf 7969930269934786052116) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 10000375941) (lf 16309182643) (lf 10000375941) (lf 10000375941)) (node (lf 125906229469349) (lf 3162487) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564851) (lf 7896017195049270280216) (lf 1564851) (lf 1564851)) (node (lf 123709622509721) (lf 972862741059141644) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9961376916589078724614) (lf 17248985325) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 90673421238057828838834188) (lf 900806791725080606) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125358554317000) (lf 7527172388865490616350) (lf 125358554317000) (lf 125358554317000)) (node (lf 6510338129) (lf 972874286937866288) (lf 6510338129) (lf 6510338129))) (node (node (lf 5704687637) (lf 3178765) (lf 5704687637) (lf 5704687637)) (node (lf 11216124826914795126800) (lf 1008923970718318659) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306155323533) (lf 8264952087519248678956) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927719) (lf 972878680487821320) (lf 7449927719) (lf 7449927719))) (node (node (lf 5972893705) (lf 3350935) (lf 5972893705) (lf 5972893705)) (node (lf 31339772796967) (lf 8855247882485865283600) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230546) (lf 8855301946572114755638) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13503584177088541573166) (lf 7674737337554715590692) (lf 13503584177088541573166) (lf 13503584177088541573166)))) (node (node (node (lf 4765048839) (lf 16443416757) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 3539327) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058221) (lf 7822338305145354944536) (lf 12685058221) (lf 12685058221)) (node (lf 1007709) (lf 1044920335231418382) (lf 1007709) (lf 1007709))) (node (node (lf 11745353871) (lf 115457101795695841518534718) (lf 11745353871) (lf 11745353871)) (node (lf 8707709974640019669132) (lf 117659019796566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575462789254) (lf 9371954882630858309662) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1153045214564909264) (lf 1071965573368102982) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 47830433718291) (lf 3522845) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751766673) (lf 7895891089861657165840) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040648847) (lf 9371846803936382615596) (lf 16040648847) (lf 16040648847)) (node (lf 13282160193960349040712) (lf 8707502790911056789516) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 172045) (lf 3178833) (lf 172045) (lf 172045)) (node (lf 100617327796375) (lf 7896107262643771342864) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 8855392024062220468288) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 7305739412282139934768) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1006739467) (lf 16577650871) (lf 1006739467) (lf 1006739467)) (node (lf 101716705222823) (lf 1008895936393117712) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575583) (lf 1008898686111711262) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 792718756635082774) (lf 1810525) (lf 1810525))) (node (node (lf 5435957261) (lf 17249067249) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 918829986596020270) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15638012103) (lf 1008905283852566580) (lf 15638012103) (lf 15638012103)) (node (lf 1876131) (lf 1071986464089030764) (lf 1876131) (lf 1876131))) (node (node (lf 100615985504407) (lf 3375405) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 774711504548495376) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 7379562416274619760686) (lf 53331750363153) (lf 53331750363153)) (node (lf 1925227) (lf 9445705820233207054348) (lf 1925227) (lf 1925227))) (node (node (lf 794655) (lf 3277145) (lf 794655) (lf 794655)) (node (lf 35737953542169) (lf 6346391613663047041048) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415303) (lf 8855446079352376918102) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926083956785) (lf 9445705844422462865464) (lf 70926083956785) (lf 70926083956785))))) (node (node (node (node (lf 1204359) (lf 9445818464107210014928) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 3342697) (lf 1351843) (lf 1351843)) (node (lf 12953526441) (lf 6641602569237720039448) (lf 12953526441) (lf 12953526441)) (node (lf 53332287332425) (lf 134150821412872) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 112711552868493) (lf 16443449529) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 1080947480969371672) (lf 1417261) (lf 1417261)) (node (lf 1153027620231151800) (lf 7084369466302363254814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321431) (lf 936839992360697894) (lf 15101321431) (lf 15101321431))) (node (node (lf 12013707411) (lf 3326211) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1008911880586788928) (lf 1450033) (lf 1450033)) (node (lf 12249124504285802504266) (lf 1080981569588297814) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1941733) (lf 1044916484389896200) (lf 1941733) (lf 1941733))) (node (node (lf 48929945346069) (lf 3473719) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973625493) (lf 7084333429808762830864) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178546321) (lf 8855301945472603127860) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175177933) (lf 9076897043945958047764) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 1220741) (lf 1675403390463279156) (lf 1220741) (lf 1220741)) (node (lf 125905692565637) (lf 3309943) (lf 125905692565637) (lf 125905692565637)) (node (lf 1466523) (lf 8264961083723387158552) (lf 1466523) (lf 1466523)) (node (lf 123709622493385) (lf 1098963530625744908) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 96216999387275) (lf 16443613405) (lf 96216999387275) (lf 96216999387275)) (node (lf 95119232770189) (lf 1008893184392585246) (lf 95119232770189) (lf 95119232770189)) (node (lf 125358554316932) (lf 8855337962174994251806) (lf 125358554316932) (lf 125358554316932)) (node (lf 6510288977) (lf 1098975076504469552) (lf 6510288977) (lf 6510288977))) (node (node (lf 99516071190661) (lf 3244303) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 1144037461594194016) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132620) (lf 8264961094718503436332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040927463) (lf 1044949469739221000) (lf 16040927463) (lf 16040927463))) (node (node (lf 119307280507029) (lf 3547567) (lf 119307280507029) (lf 119307280507029)) (node (lf 65424633258023) (lf 8264961079325340647440) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262509879316) (lf 8855401025763917086774) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192090799) (lf 8707800041680603316260) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 11208417415) (lf 13798732086116386390070) (lf 11208417415) (lf 11208417415)) (node (lf 127005875314855) (lf 92369916657680) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592311) (lf 8855392002071987912728) (lf 4362592311) (lf 4362592311)) (node (lf 12765696389844770111562) (lf 1107970730014720014) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 1140973581) (lf 1153061708849987774) (lf 1140973581) (lf 1140973581)) (node (lf 61026184060971) (lf 139649252048963) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120453641) (lf 900814494748966956) (lf 44535120453641) (lf 44535120453641)) (node (lf 942181) (lf 1062963871671484496) (lf 942181) (lf 942181))) (node (node (lf 30238650327059) (lf 3244321) (lf 30238650327059) (lf 30238650327059)) (node (lf 132504104607913) (lf 756691608480759824) (lf 132504104607913) (lf 132504104607913)) (node (lf 1071971074081079438) (lf 9371909854331165917228) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1621357445551800392) (lf 6494001588452941152268) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 2080563215) (lf 3375445) (lf 2080563215) (lf 2080563215)) (node (lf 135802505322663) (lf 8265060158517142978576) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 9371909865326282195008) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856913489) (lf 8560181059691454447664) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11476787339) (lf 9372058511608756486326) (lf 11476787339) (lf 11476787339)) (node (lf 128104984289445) (lf 1143993478645571600) (lf 128104984289445) (lf 128104984289445)) (node (lf 17114325175) (lf 7379472335485979164702) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1062934734277804054) (lf 6241820749) (lf 6241820749))) (node (node (lf 44533509398537) (lf 141304358772929) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524477583) (lf 864790095440904244) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564335817) (lf 900819992307105846) (lf 14564335817) (lf 14564335817)) (node (lf 1990891) (lf 1099009161364930670) (lf 1990891) (lf 1990891))) (node (node (lf 118209782161559) (lf 3359023) (lf 118209782161559) (lf 118209782161559)) (node (lf 16308953267) (lf 900812294115098640) (lf 16308953267) (lf 16308953267)) (node (lf 12396716465226405969936) (lf 8265006131814288850990) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906726059) (lf 9076590795872761413646) (lf 15906726059) (lf 15906726059))) (node (node (lf 4362330129) (lf 3440987) (lf 4362330129) (lf 4362330129)) (node (lf 106115288719541) (lf 7084261376612771282968) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 129752774959212) (lf 135804116164759) (lf 135804116164759)) (node (lf 111225898279994892218925104) (lf 8707800060372300988486) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))))) (node (node (node (node (node (lf 155653) (lf 141303419363561) (lf 9445705857616602398800) (lf 155653)) (node (lf 794649) (lf 3375457) (lf 794649) (lf 794649)) (node (lf 12953526455) (lf 8264852997332330070040) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 85222217662472) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 3020005387) (lf 17249001705) (lf 3020005387) (lf 3020005387)) (node (lf 1044936279962468516) (lf 810731500307120152) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 4362543153) (lf 7084333437505344225310) (lf 4362543153) (lf 4362543153)) (node (lf 1843421) (lf 891802896575283236) (lf 1843421) (lf 1843421))) (node (node (lf 114910844559501) (lf 17248952513) (lf 114910844559501) (lf 114910844559501)) (node (lf 131403384971407) (lf 864791194952532022) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 954868685393788992) (lf 1663051) (lf 1663051)) (node (lf 7315726437) (lf 936825693675814920) (lf 7315726437) (lf 7315726437))) (node (node (lf 118209782210711) (lf 3178801) (lf 118209782210711) (lf 118209782210711)) (node (lf 29140480991253) (lf 6641602564839673528336) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 7896161322331974303790) (lf 14027432081) (lf 14027432081)) (node (lf 62129722712109) (lf 9076536755975767752724) (lf 62129722712109) (lf 62129722712109)))) (node (node (node (lf 729663413244969092) (lf 9445818463007429755056) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10773132750418740527108) (lf 3285391) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516139) (lf 8855211858086892765208) (lf 516139) (lf 516139)) (node (lf 12691792317210438565912) (lf 698140415009931276) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 918828891648401546) (lf 1153056760913527000) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926672416781) (lf 810737553727979550) (lf 59926672416781) (lf 59926672416781)) (node (lf 614467) (lf 7379562407478526738462) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 1098969578946330662) (lf 17114587351) (lf 17114587351))) (node (node (lf 7748434236364146507923) (lf 3178761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 1144019866924638272) (lf 62126769446959) (lf 62126769446959)) (node (lf 12249124504285802504204) (lf 6715398563727063498796) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1892455) (lf 936845484885409800) (lf 1892455) (lf 1892455))) (node (node (lf 48929945346057) (lf 3309881) (lf 48929945346057) (lf 48929945346057)) (node (lf 6936804533563976614036) (lf 8855220860888101011472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 8265105214304626065460) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 8781478923887937257494) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 2617319431) (lf 16443662517) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 3416479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532541) (lf 8265006119719660945432) (lf 532541) (lf 532541)) (node (lf 123709622395033) (lf 738675560569667598) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 96217938927759) (lf 134156258083004) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577741) (lf 94569275613228) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736550504384708614) (lf 9371864810638310735902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 141302345490649) (lf 972878684984377400) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 954846693886673028) (lf 3293463) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 132503030849705) (lf 6346364587667236257808) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027382927) (lf 7896071249239915102252) (lf 14027382927) (lf 14027382927)) (node (lf 16040911047) (lf 1153040260453302280) (lf 16040911047) (lf 16040911047))) (node (node (lf 972878684850667668) (lf 3293511) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107957927) (lf 7822284257551779889168) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832836821) (lf 8265042170506912530496) (lf 14832836821) (lf 14832836821)) (node (lf 16175194287) (lf 9445705833427346587684) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 9739988966106397196292) (lf 16577880279) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707362447522) (lf 819734301515366416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4228309023) (lf 774711505488019486) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 936833944576983060) (lf 1827027) (lf 1827027))) (node (node (lf 44531361898505) (lf 70927023743041) (lf 44531361898505) (lf 44531361898505)) (node (lf 25841409253391) (lf 864785697394393132) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933703852041) (lf 864786797241565230) (lf 48933703852041) (lf 48933703852041)) (node (lf 843843) (lf 1071975468972752984) (lf 843843) (lf 843843))) (node (node (lf 84023517438318590189256710) (lf 3309861) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 7379409277394614468624) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53331750395977) (lf 7527082325669036064814) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175145189) (lf 9076590794773249785868) (lf 16175145189) (lf 16175145189))) (node (node (lf 999886538786652302) (lf 3539285) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076626847213796245654) (lf 9371900831738748370960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 8265105225299742343240) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 70926084186217) (lf 9076861030542101807152) (lf 70926084186217) (lf 70926084186217))))) (node (node (node (node (lf 155659) (lf 132507191877809) (lf 9076861061328427384936) (lf 155659)) (node (lf 4362280977) (lf 3162467) (lf 4362280977) (lf 4362280977)) (node (lf 106115288703145) (lf 819747501359153176) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798001593970114710) (lf 101165472088072) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 42334217707533) (lf 16577798329) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154485291) (lf 900803493190197272) (lf 3154485291) (lf 3154485291)) (node (lf 96718788228421268288241712) (lf 8264925058224903012382) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826911) (lf 1062939682415673380) (lf 1826911) (lf 1826911))) (node (node (lf 936845489248256140) (lf 17248821441) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131404458745999) (lf 1144014369366499382) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758980235) (lf 954873083440300104) (lf 13758980235) (lf 13758980235)) (node (lf 7315693605) (lf 1062927584632881160) (lf 7315693605) (lf 7315693605))) (node (node (lf 7896026202252887867526) (lf 3375413) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 64324987297813) (lf 7527046280379342618640) (lf 64324987297813) (lf 64324987297813)) (node (lf 16175079633) (lf 9371954891426951331886) (lf 16175079633) (lf 16175079633)) (node (lf 110016382146554406048989228) (lf 8560117993903508357140) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 2483101701) (lf 16443662547) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 3457393) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548467) (lf 6715425574329711493144) (lf 1548467) (lf 1548467)) (node (lf 14564384981) (lf 828747552983023628) (lf 14564384981) (lf 14564384981))) (node (node (lf 25840603766799) (lf 1153056760108089528) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421238059478307651620) (lf 864780749256523806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295834757) (lf 8265006123018195828766) (lf 14295834757) (lf 14295834757)) (node (lf 17114587295) (lf 828759096714264624) (lf 17114587295) (lf 17114587295))) (node (node (lf 5704425491) (lf 3293449) (lf 5704425491) (lf 5704425491)) (node (lf 62125695672337) (lf 1144026463994478659) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832771277) (lf 8855220876281263800364) (lf 14832771277) (lf 14832771277)) (node (lf 7047274535) (lf 1107982273275625480) (lf 7047274535) (lf 7047274535))) (node (node (lf 31337759285257) (lf 3473723) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857884217955877012) (lf 7527082309176361648144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1089988771796639890) (lf 7822284278442500816950) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69826438291503) (lf 7674593222366639472676) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 4764852231) (lf 16443547829) (lf 4764852231) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 3441023) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953559221) (lf 7896107267041817853976) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 891797947900542990) (lf 778333) (lf 778333))) (node (node (lf 11745222795) (lf 115457138711704186634747966) (lf 11745222795) (lf 11745222795)) (node (lf 8707709976289488486564) (lf 100066833752118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118210990497927) (lf 8855401012569777553438) (lf 118210990497927) (lf 118210990497927)) (node (lf 1013431976714764496) (lf 972886381565771846) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 954862087250813060) (lf 3440925) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106114751766697) (lf 7379382255796850196496) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040681615) (lf 7527172396562072010796) (lf 16040681615) (lf 16040681615)) (node (lf 15503777959) (lf 1108015258624950280) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302683) (lf 3391821) (lf 1302683) (lf 1302683)) (node (lf 101717107859607) (lf 9371810759746200797200) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482325) (lf 9371864829330008408128) (lf 16443482325) (lf 16443482325)) (node (lf 16040911023) (lf 7969930279830390702118) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 9740205143287027277830) (lf 17114783927) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318121824421) (lf 900799095143686160) (lf 97318121824421) (lf 97318121824421)) (node (lf 8523341855) (lf 864783498035593246) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 1071941933398343700) (lf 1728667) (lf 1728667))) (node (node (lf 26939175837705) (lf 17249067249) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957880799342247591950) (lf 1080958479508570156) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12101460473106039095304) (lf 819754099502661684) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892581) (lf 1099005862830047336) (lf 1892581) (lf 1892581))) (node (node (lf 100615582834835) (lf 3260711) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466419) (lf 8264852992934283558928) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 7896026214343152943150) (lf 53331750395921) (lf 53331750395921)) (node (lf 132506789159081) (lf 8781587004781436207116) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 253977) (lf 3490135) (lf 253977) (lf 253977)) (node (lf 35737953558581) (lf 9371954874934276915216) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 9371954907919625748556) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926084153425) (lf 8560181064089500958776) (lf 70926084153425) (lf 70926084153425))))) (node (node (node (node (lf 1204357) (lf 141303419347153) (lf 9445831974898843418734) (lf 1204357)) (node (lf 10625756967207314849808) (lf 3228009) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 12416622761) (lf 1008898685709058072) (lf 12416622761) (lf 12416622761)) (node (lf 48934106603545) (lf 127553751547912) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112709673787531) (lf 17248985273) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745452171) (lf 963853888912908312) (lf 11745452171) (lf 11745452171)) (node (lf 141300197695665) (lf 8264952079822667284510) (lf 141300197695665) (lf 141300197695665)) (node (lf 8523604055) (lf 1153011674963247140) (lf 8523604055) (lf 8523604055))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 954868679756505152) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388921869) (lf 963886879764824148) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908965) (lf 891794094777597960) (lf 1908965) (lf 1908965))) (node (node (lf 1677910037) (lf 3359031) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740197) (lf 9371720687753653223440) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353741) (lf 7822284277342989189172) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906726061) (lf 8560226080294565445652) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 11074117765) (lf 1108019665060905138) (lf 11074117765) (lf 11074117765)) (node (lf 125905424130181) (lf 3211639) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564843) (lf 8264952076524132401176) (lf 1564843) (lf 1564843)) (node (lf 14564384969) (lf 1044920335097200652) (lf 14564384969) (lf 14564384969))) (node (node (lf 9961448974183116652550) (lf 17248985309) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 90673421238059478307602444) (lf 918821190502998046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 116561924391044) (lf 7822320294045380313118) (lf 116561924391044) (lf 116561924391044)) (node (lf 8657838175) (lf 1044931880975925296) (lf 8657838175) (lf 8657838175))) (node (node (lf 83418980840614172431630340) (lf 3195149) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124835161333678096) (lf 1144031961552699459) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15906611405) (lf 8855247897879028072492) (lf 15906611405) (lf 15906611405)) (node (lf 7986798663) (lf 1044936275599491080) (lf 7986798663) (lf 7986798663))) (node (node (lf 5973155865) (lf 3375425) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 7084369458605781860368) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200349672429731860) (lf 9371810780636921724982) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13503584177088541540398) (lf 8707755005684329529380) (lf 13503584177088541540398) (lf 13503584177088541540398)))) (node (node (node (lf 10134610055) (lf 2023543) (lf 10134610055) (lf 10134610055)) (node (lf 96218610196615) (lf 684626312694005776) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548469) (lf 8265060162915189489688) (lf 1548469) (lf 1548469)) (node (lf 778315) (lf 1062934733740933134) (lf 778315) (lf 778315))) (node (node (lf 6420178585566483398790) (lf 141304358953199) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 123156577935456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 9372026940224896368670) (lf 1646665) (lf 1646665)) (node (lf 1153045214430691536) (lf 1107994370387132486) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 30238650343447) (lf 3408159) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 8264825971336519286800) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040845455) (lf 7822338316140471222316) (lf 16040845455) (lf 16040845455)) (node (lf 1621357445551800420) (lf 6789068428839538032652) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 4093812749) (lf 3244369) (lf 4093812749) (lf 4093812749)) (node (lf 135801968418983) (lf 8265042144118633463824) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 9371900858127027437632) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 8560118009296671146032) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 9814001136676590682123) (lf 140204310421719) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 128104984289447) (lf 1008885487811190800) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114341567) (lf 1080956280149770270) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 891797948437413910) (lf 6510321749) (lf 6510321749))) (node (node (lf 44533509398541) (lf 17249067201) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524510375) (lf 1008901984982138926) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013063) (lf 1080962877890625588) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925351) (lf 1099008061853302892) (lf 1925351) (lf 1925351))) (node (node (lf 118208171548823) (lf 3391789) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 783718703803252752) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 7527136368864564609070) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449976939) (lf 9076861010750892507148) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579601) (lf 3342681) (lf 2080579601) (lf 2080579601)) (node (lf 1405154423445291032) (lf 6420178589958019465240) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 119311441649815) (lf 9372026971011221946454) (lf 119311441649815) (lf 119311441649815)) (node (lf 111225898279995991999184976) (lf 9076861034940148318264) (lf 111225898279995991999184976) (lf 111225898279995991999184976))))) (node (node (node (node (lf 1335431) (lf 9445818464107210014896) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 3195245) (lf 1368227) (lf 1368227)) (node (lf 12953526425) (lf 7084324427007554584600) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332377) (lf 135250333057032) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 112711552835717) (lf 17248887001) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 1143997876692082712) (lf 24741897609229) (lf 24741897609229)) (node (lf 1153027620231151792) (lf 7379517371482252951582) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843423) (lf 972868789379727398) (lf 1843423) (lf 1843423))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 1008911876090257472) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249052440094493458444) (lf 1144031964371599446) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15906676901) (lf 828744798566531080) (lf 15906676901) (lf 15906676901))) (node (node (lf 1677910025) (lf 3506487) (lf 1677910025) (lf 1677910025)) (node (lf 134702591025317) (lf 7379481334988652527632) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353681) (lf 9371810779537410097204) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177901) (lf 9445840932620074926100) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1351813) (lf 2007283) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 3342711) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1400987) (lf 7379562404179991855128) (lf 1400987) (lf 1400987)) (node (lf 15101272277) (lf 1107970729880502284) (lf 15101272277) (lf 15101272277))) (node (node (lf 9731956875) (lf 140753864851676) (lf 9731956875) (lf 9731956875)) (node (lf 103915728511141) (lf 1080953531370700830) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 9371846796239801221150) (lf 1630279) (lf 1630279)) (node (lf 8657838169) (lf 1107982275759226928) (lf 8657838169) (lf 8657838169))) (node (node (lf 117108257235077) (lf 3195157) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318524526737) (lf 1144037459110920259) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027415751) (lf 8855256905078282829868) (lf 14027415751) (lf 14027415751)) (node (lf 16577798375) (lf 1062963868517138440) (lf 16577798375) (lf 16577798375))) (node (node (lf 119309428007063) (lf 3162439) (lf 119309428007063) (lf 119309428007063)) (node (lf 65424633159703) (lf 8855256889685120040976) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230484) (lf 8855446061760190873654) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140203907735783) (lf 8781587017975575740452) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 13355901063) (lf 13798732086116386258998) (lf 13355901063) (lf 13355901063)) (node (lf 127004935774343) (lf 774708755769425936) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592303) (lf 8265105198911463276568) (lf 4362592303) (lf 4362592303)) (node (lf 1827037) (lf 738675560972320788) (lf 1827037) (lf 1827037))) (node (node (lf 26939175854093) (lf 1153061708313116862) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189316623) (lf 783720896249823267) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745223) (lf 918828893258481708) (lf 57730333745223) (lf 57730333745223)) (node (lf 827459) (lf 1071971070926241872) (lf 827459) (lf 827459))) (node (node (lf 47830836371475) (lf 3178789) (lf 47830836371475) (lf 47830836371475)) (node (lf 132503030800529) (lf 6346391609265000529936) (lf 132503030800529) (lf 132503030800529)) (node (lf 1071978771065159822) (lf 8855446056262632734764) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1621357445551784008) (lf 6789194529629104635916) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 10551960982613777367054) (lf 3391829) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 135801968320663) (lf 8855355968876922372112) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 8855446067257749012544) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856913457) (lf 8781541988576371720240) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 7453250302387237781643) (lf 17249001717) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521160357) (lf 734173610880778264) (lf 128105521160357) (lf 128105521160357)) (node (lf 12819226783) (lf 7895981169550786134046) (lf 12819226783) (lf 12819226783)) (node (lf 761941) (lf 1071941933532561430) (lf 761941) (lf 761941))) (node (node (lf 5436219409) (lf 2105585) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221927) (lf 963869282075697204) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638077641) (lf 1008906383364194358) (lf 15638077641) (lf 15638077641)) (node (lf 1925283) (lf 1108016360619688046) (lf 1925283) (lf 1925283))) (node (node (lf 100615985488019) (lf 3408175) (lf 100615985488019) (lf 100615985488019)) (node (lf 8929043885775664726162) (lf 1008898685172187152) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078722576) (lf 8855301942174068244526) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040943819) (lf 9445669792535699652622) (lf 16040943819) (lf 16040943819))) (node (node (lf 6509813777) (lf 3473755) (lf 6509813777) (lf 6509813777)) (node (lf 101717107974297) (lf 7379409281792660979736) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068487) (lf 130852286586990) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107241) (lf 9445669823322025230406) (lf 132507192107241) (lf 132507192107241)))))) (node (node (node (node (node (lf 548869) (lf 132507192074449) (lf 9076861048134287851600) (lf 548869)) (node (lf 532497) (lf 3408225) (lf 532497) (lf 532497)) (node (lf 101717107875993) (lf 8855148807692109463576) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002144061571222) (lf 90170355646472) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 5167489035) (lf 17249001689) (lf 5167489035) (lf 5167489035)) (node (lf 1044936280432255142) (lf 819738699561877528) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 70922862534705) (lf 7379481342685233922078) (lf 70922862534705) (lf 70922862534705)) (node (lf 14832804045) (lf 936838892849070116) (lf 14832804045) (lf 14832804045))) (node (node (lf 96766755192972) (lf 17248821441) (lf 96766755192972) (lf 96766755192972)) (node (lf 105015105872015) (lf 864791188510081078) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167996939) (lf 1008911880922333248) (lf 5167996939) (lf 5167996939)) (node (lf 7852597349) (lf 972854491231649800) (lf 7852597349) (lf 7852597349))) (node (node (lf 6715326495144419672198) (lf 3211569) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638464533) (lf 6715389541134645952528) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 8265096203806836424750) (lf 15101206729) (lf 15101206729)) (node (lf 62129722662957) (lf 9076590799171296296980) (lf 62129722662957) (lf 62129722662957)))) (node (node (node (lf 1089541) (lf 1990771) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 3342703) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 417835) (lf 7084333434206809341976) (lf 417835) (lf 417835)) (node (lf 12691760790363645214744) (lf 738675560435449868) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 918828891447050372) (lf 1153056760913526968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538124849165) (lf 810734798842003486) (lf 33538124849165) (lf 33538124849165)) (node (lf 680003) (lf 7527136360068471586846) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 1107976778201088038) (lf 14967038111) (lf 14967038111))) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 62125695688721) (lf 1144024264971190339) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432139) (lf 7084333445201925619756) (lf 14027432139) (lf 14027432139)) (node (lf 7449944167) (lf 972874282441244680) (lf 7449944167) (lf 7449944167))) (node (node (lf 1677893641) (lf 3359035) (lf 1677893641) (lf 1677893641)) (node (lf 9002857885867424759972) (lf 9371729694952907980816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 8855446060660679245876) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 8707800033984021921814) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4764803079) (lf 2007269) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 3359103) (lf 1368103) (lf 1368103)) (node (lf 4094074925) (lf 8855301930079440338968) (lf 4094074925) (lf 4094074925)) (node (lf 15101272217) (lf 747682759824424974) (lf 15101272217) (lf 15101272217))) (node (node (lf 10671497359) (lf 2089087) (lf 10671497359) (lf 10671497359)) (node (lf 103915460010125) (lf 95668787241006) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430052551) (lf 8265096195010743402526) (lf 14430052551) (lf 14430052551)) (node (lf 123709890961617) (lf 1062950677531951160) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 954862087250813074) (lf 3326231) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106114751783057) (lf 6420151563962208682000) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040730767) (lf 8265006130714777223212) (lf 16040730767) (lf 16040730767)) (node (lf 16040911015) (lf 1062977062656868360) (lf 16040911015) (lf 16040911015))) (node (node (lf 972878684850667668) (lf 3342663) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107957911) (lf 7896071233846752313360) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443449557) (lf 7896125303430559924288) (lf 16443449557) (lf 16443449557)) (node (lf 17114718443) (lf 9076861023945032040484) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 79791760533807327459983364) (lf 16577880247) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 864780748316999696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341879) (lf 783718704742776862) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 972862741596012564) (lf 1827019) (lf 1827019))) (node (node (lf 3288473615) (lf 70927023611969) (lf 3288473615) (lf 3288473615)) (node (lf 34637770711055) (lf 918828892922937388) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874249) (lf 900815594260594734) (lf 57729796874249) (lf 57729796874249)) (node (lf 843811) (lf 1153040262265569368) (lf 843811) (lf 843811))) (node (node (lf 84023517546404981246148614) (lf 3162407) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8855301943827497320592) (lf 7526983229984559317008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843418185) (lf 8264952088618760306734) (lf 62127843418185) (lf 62127843418185)) (node (lf 15638241449) (lf 9445525676248111906828) (lf 15638241449) (lf 15638241449))) (node (node (lf 999903581552459926) (lf 3408215) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9076653869361651826838) (lf 8265105194513416765456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 8265096220299510841420) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129722695729) (lf 9445795912016963928112) (lf 62129722695729) (lf 62129722695729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303419347177) (lf 9076870070726705397868) (lf 77978150488493595035746308)) (node (lf 6509764625) (lf 3195235) (lf 6509764625) (lf 6509764625)) (node (lf 106115288703129) (lf 864783497632940056) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777753) (lf 108862053597192) (lf 1777753) (lf 1777753))) (node (node (lf 5167751181) (lf 16577667257) (lf 5167751181) (lf 5167751181)) (node (lf 11745468587) (lf 918817891968114712) (lf 11745468587) (lf 11745468587)) (node (lf 106115691389105) (lf 8855220868584682405918) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338135) (lf 1071946881670430756) (lf 6510338135) (lf 6510338135))) (node (node (lf 114361021636750) (lf 3162371) (lf 114361021636750) (lf 114361021636750)) (node (lf 7010555477762724118670) (lf 900825489529700416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1925323) (lf 963880282695057480) (lf 1925323) (lf 1925323)) (node (lf 7852564517) (lf 1107963581577674760) (lf 7852564517) (lf 7852564517))) (node (node (lf 7896026205551489900678) (lf 3391797) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93089501971846011145191444) (lf 7822194185559232315408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206673) (lf 8264961099116549947444) (lf 15101206673) (lf 15101206673)) (node (lf 16175177963) (lf 9076626827968315326484) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 2483134469) (lf 16577880275) (lf 2483134469) (lf 2483134469)) (node (lf 125905692598437) (lf 3482023) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548459) (lf 7084360455804573614104) (lf 1548459) (lf 1548459)) (node (lf 119311441764505) (lf 891797947766325260) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 25840603750411) (lf 1153055660596461752) (lf 25840603750411) (lf 25840603750411)) (node (lf 90673421184014633310388236) (lf 864777994370547742) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15369674957) (lf 8855301933377975222302) (lf 15369674957) (lf 15369674957)) (node (lf 1843297) (lf 891809493645049904) (lf 1843297) (lf 1843297))) (node (node (lf 3556974613) (lf 3326217) (lf 3556974613) (lf 3556974613)) (node (lf 62126769446929) (lf 1008922871206674499) (lf 62126769446929) (lf 62126769446929)) (node (lf 15906513101) (lf 7084360466799689891884) (lf 15906513101) (lf 15906513101)) (node (lf 7986864231) (lf 891813885987192840) (lf 7986864231) (lf 7986864231))) (node (node (lf 48929945329673) (lf 3506491) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857885867424645268) (lf 7822230214356251344912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 7896071254737473241142) (lf 1744981) (lf 1744981)) (node (lf 13503584177088541573222) (lf 7674638258362913259556) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 2617434119) (lf 16443547861) (lf 2617434119) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 3473791) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559213) (lf 8265042148516679974936) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 936833944174329870) (lf 761939) (lf 761939))) (node (node (lf 10671480967) (lf 115457138711704186634616894) (lf 10671480967) (lf 10671480967)) (node (lf 8707655931444491223180) (lf 105564391891008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503909063) (lf 9371909846634584522782) (lf 15503909063) (lf 15503909063)) (node (lf 1153045214564942040) (lf 1044943975603830854) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1237015) (lf 3473693) (lf 1237015) (lf 1237015)) (node (lf 97318390276241) (lf 7526956208386795044880) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040845511) (lf 7822320301741961707564) (lf 16040845511) (lf 16040845511)) (node (lf 9076870068535266164902) (lf 1153051255569743880) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269907) (lf 3457357) (lf 1269907) (lf 1269907)) (node (lf 135802102669479) (lf 7527172381168909221904) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803989) (lf 7896161332227578953792) (lf 14832803989) (lf 14832803989)) (node (lf 17114718383) (lf 9445669805729839185958) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 9740205143287027277828) (lf 16577781975) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 101716168335525) (lf 918813493921603600) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953575607) (lf 900812295054622750) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 738675561106538518) (lf 1663131) (lf 1663131))) (node (node (lf 44531361882121) (lf 17249067233) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122169870) (lf 864786796906020910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399367) (lf 864790095776448564) (lf 14027399367) (lf 14027399367)) (node (lf 1925349) (lf 1108013062084804712) (lf 1925349) (lf 1925349))) (node (node (lf 118207768879251) (lf 3309863) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 8855148803294062952464) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418129) (lf 8264961095818015064110) (lf 62127843418129) (lf 62127843418129)) (node (lf 15638012073) (lf 9445669791436188024844) (lf 15638012073) (lf 15638012073))) (node (node (lf 253969) (lf 3539287) (lf 253969) (lf 253969)) (node (lf 31339772813337) (lf 9372026932528314974224) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881991) (lf 8855446078252865290324) (lf 122610110881991) (lf 122610110881991)) (node (lf 70926084153393) (lf 8560226100085774745656) (lf 70926084153393) (lf 70926084153393))))) (node (node (node (node (lf 1335429) (lf 141303419314353) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 3260777) (lf 303139) (lf 303139)) (node (lf 12416622745) (lf 1080956279747117080) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348809) (lf 129752774836232) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 95117487743109) (lf 16443580633) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772016811) (lf 1008895936929988632) (lf 15772016811) (lf 15772016811)) (node (lf 869299194305118384) (lf 8855247890182446678046) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376054815) (lf 792724804284579878) (lf 6376054815) (lf 6376054815))) (node (node (lf 5570207763) (lf 3285391) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715618958) (lf 963875884313002048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132727140365) (lf 1008922876038611028) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638241445) (lf 936830091722391560) (lf 15638241445) (lf 15638241445))) (node (node (lf 13745439023113) (lf 3408183) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740181) (lf 6641611572038928285712) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556881) (lf 7896071253637961613364) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177957) (lf 9445705824631253565460) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1155205) (lf 2007157) (lf 1155205) (lf 1155205)) (node (lf 99517413499013) (lf 3252619) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564827) (lf 8855247886883911794712) (lf 1564827) (lf 1564827)) (node (lf 119311441666201) (lf 1062934733606715404) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 9961448981879765196806) (lf 17248985277) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 97318390292621) (lf 954849988058832926) (lf 97318390292621) (lf 97318390292621)) (node (lf 125358017413252) (lf 7896107270340352737310) (lf 125358017413252) (lf 125358017413252)) (node (lf 8657838173) (lf 1062946279485440048) (lf 8657838173) (lf 8657838173))) (node (node (lf 99516071190675) (lf 3244301) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333661712) (lf 1080987066810892384) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14832738445) (lf 9371756731943835041836) (lf 14832738445) (lf 14832738445)) (node (lf 7986798631) (lf 1153030364848504840) (lf 7986798631) (lf 7986798631))) (node (node (lf 48932092846089) (lf 3408193) (lf 48932092846089) (lf 48932092846089)) (node (lf 65424767508519) (lf 7527091316375616405520) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 8265060179407863906358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735787) (lf 7969930278730879074340) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 11208351879) (lf 69826975031351) (lf 11208351879) (lf 11208351879)) (node (lf 127005338443943) (lf 734173610343907344) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548461) (lf 8855355973274968883224) (lf 1548461) (lf 1548461)) (node (lf 680011) (lf 1071941932995690510) (lf 680011) (lf 680011))) (node (node (lf 1187857) (lf 1153061708850118878) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 131952670957680) (lf 1433647) (lf 1433647)) (node (lf 48933703852103) (lf 783720904437121068) (lf 48933703852103) (lf 48933703852103)) (node (lf 843877) (lf 972891879123910736) (lf 843877) (lf 843877))) (node (node (lf 47830836387863) (lf 3490079) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833297) (lf 8855121781696298680336) (lf 132503030833297) (lf 132503030833297)) (node (lf 1071978771065159878) (lf 8265060173910305767468) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13282160193960349040712) (lf 7674512144379207122956) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1279072875734794252) (lf 3293521) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 135801968418967) (lf 8855337954478412857360) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 8265105220901695832128) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946225) (lf 9076626843361478115376) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 9597722763) (lf 140204310421687) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160359) (lf 1080943082922598416) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819292335) (lf 1144006674933071902) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 936833944711200790) (lf 6510321741) (lf 6510321741))) (node (node (lf 3288473609) (lf 141304358904033) (lf 3288473609) (lf 3288473609)) (node (lf 97318524510351) (lf 1008901980485607470) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 1144013272673927220) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 1108015261108060268) (lf 1990887) (lf 1990887))) (node (node (lf 100615582834823) (lf 3457325) (lf 100615582834823) (lf 100615582834823)) (node (lf 16308936883) (lf 810740301567524880) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 7822284274044454305838) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040960235) (lf 9445795892225754628108) (lf 16040960235) (lf 16040960235))) (node (node (lf 4362330137) (lf 3359067) (lf 4362330137) (lf 4362330137)) (node (lf 1405158271937331224) (lf 6641539518842936737816) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804116164807) (lf 9372026976508780085344) (lf 135804116164807) (lf 135804116164807)) (node (lf 111225898279995991998988336) (lf 9445804923614265196600) (lf 111225898279995991998988336) (lf 111225898279995991998988336))))) (node (node (node (node (lf 1204363) (lf 8892402629997261095088) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 3244397) (lf 1400995) (lf 1400995)) (node (lf 12416524441) (lf 7527046284777389129752) (lf 12416524441) (lf 12416524441)) (node (lf 48933972287513) (lf 140747891277832) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 774698310208405636) (lf 17248886969) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964941) (lf 92369916772382) (lf 59926403964941) (lf 59926403964941)) (node (lf 1153027620231119024) (lf 7527091324072197799966) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17114603743) (lf 1044926383417786406) (lf 17114603743) (lf 17114603743))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365777) (lf 1080969474624847936) (lf 26941189365777) (lf 26941189365777)) (node (lf 12249124497688531386380) (lf 1080987067146436704) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007269) (lf 936838887815544840) (lf 2007269) (lf 2007269))) (node (node (lf 3825410071) (lf 3178809) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025301) (lf 7527055287578597376016) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609772716176) (lf 7822338320538517733428) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 15906676941) (lf 7674584207470803320854) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1105927) (lf 16443662549) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855906) (lf 3449251) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 855787295240175770) (lf 7527136356769936703512) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14564368585) (lf 1153006726154289164) (lf 14564368585) (lf 14564368585))) (node (node (lf 87420906365063) (lf 140753864851644) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390243469) (lf 1080950779504255006) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027664485213765386246) (lf 7896125284738862252062) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8657838161) (lf 1153018272033013808) (lf 8657838161) (lf 8657838161))) (node (node (lf 117110136316053) (lf 3277077) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 1144046257687216240) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027415695) (lf 7379562415175108132908) (lf 14027415695) (lf 14027415695)) (node (lf 15638257863) (lf 1153035862406725640) (lf 15638257863) (lf 15638257863))) (node (node (lf 119309428007061) (lf 3211591) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855654) (lf 9371765723749927010320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368595) (lf 9371954895824997842998) (lf 14564368595) (lf 14564368595)) (node (lf 16175194343) (lf 9002947946860493013028) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 13356032135) (lf 13798700558169410289718) (lf 13356032135) (lf 13356032135)) (node (lf 100617059360903) (lf 774698305241579536) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 8855446045267516456984) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 747682760227078164) (lf 1810643) (lf 1810643))) (node (node (lf 44531361898509) (lf 1148553160883421374) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026184060967) (lf 783720904101576748) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166964745) (lf 1008900885806055468) (lf 48933166964745) (lf 48933166964745)) (node (lf 827427) (lf 1098992668690514000) (lf 827427) (lf 827427))) (node (node (lf 47832446984211) (lf 3195173) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607889) (lf 6420178585559972954128) (lf 132504104607889) (lf 132504104607889)) (node (lf 1071978771065127054) (lf 9371954890327439704108) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175145191) (lf 7305703363693911605260) (lf 16175145191) (lf 16175145191))) (node (node (lf 105014031999119) (lf 3424597) (lf 105014031999119) (lf 105014031999119)) (node (lf 7010591510958326464662) (lf 9371864802941729341456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 9371954901322555981888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926084202577) (lf 9445669811227397324848) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 1155085) (lf 16577896681) (lf 1155085) (lf 1155085)) (node (lf 128105521225897) (lf 711652308504789016) (lf 128105521225897) (lf 128105521225897)) (node (lf 17114325167) (lf 8264916051025648255006) (lf 17114325167) (lf 17114325167)) (node (lf 761933) (lf 747687708499165220) (lf 761933) (lf 761933))) (node (node (lf 97316511015053) (lf 2105569) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015240155279) (lf 1008905283517022260) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638143177) (lf 1080963977402253366) (lf 15638143177) (lf 15638143177)) (node (lf 1990819) (lf 1153052356893474926) (lf 1990819) (lf 1990819))) (node (node (lf 118208171532435) (lf 3440943) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 1080956279210246160) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 9371810776238875213870) (lf 14027432137) (lf 14027432137)) (node (lf 16040943787) (lf 9076861011850404134926) (lf 16040943787) (lf 16040943787))) (node (node (lf 6510092319) (lf 3490139) (lf 6510092319) (lf 6510092319)) (node (lf 12416639157) (lf 7526983234382605828120) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 85221546491912) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363565) (lf 9076861042636729712710) (lf 141303419363565) (lf 141303419363565)))))))
set_option maxRecDepth 524288 in
private def p38604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ecc7db91af80be46b63a691ab89e2134a8d4c19d00d5469e1de918aa34b3a1c8d284b909663c7c013803b006e14240218f831eb219c40cb80ed0a6a01947dd892f0fce1c144d98a1b0ea94696381871f0e363efc7dd87e70eaa20a45098a43146220ea8d1c02d00523d628c2c4a3098605948c289c2989b06942ec8c4ca3431cd42ee84c2a33f45cc0238a1900d60f9e501892c87cb0f9421983e6a33b01240ed81648063085c018518b8432462a8cdc219076e093c883875aa33325ac8cbca371275465637b91938bea134a8c8c0150022061a8c7c0110311463610c824d222201aa8c5c72d009e093a8c4c219022a06641da824f02ce461e4b69185944a250a1d7c58f21b90eae1d7842d0755460e35184c70c05415e02f9056a30305d43538606a2ff16348bec69d0da128d63758859141e290c51a505f8d521f0c46b418f88fe417a0c5c18f0036062a8bdc5090ab145e608c8142a2ef1a0431d86cca2eb240c3684977945e25da8b9c72b0eb145c643e8fc2a2df0a34177516d8e4609128b5c5c30ce145a63a391678eee1f428b2c077013d032e0658024a2c711e423e826aa2c311dc1ef515f8dfe00928aec6ed0dde1f42814c2ef116240a28a8c9b3143525d68a88974a2b71d644888a109f971cac3968fca844f085c01782a9044d45662399142a2af01dc06a51558d4619c28a9c077004945465228a4aa08f07348238670a29f08748a6c74b04d5452e20d849e83cf1aac0f351438412450a36ac34d09391b4e36a865d0da5452652989b1885226ec4d85147878245165268999947e26628a1c20103de30120f4c47d03d1450620d8496a18b0824862513f8d421b3289ec207040207bc5fd513b80ee028289cc1d1014144de2d28834872f0e5c0a15135843e0a44012513391aa1f42898d12321fe01b2897c047220544b61db824ea25711c424b5129808e00b48815127924a244648889bd2245449639c912389461302890c03b0ba543d619d90f4a23f19a42ac511d86e610fa88dc431087a0b2a88cc03b0289445e10e87470e01445610c819d077a0194889c24f222340ac49245ed824217b42d6510f8aaa19c2886c06912bf257c5218926931328dc4c4510b8eae44261269107a05628424ebca0313ad4416520898493a743ac4e9510389461304880c06921ff26f487eca41124943ee0f98b5a93bf28fc4ef50f9979607c45b750f78e0220bc33850f5867a0ce45bc90f383e22d6a878c03b097143be5f581ef19a143b622e848ca1d729044de50e9842e089a873c0eb01f203dc7b04f81834e06740d88f80a1cb2d040f88b4aa1c7076c5ad50e180ae437e02f8558a1bb1a7436650db905a19c2018c3870e1200c411450d987ea259c520899ea1af214c46050d582320512054c6ad09022372052c0a5002602a2818c4792061434e42788430e0143460e681e6a19f11d434f88fb11b61d0c22886852193230c3bb814c8a4b1a7c864451f8a3e194429250cd8cea186c36050cb8d12212446250c991f6431e23a88dca18b08041038c44a1871a2c46144a18a1e1aa43e388dd086a1e020a6c8c1118620ac38c8700828f051c00a814c893f1284215849ea18300ec25a4915801e245448950bf90c6236c3328834a17b407c50250558676415285dc47f11bd42e638a84b2a16f1c5c1388770a16b08741e6827704d142ce037862713e624aa858c7dd215f1c9c3ad50ad8e12089a855c21d04e60f3413450a98b46052a853c5f309a542962e085cd0ce1428e10e874104ea099a850c7270fb21d6a48bc99f1346244448b8a33142e427e42f86db0eb142761bd843ea1371cfc269509986e60f8284bc03b0291425601d90938ba20522848d0711341423e1c58fbea11b115422b8244a1032904508400b8016000484083f4a1170a6c1b3508982320632843ca251345421610d803d0049420e25d857f0971420609a9077134141fe2d78626a0fb1c6c29a84b2a0f71c6c29a84baa0f31a1c3385077948624f2510ca41144141d672b8670a0e71c8c01e84b6a05f206481750719486257a837c5d50c4d41b61f68c0aa0d717d427a84d280fb074403e42f585f20bd421f49f3944a27ca834c5450a860c52833c26b0e8e1d2c46f5065843a09aa831c119030d41860698314827b04e409e802483d31aac0e680d303d1417e35487cf11b9417610e874d04d524de51b8936a0b7114424e50598c92072a49fca25127d287e51b8a1ea0af1d3413449ed948a25d24f4ca0b13d9247648e89e8933b27b4505899c948f106c3b788ac945b1fdc5238a491451247e48f8a2ca0ab113c24b50538832125a828c40f2039413e10f8221087d413614782d0a07f40fc5eb83291aa1412e22b87a3118940de22d9036929729144a550498456114c16550478242079a4c7ca45131d29ae5358024a08b16842db50438b42178a820c373051e114c21f503f86560cbc5c5503d8b5a19c281dc20703e22d9281cc203040e2d3281bc36f078140d620381c8a06704fc0e55031839a05cc0f3502f84fe0da2816c71f097140ae52089669373294c2468923924626e2506c911141a1baa814c8d1149e2606517898092f729244bd502782320092812c1cd03d1408e2d185d2a04329444abca0b12ad407e5248a46a03b113424b501b88a60b3280cca47149226d2490c92112a1405e3c0843d0ce1) (ReplayFast.packedGroup 6 0x140b3460b9f72182c38891eb10763edc8788fb111323efc9138fad008a485449789b313ea06cc9125227911a3f0439f821d216a09dc7cf8269034a176c2058c13098e3042878c83b1f6e1c440db806d125e24b44d98a0313ea25bc8788fad043201149128fbf10fe48647e052258e7e488e279906f89a6484c83750f190763edc0db806d125e26cc4fa873f0e22087487882690ede134c2ea86270c52484c7df88910d7a3f0a909c5af2425487690e83f6a1e320ec7db81b700da24b450189a50e7e1c441d883f721e24874910c4f30ee1487e2448fc2a43b09d42428faea42308740db806d125a280c4c5873f0e222214908914d1f8609a416b82750ede3ebc269848710ca0cd438087e10eee3ef290dcfbd0aa63de290cc737225947f63bb87a480db01b4000806ea3f30f3c13451eb9f723ecc02391eb1f5a47f47db91c7111a47e2904c5d50bb23e7c8fbc1b9211147ae7d9860b1f7208743a091eb1f62228c85a8277111a3edc7cf82691f8218240d285dd23dd47ae3a0821d1f66011c38892091f6e06dc036892f125a26cc50189c71316479c7e0888510fe3f0c8f5826904d609d43b5876f05ae3ebc2438331066a0a6c3f08fbd0eee1e9434588c108a247da904cfb32402222c90451eba3ce3f0425191eaa42f12141fb50f1901e204c7e184871f5d218639c912e8dc748047db460b9f72182c41d8fb710c23eb402286e31f6248544938a431462223444c8fc11f7e20a441c85af0b6243c47c152158e7e3a1c0368069034a06bc01391a31f3e3e0c2798715097212dc26985a30b9e14ac2ff86708dc7011441d8fb70e7e06dc0368927125a290c5018a3112de26943719203876a0edc7cf8fc10c02480a371c219049e0fd437187371f8221fc7df838b10723e0c2d790f189e61c5487850b38c023e7a430c83b1f6e1cfc10e88611f6242d413b8f9f04d2010c0d283b1079e01b47e0892f0bb626cc4fa8a3d0c52217444f840b080a3f0c4738c0e90c308747dd883b1f6e1cfc0db886120ae417413a82d71f5e1d9c3b784d30baa42cc000802700da24bc25c89b30b5e27d431350b3836e01bc859892d0b5e280c4c592051f8622447df92138b6243c47c14c518a1e1e02430c83b1f6e06dc39f88611f3e13cc269817b18222d3413a876b1f5e31443eb8fbd0aa6043a430c3b110763edc0db804300da24bc49689251366280c52089f5134a25041fb92111f82176c31481ff02d1217643086e310b9484639f8873240713cc269483b8e7e13e426985f50be63e7c7e08043240624bc49689251366280c5208a3d12de250441d8fad04321cdc1de824e90771cfc27c84d30be63f042fa8f9f043a20ec1d883b920ae09dc7d8483b9076228c7d8483b8e7e13e426985f51f3e010c2f98fc10baa068c0b4883b10be1cbc7de8553241f076c7bc483b9052225c7df460b9f763ee47d9883b0c154836900912ea41700ec8ff52099f821cd4897520784321ce412751e98e8242d241dc047240201a44968a03131624bc4d98a3d138e249c5218a31094647f47d6874111163f0439a91a11f3e42d47d892070762227444b8fc31f7e20a442d8839107623242d7837f07163ef47c191e5023206ec7d78149090e1fa401991e9066d481e8fe8fad0e82011c9008069125e26cc4e384a311163f048d08f9f216a3ec410e826904d609d416b8faf008e4804034892d1406262c902889d1f8548163f48487066947f602391fd2403009c0159200a40701b40348197004e48067c185c90e2a47fe27f84b8a22708640d183b5222601b28fed1f300d147d616e824ca3d70f748f58f9e8c173eec7d98fb70c163eb402381b323e9471e7d98fb7008e3f048f389bd148224948e351fb938a475412651f99f6206dc8fa51f79f863edc36986bd091237128fac06d23e724bc8f8c9b3138e4492305cfb71f6608743a0860b04ee42d41348f9f079e17640d2860923df102c609460b8e8208747db8fb3008e3ec40db806d125e24b44d98a03138e262c8f38fc123de3e7c1ee826904d609d416b8faf090a182c19a810f0fae0c2c7de51ef9f663edc8f6c4a323d7176425f51e9854a3d628f3c4a30e6a175c261460b8e8208741ee82690c1622143b58fc30fd22f5a8f2c2fd2145456e17e82669f973f2c78f80e109c23de402c8fb29f973c7c01f80e11ef2015c02c8fcb22b63eca8f1c4810d5a43428f0ca190eb1477e1da838b21b2462a8d8c011236147762e384b8a3b71cb41da918b220e47328ecc5c90289475e15b843e8b97172c1cf8148a30f08640cf83b502c6461c12751d5940625ba8e4c9c523921d4a8e9c6fb0fa1473e00880190e0a473a8e8d1cd239f3eec051c2c50a72028a8e6c7050eb1472e02d8fad00ba3ecc39c8f1f09be01547bc803f0366038489851c9940628628e3c1b300d9471606b802b1f0604648d180271d0e03dc0708faf1ef201dc0128221043e470c21f81df05fe455a8e1c2c322c9470616f824ca37f086439686ea8c171dbc28146098c12199430551bd8c5e46ee2d18606a37320ac8d9c71f0e011ba651991b31f7e1ba426a84e91f6e46c62e3902c8dd3010c51991b31f7e26f44a087292362217c36d86e90eb2468450c8fb3140624b438f91b5034a065c7db8f83236f13c42e484b8a36b010c0b3800500d546ce394882910be46c62ea85dd0bb6)) (q (ReplayFast.packedGroup 6 0xb740369111049506860d0893a85ef3ee430582f71f663c7c451889f111a3edc7e18fc107b6175c4de8a4113e241ba8e3c1af0b62189a8cec21923e91cd607b806c85ef3ec47d9803f1e3e1cd47db82f71f5a20ec7cf91cb1f6d20ee2ec920285ef3ec478f8fb30e6a00fc02d80571f3e3de40708fb31f6e176478f81b710763f044428fc305ee00148ce86bd128e489431442f78bb206dc033892f136627d417b47359f6200fc39a805b1f5a48040d88a3a8e6b3ec4251803f1f3e222c44b8fc11f7e1cd42ee83b9234220a48e352598e22495e3bb87fd0f4912fe25184bea407128c90152559f3e3de40ed8e871f5e043c2428b5b16f211cc0f1483b877220ea929c3b5240d182e3058f1ea3e3014c8f89206a46f087482b5235a33202d2918c737243220a442f923112e148b643983e4a44f3e0c7d88fbf07560e2c5a451f1a3e225c2901c739076a480a912c9b313e9480e91b84c298633e0c7d88fbf07560e2c618493b809a128c2ec81db098646144e0800d146e24ec05851f3816a465c4e046038cd6199c3015105a2ae3de24dfc24d066a1bae88289668dc729044a0460b9f723a1c30586e30e0626fc39f86eb249e3ec445188991f6e3efc0d791f31f063d6401d84f30972036426985cf0b863de4351854b0ce147ce385921d1f751bae4df873f0dc61c0c8f988991f7e1c2c7dd84f3243a3d640768faf04fe1baa8f9cfb1137e491c39f86e30dbe1b5c07080f71ef23ebc91a923f1f5a01ac4968a0312de480c12751bb876a093a4dfc9bf23763ec44519226a37706c44dfcfb3008e48b47db91bb113e22347e189bf1f8146ee7d991bb1eb2468c91251bb9f6248b47db8fb3008e1b8c8f98f9f01ee47148dd51f38e061b7436b85d923e6130c7e089bd10fe29047df89f10e16189c7dd85af006e490629c84baa45b3ecc37187032402225c7df870b1f7613fc90a8f59244b03b48ddd1bb1f5d485601b9214a3e71b7436d86d70bba46841dc91c7938a48b442f51bb808e01ac8e3892f1f5a26cc4e391baa38f011c51dd1f300d526fe8f385d7137a29044f882f68ee714242ae46eb90261dc2371c6e3246a471c7d888a3113e223444c8fb71f863f047df88290dd63ecc0d9924700d624bc4d989f524491bae25191e70bae1cd44df89c51486280c507896f1476216446388c91f7a1cec8f288091f5a086412686eb05ae1dcc3e85235808a01049208faca38f471c7d99247249e01ac4968a0312de494c7e09219246a3eb290cc2192431494e49789b313ea222c43f8fb71f7e489638a9224a38f4954371804724a63f0491a8fad076e481c4b88967136629044e3892507b6471c7db525391163edc0db92530e7a011c10e826907620f748dd8f9f137a270c2ec8a41144a24944a191b4a4ab1b8c3b3876f0ec609d47d68219008a49547d9924f09a642cc923806b125e24b44d98a0313ea25bc12787371f82222c43f8fb7244a3efa923d247234542ce1db83b521663f0292ac6e304ea494e7d6804523e644944e28a0312de481c1db83b51f823e7c4458fb7036e49468e2806aa49f068c0db8f9f248a3eda0f3c1e722ad49367c1924b822a059a924c0eb1eb1491639f9244a48f1cfc743802700563e0c38a84f3096e12e429b852b09a6170c8aa524589f2464a921c715006e13cc25b84b90a6e00942d38670a4833de491fc2fb214548f62d58606a4771be4012523989460ef48d09237a40e47544e252358dc6428c17d80e11ef14876388803709e6485629c84b6a42314dc2958670a38f48040d8806aa14f1cf427c90a6a37747947de912d8e62448a371c0f71f5d182e7dc86e30c1541be0d982f78d7a18a215cc2f7057201ec14c4c4b8d0a0eba371c6df0db61b5c8968fbb24223f046258fad008a1b8c7d888a3113e3edc8e38fc30e7e4854497892d1366280c2798a3d12de134c12685d505ae216446388c91f7a1ff48b346e3808a0edc1278967148224940368069036e1b8a625d2110e0641bc7d88277189541be3a0821d242244b47dd83eb23763ecc91a8fb7036e01b4497892d1366280c4fa8a3d134a262c83787690ed6134c608826902f60722837c7411f821c0c8378faf04ea4882837c741043a1c0c36d86d7243a0ec4134826b0ede0b5c269906f0baa3efc314885911223f0c24388e3066948763a08703243a488291ace8709f2134c35185e90c5a42e483e92238a5219c28ddd2111f8246ec7db81b707b643fc03652118e061cf4445888d10fe3edc7d88fbf036e01b449789b313ea48449118fb2a423222c7db888d1f6206dc03686d7225a3eec9088fad008a449a908c88b1f6e22347d881b700da24bc4d989c724223ecc0239122a467218c380512d8dbe1b6c36b870b1f7e225c43f889911223edc7e08fb11f8606dc036892f125a26cc50189c7147a25bc4c583db1f6613cc9198fad008a44b2919c21d0e82134c2ea885f0762417413482d704ea48147d743db808e479a1eac3d507b610fa906c6d7225d46ee36b920c989722647df88a31f6e3f0410e874104d242d41d8840b1f3e069441d8fb309e6134c90986a32376312a41dc1a50e6a20ea918c9b3147948be5218a0f0dd548b65018a3aa4570874134522998a21c02913c1b31f6d20ee02384a30bb2130c4de89c3148228944928943107547ae0d38f82a1e306747cf483b80ce) (q (ReplayFast.packedGroup 6 0x1cdc44f8fc30ed609fc20f841b1f5e30b4032892f136627d451e862510b2239c4718c46a16b09447dc88991f7e22347e0882910721cdc4518fb70432013c2ed83bd10be28e4512896d049d066e08a819b02cd33de8888064985b3ee438a855f02d213547438c2c986701749224c2d81c603b47bc8f590a9600dc3388c198a6e12da518c5510ce1288e02e860109a520e67d68f1f04a23ee42af873f00be087413b8269079e05a426a84d30d4642d47cf82671146227c20584051f6e181c7e1818f034a197c60c8c0f0d96239c60a45f7809e46222e1c2df2435003600680b484a309447d68fb10abe05a426a8fb91e3e0114511801100ba3e7c1da81a30b863f0439b85f71f6e176c41c91891f7e3e0c38a85fd8ba212e22fbc0452432259c520899f07ee227490f45c3944600740088fb90abe1cfc0b484d51d0e1c5425c84b70d0e170c2fb85fd10ca19c428587008b87157c51180111f723c7c0b4888b1f6e1c5426a84b9096e1a1c43f8fbf110a3f0c7d8805d1f3e068c1288fad076a3a1c2848a310a9e1b2c33885c31f060eac0e3838b186a185c6194a31808a08647de8733049e259c520899f09120fda511cf1f04a23eb47d88fb90abe1cfc0b484d51d0e134c92785d521661a8c5118fbf10723f0485386010bee21cc38a893d1f060eac0e3838b185924f601d84b9096e173c49e4a239f6209447d6855f1f721cfc0b484d509a642cc2ea8f1f248e493c022889711221c4c43f8fb71f863f0490c897112ce26cc52089f5147a24944cf885d00ca0fdc46488e71f7a18942a985af1ef212e406c80371eb120e6022923084a344847db855f1f721cfc0b484d500be134c2ea821d1f623c7c92792470e2a09447df921314463f044148cf723ca154c2a48faf1ef201040718065124e24bc4928a43136629045188a3d127247d405a82d704d60ec442f86d7107147d62af816909aa3ee439f805f09a61a8c10e8e8700e201cc9014cf794463f0478f82511f7244840b487150abe135439f805f09a61a8c7d8920507723e7c2fc8cf71f72157c7d891211e3e09445119205076248dc13a8faf0e7e05a426a805f09a63f041dc8f9f0bf21a8c10e826b0ed63ef47db87151f7e484c9278e870a960334064867124863d64076922720fa47d45f152279e3e3ebc7ac80ed0b9e072c91352059f823ef43978fbf10523ee40b487150abe017c927873f09aa134c2ea885f147a26cc4a392050b4617e425c8f9f0076010c92652059f823ef4397855f1f721cfc0b484d500be134c2ea8fbf1052217c5198a41133e1c543518cf71f72157c02f924f247e485c7d74a239f7244840b48f1f0e2a157c02f8fb1249e135439f84d30d4608747438601110a17dc43288731f861c0491b826b0a1e0a5c3b582750f92157433887811f5e3ef4064921d20fa1f847ac85cf01da071c5ab42519f7205a438a855f00be491c7d8924f09aa1cfc26986a3043a3a1c448887f1f863f0451191e50aa615247d78f790082038c128806507620ee4496826b1f3e280c16b87c90bf2262c88b8671240a20fc83e8fba94473ee443f8fc111223f0c0b487150abe017c7d884d50e7e134c3518fbd11ae232451183b1246e1dac13a8faf090e1f8424f8de0a407490c7ac4a2391921cbc7dc855f00be493c39f816909aa134c2ea885d147228cc5128a411446267c9008faf04ea428c3b882d70fa61ed2900c48707ed44867dc8fb1113a225c78f8fb90abe017c8538fc1248a3e7c1dc8fbf10523f0c39f816909aa134c2ea924f008609447de872f10be28f44d989a7128e4932128cfb90abe017c923924f23ca154c7d78f79090e038c1284cf78aba198428484b7224242e2128c06504a20fda2afcf1f0abe00fc0088fb302d213547dc84df1f6e228c44588970e2a269c25c8fb11f823efc7c183ab0c8218b40d6838b143a30cc7d685dd00b63e7a50ec1ad071633da4d0ca431439157e7d981691f72157c45189a08abf3ecc0b4855f13433edc26f8f1e927b1424338455f9f663ee4445889d112e24f478f455b8ab6199c2af493d9f7e3f0c7e08fb102d213547dc804724021c544d38f83075606b41c5893d1f5e33dc4d08fac99ef0edc86c921893433f0c7e08fb923ca428c13a8fbd05f2232446c8cf6927b06b424383f91342268c5218a25127a25b4495921900ca3eb407180ed043a3de49018f58a4b702d4912ca411271482e3758332937f08644df49a78e2a269a901c03700ee12e401285af0b8e044c8478134a3eb1f5c7dd506f83b602da618c00d02c527c62428334934f1724905460b9492269c214425184a2268a17bc94304a3289449541699f72182c01f82f700be017402c8fad1f3e3c7c7bc821913e2228c44688991f6e3f047df81a5077a1cdc2ed882910be28e451e8a25136625b4495894704a2059c0b48005015a019a4f8c05f1f5a086402c8f791e3e01747cf803f1f62068c1da89f10496259c520892501c201b24f8c05d00be3eb478f8fb1007e01647bc8f9f034641bc4f887371f8221fc61883b512763ebc3998fbd10121cfc00e82d723ea21b443184cb0e7e33ec3e387670e0147d60088e870fa21bbc28784cb0a9e475625b84b90d0e45aa618cfbf1e3e3e7c7d881a31f06071c1d5838b18621dbc605506fa402222c0358fc1125a475490c49f181c2444a49dc21901c6) (ReplayFast.packedGroup 6 0x8747dc508fa1e205a427481a507aa09467d685c304a2259a2e1c1690e5a08641268a350b850f5610e9057079e3f042ed91ee80df03340a481691e3e02dc274831b0ea20a0c02f908f1f3e0f341ea89b3125e47dc7c1802b035e03dc03750bb805606bc03543d587aa05a2847c16909d2069439a892f13660f5650d83d521133f0439486e98eb21d6c38387ef1f7e130644a8fc287ab286c0b4888311123efc7e187070fde1d72066c14902d23c7c05b84e906361d447d88289036e130401d83d51f3e017408c86e9008a01047d68f79043a1d3413380cd00491ba608c805d02d21ba47e0872921123eb41db919b12761f7490d5089807608743a68267004a0b5c03880cd0e6a3de449280e324b51ba602e91211f5a1ba467fd25100d91ba60b4892f125a26cc5018a1b12de42c451a921a87ab00ec0db816909d233fc7d6821d20ae0f541d88fc10e6a43f43744cff808605a427488b98e5a03dc88943d58e9205a4743821d20ae017c13383b10e6a24bc49689b31406286c4d290b1116e48047de86d71f860c0c3ae83d50fce22e47dd48b782d242c43ac8fbd0e0e1f248dc8fbe898305a43a880b71e3e3ec40db831b051205242748f830982017445b804500823eb47bc821d20ae1d34133830b07623ef48588a17144a268c90b48b780ba00ac0b48e8700d624bc49689b31406286c4b789a521623ef43a285531ef228d47d6821d20ae099c1d883d907a60c0c90083f5087e3f0c1c588b71f7d130678f8f83005605a43a880b70c1e3ec40db831b051205242748f9f038e010c5408c1300d6176c497892d1f8226cc5018a1b12de269485891ab1f7a154c7bc80e309823eb4396911289831d2482b826707621f241fa91b9211d05260b48f1f016e13a4307831b0ea23ecc28184a30e56011c0a48cff050613040b484e91a1e175c7e085d91f3e0f448e5920899ff011c0b4872b094613a467f84c19f0606bc2604cff82d213a467f8c4d1f3e016c1e6908899ff011c0b4872b094613a40c981b90abe3e7c568c5d90985052678f8fb3008e05a439580b70c1e1d4428184e906363ec414481b71a1e17642eb8f9f1f8205247c1802b233e01ac383892f1f7e26cc43e8a1b2175052678f8169016e13a4568831b023203dc5bd810f022201540199152816f3c7c0b48fb7016e052467f88a1111e226c8788fc31f823efc3f787290e0e20a43aa8a111482259c51991ab222a13c426985d50bea217c7cf83b1077a48dc7d651158e9a1d147d68fbd212f08648e04cff82923edc05b8f1f02d23ec467f85d50c6a17bc2f985f50bd218e43168fc11f3e1ca402181a307722a04606922d00be1d341338477234a0f8c1bf8379212e3e0c08a838b02ce3efc4a2889314063f0c4d2920099ff3ec478f81b11f6205247db80b71e3e44547c184f11f6246248ef8cff23f3017426951df82d20c6c3a887490e9a1d147e08fad1f7a011450e87dd1f7e47e460b51899f6205a4324918919ff3ec40b4831b0ea23e7c8a884d30e921d343a28fc107ca3eb47de83b923be1f747df8cff23f3224c41151f58e8a134a88ac1491f6e44542788e870b9200ec86084b90c961bc4376903d8d06134c00d85090d3a40f288ac1491f6e02dc78f831b0c8219240dd8f9f008603dc88a9255004e016426986ed0971445607b8065125a280c4b791ab09a61c943a4874d1f8244547d651ab82d2017c02c8fad146a3de28c4c05d09a61c943a6874501ee12147d68fbd008a0b7c3ee89bea2a305a402f91b11f5a477c7df50f1808a43c410e8faca24308741ee9056a1e301140218fad1f3e3ee61e69056946b1cb48ce4155806600920a4cfb71e3e05a47d984e1008e28d444d8fbf12722864501892d185a011c251888f1f8205a4270889b1f7e24e45088a41137a46847cf872b0986175450c8a03125a05544b381190b9200ec0a483ff1f7206347d68055233a3de285dc75b0fde3f0a51acf1f1f6206c451a50b591263f0a51acf1f146a3eca49cc70722e50c1e3a591f882ab064c0b484e10e6902de78f816906361d4414182891142223c44d8409083e3f0c7e08fbf0fde1ca438388290eaa284450c8a41140624e44de8a33125a3ee47d9805f0e9a417416b830709aa134c2ea85f510b2217c7cf88c900863ef42a98f7901c602dc05a815500060192183c05f20ba1d340b48fc10e521c1c7e187ef0eaa2864501892d060e46ac2fa90f0860f05a47e187ef1f820c6c3a8806d01c63de4183830b1f7a236441188c918c53ee60b487290946138402384c3234217547cf805b031a0464616cf830056069c0354adba1fa24e251ac04702d2138439584a30983157c2604839925e45443ab470ba2a224ba312c7cf2175157e0b484e1137a094652089250e6905a678f82511f7222342af816909aa1cfc85a8f9f00ba227c38a86250ee2417c26985d511323efc7e0882910721cdc7e18219185a3ebc40488131f7a3eec3ba88c90e162b6c51a4c2d9f7209444518fb71d0e05a426a855f0e7e42d47cf805d09a617e43518715127a3e0c0d79247107201142ea88991f7e22347e088290e6e227c7e18c2d00ca24bc49689b3140628f44b78859233a232490d46259f7209444518fb71d0e05a426a855f0e7e42d47cf805d09a617e43518715127a3e0c0d788991f7e484c9238839008a17544468fc11052)))) (q (q (ReplayFast.packedGroup 6 0x1764687483b89462b42005c2511f6e3c7c0b487511f6206dc41d8d8100ba002c7d682850e5a011467f8fc10e92216a67fcf1f008a05a439682511f6e06dc0378faf24320edc8cd897112ce1f4c4d98a41143624944cf91cd00d601b41fb8fbb2346035c8b5485b90b62864501892d19fd216e7db81690eb2245c3838fbf10fa3f0c36986bd15a9002e41d8d8100ba09447db8f1f1f6206dc0b4821d220a3f04394885b00823de42a98fbd00163e0c08c803b004a46bc03b8a191eb2268e50180eb125a01b2005cd8110761d3402e821d00de3ebc78f885b00823de417d826b0762154c7de854b0aa205a48828fc10e5209447db8fb1036e3a1c00591af142e28645128a03134624b41fa806d071603ac7df8f590e3e45c401b91b58a6e12ea8d7c1690eb2473485087071f763f0c4598fbe80173a1c2d7800b071642947df485b84a236047db8f1f1f6206dc45c8169220a3f04394883b1b0201743a6806f1f5e24bc4d98a1b147a1d648e6875b0db61c1c7dd87d31f7e216c7de90a1234b22cc7e1485b843a0bf43bb826b0fa20ec4463885aa2e3436c3389153824216b2882c16904a220ec6c0805d0e9a08747db8f1f1f6206dc0378faf07ba454c17d8fbd1ef21c9c020910519fd36061288fb71e3e3ec40db816900de3ebc3a88f9f0086170c7e08d811f5a0a143969113076a1dec8ed80d712e2259c7dd89b31482286c492899f0eb601ac1fb87d3234645ae24182c506d5170e2ed85c29b03094441d805f0e9a3c7c7cf80431f6e3ec40db8d8100d601b484fd1a301ae08740378faf1e3e3a1c0708f7905f6455c8b181e69b0305a4128883b00be1d3410e8fb71e3e3ec40db806f1f5e3a1c497892d1366280c50d89a5213e441436b87270eba3ef43e982fd0a9e15248a683b11b020fd43e8837f0eee3eec3f28fc310fa3efc1c58f83185a051a890c11d0ce1441649789b31436245a84fc251039136060b4887711aa1f1c7e191170fca1c6c7dd4c2d8b9e45aa48bc1690eb247343838fbb1f7e46e43bb8fbd214245c241dc2511f6e3c7c7d881b71f66011c41d8f9f0abe22e6035806d238a038402a8f7890773c7c7d9804704a205a43a885031f6e06dc0378faf107617647d688b91b020bec84f425180de3ebc78f816904a2245c2ea85f30bea3f047cf85c31f6243c406689b3125e251c61650f187620ef47d68273246d30b60ce91b48b870ee40d180cd1366170a066c7290199245e128806f1f5e3c7c8828917008a43c41398fac922f44141288f1f02d246bc7cf91a5122e3f043948c2d00ba05a48fb83b1079a3eb410c91bb049d245e8d28251235e3e7c02e91051e3e1d241e89121122d469612891af1f3e017488281bd02d224bc49691a51366280c7d68a1b12de0864396824f0762063400a875909e21c0c38391dd1f7d46be882816923823eb439691af1f82469c8ddc9711366286c3ac870711363efa8d7cf1f235e09443a491baa3833c7c8d782510e9a46ee0ce8916a35f44140b4892d140625bc8d28fad234e223c7e051a5a35e0942882c2511e3e46940b48fb123763f043948251220a1d343a28fad1f7a48648cd87d912e23f0c4d98a1b0eb21c1c4498fbea37701bc7d78f1f2376011402180411f5a3e7c7bc82fb07b946ee1288749220b441478f81b1122f09440378faf1e3e05a4036806b01ae468c278891709a544161288f1f220a469601f804523754416128892d140625bc882805d234a3f0490c91bb89e23eb48d5c74d09a546963a484f11445461610c824ea20b24b4501896f04a205a47cf877b235e3eb23bdc2190e5a46ea15cc77b057122e616b81690e56128c78f8047098626f4520892500da01ac06b80052346461445bd08903b202b488242519f6622dc78f804704a227145018a1911723d648d1918981d601a2128cf1f008e094245cc16912723efc2e38037117122de45b8fb2a2a70bf41ee5121a3ee47aa88ac219225a0ba48fd509f85fa156a847c0d900d10f7602d821d07ba4532844c0d700de3ebc0b48917a39e3f2a45cc1690e5645cc8e6870324823eea45bcf1f008e157e49789b3138e09460b480b78e56448a037cf1f016e06cc037419b8e5a086412789711366033650d8a3d213d01be78f80b700de066c2af816909d217540668fb321e2094417bc16909d2087482b8fb907620bdc7cf89b3034a170e49789472369157e0cd8f1f016e01bc2ea80cd1f6605a418d87510506157c7cf86010366170a374c03b0049170e0b48fc10e5213a42e189b3125e1cd22e1c16914361ba22afc16909d2069439a816909d224bc4d98a1b211217540668fb300be05a4274892f13660bdc82e8a1b0e9a087445b86d70eba1fbc4448fc285ef28f450d816907620f3c7e08729213d066e78f80b700de17540668fb302d213a418d87511f620a240db819b1f3e18047e082f7246e3eb4859855e85ef05a42ea80cd1f663ec40cd8f9f0c023f0439481b709d20ec417b455f8e520bde48b9216833705a42748043033622e47d6419b836e17540668fb302d213a410e90570e6a0ec40db892d1406269490b4149808642ec17b819a819b05a427484a30e56011c26181b30abd01be0b48f1f016e13a40a480cd00de43c48478f9f1f723eb439685c312e2259c4d98a411436249485d8f830372046487ec7590e0e3efc1cf90949f73) (q (ReplayFast.packedGroup 6 0x1c2748fb709c23ecc0378faf1d0e3e7c08a8197014617542f785f30bd23f048788167128628944b6892b231601947d6821d04e6017c3a6905704ce0f1417d82fd024a3de42ae80d90a223d640a4c0370049028e00281691e3e001c2748fb709c23ecc26a888f1f8205248d8805f1f7e3eb438380a3234d05260378faf02d23c7c00384e11f66001426a84e91f6e223c7e090f10e52134c376874d0e8a3eb47de8219234e25a44b8896712da290c4d98a41144a244c50d8a27124a250c032816301ae07640a487550db21b743d8800f05ae0ba403880d51ef105260b48f1f09aa1f547dd92152491028e4b38a41124a3f2c03240059e3e05a400384e91f6e13847d984d50146172401d84b90dda00147cf80cd8bea47e2002cf1f02d2001c2748fb70146172426a803b09721c7c7df84e11f663ec40d180050baa17cc7e08729077220a442f8a33147a29044d9899f128e0fd40b3837f0226052a002cf1f1f62068c0b4800709d23edc05185c909aa00ec25c86ed0e0613847d984d300b2017c7e58f791f5a1cb43bd8967148224940ed8065000a461a051c00709aa3c7c0b484e11f6613a47db8fb11d0e3e0c01581ad014617d402e84d30dda1d243a68fc11f5a486450e89671f7e29042e38925097212cc03280370a121a2c7ac917101b215447bc40a39f623c7c7c181ad000e05a42708fb309d23edc7cf8115014617542f98fc10e520ee40b38943128e251451289b31406285c51e89a510ba217c1fb86db10521d547df88e52169028e00384d502d23c7c2708fb31f623e0c0d684e91f6e3e7c8a8875109a61d243a68fc107ca0a141dc81c11819002e52289dc800f3c7c0668fad008a05a40668fad0e5a028c00382511f6e3c7c1358f8300163e7c2fc85ff03362864501892d036622e2005cf1f04a23edc00580cd1f5a05a4396806f1f5e06940b287590eb6473438187070fa63eec7df82c523460524035416582d23c7c1288fb7000e03347d6872d034a08642ea8a1114322904501894112ce24b4126806b00da0b5c00291a301ae22dc0b2426b9e3e09447db80070016028c0668fad02d21cb42ea81af217624bc4d989f5143628f48e386290eb21d6c7df86db04d63e7c3008fc110b2238c260426b9e3e09447db8007001603347d68169217624bc4d985d513ea471c7df8149925a280c4b791a711063f02066c0a30016001c2ea82511f6e01bc7d78f1f04e60bda051c0070baa09447db8f1f02d21d447d9850309461cac02384c3138a26f45018a411432249449c90bb1f7e3e0c8b98703007617f2005c0070baa09447db806f1f5e3c7c0b48fb1036e002c051803f008a010c0208fad1f3e3de410e874d0c020bec7e0826b0762061406689b3125e01b406b80eb22ae3d62051cfb1001609447db8f1f036e05a400380a3029217e430085ff1f821ca40cd8a19140624b445c419b807605a47438759239a1c0c3838fbb1f7e174425d907b244505267d8800b02d209447db80071e3e1d447cf85c31f820524266805f1f5a0a14859887319f50526003816904a23edc7d8800b1e3e3e7c2e18fc102921d240378faf0336245c393872d1f7a3eb417e887304d5066e00581691e3e09447db8f9f0b863f043a481b7142228645208a0312ce24b43bd806b00da427c7d641499f6205a43a8821d1f5a0a1485988731599028e7d8800b04a23edc78f81b702d2001c2ea8f83217624bc4d989f5143628f48e386291f7e028c3008fc10e521d648e6875b0db63eec42c88e32349028e00385d504a23edc78f8fb1036e05a47c190bb124a29044a0892d140625bc005806f1f5e3e7c2e1877b029204547e08fad0762059410e805f229a0bec907400b84a23edc78f81b702d2001c2ea87511f66140c251872b008e130c4e289bd1406290450c89250eb2473403587031f7648548d1400780de3ebc78f81690016001c0518fc10e52066c0dc811907aa01740f391f71f5a0ec410c8045049e25c44d98a1b21f90f560cd816901463f043948007001609447db8f1f0ea23ecc281804723ce175c4e28d0f1406102450c91f70eb224e400887030bfa3efa0cdc0a31f82001c00582511f6e01bc7d78f1f1f06066c7d981e71f5a01140378faf02d23c7c1288fb71f06028c7e08729217624bc4d98a1b0eb21c0c8e68fbb0eb61f4c3838fbf058a3d640e98f82858b05a416285390f4a22cc3bb8fc321423ef20f3c2731f71066e02391e721fe42ea051c007001609447db83d101463e0c8e591f68147002c00382511f6e01bc7d78f1f02d2028c7d9874900ba220c8558fbf1f5a1c1c39680450eb21c2c85d40a3808e157c85d400784a23edc78f81691f3e010c1ea8fad000e3f042ed83bd0335001e7cf8f1f04a23edc0d2800b00860f547d6885b00da01ac8d1908902d23e7c568874900160f547d6806f1f5e1cb478f82511f6e010c0d2885b00d6009c8d1806d01ae31345088a4112ce462c1d888831f7e1c1c10c824d05ae284c5218a0f000e1d2406b806f1f5e3c7c0b48e8701c23de42a981e722ae01dc7de8481014621ec7dd88270eea46fa626c16923a2008448b4ad1801609447db8f1f02d21d447d985030bb2313420f8d0e90b705a4396892f125a26cc5018a1b12de1d648d387071f82220c7df43d584a23edc78f81a5001601bc7d781690ea209cc1ea8fb30a06) (ReplayFast.packedGroup 6 0x3d340208fc1020a401c26d91cc9f830d842018fc0a3a306747a641a1a01e22dc7bf805f1ffe1cc47a688b91f561d0416b81a1200e039426d89711382465c83741a19e9a20643b884d50a02402c07081a0a39f0afc8d251cd92e243fe87f8066a3370e648cd51cb8fe213643ab51c9a0aa3f428e3c02f054243a2027c04f076a46128e2c7210485470e1b9847707c5470632e8606a37f1bb412051bb827e408a8d7c16f0249469638b8240a34341c45098756a33f28643ae4c318b464552024c049244a1b8c61880b0a0af1fc482b8756a22b1fc43ee9115200d466e163823ca32b14c48035193a00e1c5442d518d8a8a401a8c3c5d909ae130a8b6c7f1200d175e3a087172456099c12185d7048145ae391824282a305440075163a29223328add06f1f55454640c8770a29b1c8c120512d857e3dd40e98f98a24b08a47e34fb79fea3edc7d551158a86403a885c6ab21a117de2fb8faaa21324fc4b151058a6244ea87ec7090eb106661e6885f033248da878c4d509ce426c80650cf924e2494838902b045243a41269185088e0e141468463121e265c1e050b78e72014c16f8cfea16b0c2c3a39064944b0c2c512483b804a05f406a419984a6034c0c54163822a06640b1405180a220ea859c83d0e011d4e3f88752a15b25dc49850ab809a25c417191f2a06f40dc89150a1a392448a84fc6690cde1562846c2e30f6141be024906ea1131da45bf49d38d7e15f22bcc94513a615e2840c68511790f1e1e3818ca0f711c424d4faf946a1fc48158faea0d71ddc40187d0a0cf057448a505da2461f6c8e45057942241568758944a0971ab4812504193e618aa81ec7772371275e4eb875ca06f274c2bd4fcb8e0e1d627e1d02b23093f0678f8b409f7f199c3684fbd85ba28fa7ddc7c504cd3ee623c81e29f6f0ed48f84fb3843a00927d8d22501650f9620583e49f5f28443aec75d0dae1d6a7d6c71b05893e7e2e8902c9f0721242e94f798a1a01f27acce850ce13c7e35581e4946b012c51a4e878e5a09324ebc9d714312766174857d049a13044ec4d81915e20ac4564cff946e251267dc71b096d31363b3888b112e2b4641a8700949319943358558948b0d2c3b84a438d424092520c2e9147f02d48cc824c947b013451cc9450e720b7451bc9c709820932519d0dd0d3a1dea517c2fd144b1d1c1334a238d3a45ea50ec6ab0902409250dcc4503e2301250bc20b188d283e0c4818d08f2282e3559024815f02bc48a40a384e6028a504c72d2335280e022918c940313848cf426b8e5a09aa128c1cd04a127fe398911493fb087483345cb837e172a49cc4dd127127ee0208a3493f301148ce49f781fe470a4fac0532471278e25191a0872f014c929411b82360e5a4eec217215927568678524844b085c1124229842e08a24ddc3ed206d092e10c824a8987128c261424d84320932466c8b11199234e45888d2919f22c446748cb9162232a262c4a30989234645888d080eb26ec03a4959937625624a9c9bb12a5269650589a493a3282c50449cf9416278a4d9ca0b13a1246e4d9891a925f26cc4974919940624624e2ca031389273651789ce939328bc4e44991947e26424cfca45133d243e522890e937b29144e649a9949226a24caca49132926be51b89d492b728dc4ad4935948624d2007ca41001d196e500865a935b27ec32d49ab93fa196a4d4c9f70cb526964ff865a933f27e432d4429935610a2498c9ad0851243e4d4842880eb24c403a400f921e003a48cc919001d246e48d800e92e30134896496780ba46524a8c053240d0f6e26f83da928f086c8b642278e1a089a4a2c0532249250e23890549283086c846492d80ba41aa48bc741216d04960e781248533087c14c4267843a099a132c21d04c9091610d82448487086c121423f843608fa120c21b0481098e10e826286fb08841be423d843608f20f2c1cd03c907ae0e681ea83c707340f146258d521892489c749144522e602d91e88573087c15c48b780ae48fa42fc05f20b92176345904a90b714c425b4859887210d41f0482982d6009216ac37f22f109a636c87b0849f1cb410c8269049d0b3e167842f05a91dee330855c8db7039c871462980e602d2086c0c90219180632e86610ab10f5639583d5210245ca2fec71b2429175e23b90408b8725442148a0b135d157e0ed8bf0898326cc4b843d58432128c4b389bd049e130c1d885d503190ee60ed830780e602ca17bc50d0a750bd610c90b105be4422162c5090a7509ae10c82df0fba442a134d1070eb1094610e916303c5066e16b80b482d31aac0b2c5090aad028e10e826904ce0f1417a406f843a0c1a002cf1f02d2001c26a84e109d23ecc7db8005007e01140218fad1f3e1d348c940059e3e05a400384e91f6e13847d984d500de3ebc7438005014606fc2e4803b218212e438186f10de61bb438d871f1f763efc0b285d50be617d47e08f9f0e5243c4414885f147228944b68a1723161d547d687d504e6017c8ad8fbc82cb40f432540a3800a3c7c0b4800709d23edc2708fb309aa01bc7d780a3037a17d402e81e709a63eb439287451f7a05944b889b31436226c7df87070eaa1f644508fc282cb017426987451f7a08643768725049e09341d882e9031a062c7bc80150d56077c2a584b709721a1c82340a39e3e3e0c015800502d2))) (q (ReplayFast.packedGroup 6 0x3d344b19007057a402c27284f7113e404c35c86d31a21205e0518f751e9a258c80380ef09ee0af480584e516f61c5480781b721fe3ffc39f8771102e0d7c80984891a010af605189631eea3d3480380ef057a3f1c01482b7134e3e644ec906f1fea0e1c0d68cf180ca225c493901120e2302e387822893b313dc4d38f99057a3f1c45188971fea0eac1c38cf092c70af47e38f4d01463dd4014881913b2402c451889d112e3fd4809901107121c3c1148963210e269c7fa8fc720220e247a68f99075606b46058cf507f2191c4748cf293b3276438a915093b33d340518f750e2a27644ad44f7948a13dc8034a4589aa3d340518f75148a403a27bc4d509ed276639f89d889ef3d340518f7509ee27667ff80eb13b13f0680888991fe9276680787311e9a028c7ba850b805244ba17fc89120210af615e82ff0e2e028c7ba900f1e9a142c4ad900701de2764522c4f31ffe27fe398893e93b31dc41ab8b7a92b7206427e87708a170af40518f75056e403c7a687250e7e1d047ff8fd113fe3dfc49f900709fa142a49fc02901de44ba285cf4d020603ac5bd42bd85fe0af438b84d522a2402c44e90c320e50dae285878085ff1c5c01e824085f30dcc1f1411ba40e3ffa051cf4d12b6028c013802d239e3f1a051c0a312b6276440c82b7201e3d3408d8fd10e660be4492806b09aa08547ff873f0a8a1dc47bf871705d23f1c49f824c85f3403c39980a3056e40ac875824d05d23dfc2a28fff042a448a08dc11b1fea028c4ad89d910320adc8078f4d0e8222dc7bf82f900d6249449590eb210e25c47ff84f7246e245c3b883b11f8e1c4c1fa838920210be63a084d5042a245c3b88fff1f8e1c0c389923720220ec41c4822921220fd215bcf4d008a01047e888b71efd046e01b895b014641bc4ec900f1e9a046c7cc802b056e304427b8fff008e1cc4893806a856f3d3408d8f990056028c4ad89d91032041420e902f06d60a6c15f82b71f8e0be417f8fd11efe01148ef89f781c2019215bc11b1f32256c0518819020a1074817836b056e27dc7d588b9220a0c624fbc2bf1f8e0a6c7a6802b1146402c4ec81151132404438785b1071a43a4247d1090269046e051895b13b204148078f4d023606e47d58043091e27dc14d82bf1f8e00b444c841d202240bc38782d721ea43a4070895d1efe40ac45b8fd10e6609324fbc41d241d123e08289d9023610740f4902e82373d3477b8b43023603841038f7f181e27dc8b2848f23ad27667a684911fea228c4b6c1b32015256e13f8ff50922403c13a8fd10e663d34022827b1f8e00b4051893f049a0ba47bf85451ffe085451d493f9e9a00b44b783e700d6019410a815582aa3ffa10ac037239905567a6854501c23dfa051d00f1e9a401c051827b04fe09d47e38ff51fa200b4399815509aa136c2728fff201600dc38a89a7097230cc7cc85af1f5606b408a8387009e04d449f896c82ab403c05182751fa21ccc7a6804504f63f1c016827f1fea401c90f8f7f01fe01dc0aa849100d6249c492892920e240ac4ad89af230a013c7d5805520aa03547ff81d91866402c07c86bb042a15f424183ed0fa61f7e8458224892306c47a641559e9a0b5c0d88a028147401c8078f4d01463fd40aa8fd10e8222dc7bf80e50342124480581b700da249487589711ffe017c851871509e629145bd44919e9a00dc38a84ff134e12e47cc8641035a30420d0cf4d09aa136c2728fff201600dc38a84b900be06820aacff5201e3d34022873302aa3dfc07282e9049a25ac4b7919707ce02d4001921f00ca1394161c1ad2016269c7cc4155a01e1ccc0aa41a18c5a426a0aac0ff1fea3d3407c81b11686055426a84db09ca3ffc80580590c72426a0aacb4314b601dc7a680451fea444c5bd806d1f56249402a902b20aa09347ff82d709f203540e5816b02a9028e803900f1e9a41bc0d08491092a404c3ef80f90d7e028c7e8804505863dfc07f908916f50b0e39989d881473bdc3a088b70146156a0d0d00720de403c7a68ef703420afc1618fc7005a484c7e88741116e22e40518f7f1f563ffc07291d11f81484e7a6900720de068415f8fc7005a0a6c02291f323bf3d34016892720e243a43878adb913240420d0cadb23be488c0d092131fa1488e7a68027005a09047e35213a01e1ccc7a68045243e3dfc07f836105ae09344b783e723e703e403451dfa0de2b6c8078f4d1dee1bb438b8fc7005a484c7ff80a31fa2487c7bf80ff0eca0daa051c05f014541be38a91ea95b73d3401b91df1f8e00b49098fff24463f4445b88b900be3dfc7d590a323e6010407282d700d62b6c8375223a01e3d3490f89f71efd487e399804501ca486e174921580d244441265213a01e3d340238731225e448c06b80e5138e0d847bf84c105ae22dc1268fd0a41f041440c836aa41303ac7a652078a8a3dfa902cf4d032e06bc7d592039866402a8fdd25b124947ce7a691f323ef3d3445c8c331fea06dc80551eba3d6454626a8f4d09be13947ff90070e7e45428f9c19d1f5547be0d791eb9146402a8f4cf4d0346065c7fa839b1f31477e15e83990479477627984b6a3b71d3413350ff8e62011c01480ef21fe448a8e6cf4d09aa136c8c94fc1808247320d0c8b91f5622dc7bf8741201e3d3477b80a300be3ffc0d0826523a203847bf8fab03b6) (q (ReplayFast.packedGroup 6 0x40343938f4d1dee035c08080ff200e3f943ed81a700da0f9c50c87570e061c1c808807500863eac09087a90a6e173425d4075a01e01c480687db0e4e3d347cc81a700da0f9c50c87570dbe1b7436c8929135e24945108927022601d448a42db84de3fd203ac7b10af615f43d782e105b6141c35986bf119e01d4529493f806a086c2a5820f1ffe403c038900d0e4e3d345228f7f00ee016401281191f56010c520806907ce28646058101200e1f6c3ab8707127e4042605cf4d006a083c7ff821b148a3dfc02c8077004a04647d580430a9629040348929135e083c7ff8071201a403c2a290070fb615ec289913a948329048c64a45806a152c6058a451fc9302e7a68041201e01c480687270fba0b8c071806912520f9c4c48a1906661d5c14d8707128e0e8c8084a459e9a01042a589f1142b038403449f19e9a010401a8071201a403c49283e7205628644f88fd10aa30ba4743454b841e3ffc038900d201e3d3477b8001004e000c016802b1f8e3e643918a31200e2854520854b1efe154415f922304da3f4417480b523323a1a2a8d00f00e2403480387db0e4e3d347f2881f05c63ef45bf8bd7016a3f44278919704de402c4948ff5036e01b22a5c72300ee0164842811d0a9615443d48c2d2369290607c8f4c85770aec21f4a15841e3ffc7a6802d1f8e1c8c5188a15200d28c627787b2942b01c480680271e9a00b47e3802b1f3224fc808870701ae083c7ff900f0e4e1f6c3ab8a15135e15ec2be851320e613c435d900a927f1c8c2e883a30976026c122420f806e3d348078071201a1c9c1078f7f12e2271450c893f01c244ba4f8d00f00e2403439382bf04da09043818758927f12f44f8855a841f403c7a6804700e24034393820f2245172e2e490c0841f24fc80380771e9a011c8078071201a1c9c4e389c5125e28644f8806900d603dc0d8819d034e083410781b31fca3fd47d58f992016015408c85cb20221c1c3ab87d920261b2424a8b1b004927c6038900d1e9a00b40158fc71f321c8c29887b3097613ec4ecc5d1201624e4808493f9e9a011c8078071201a1c9c3ed80a3127e03e489187030e0e00ac4e090111f3226bc2e8857b0a2612ea49fcf4d008e403c038900d0e4e028c89791230e061c2407d89c71f8e3f9449782bf00d6090410ac27909223fd2051c72720b901c67a680a31fca03dc03841678e2a13f43d9407180e2028c7f2900f1e9a3bdc0b38fff008e24fc10a84df1eea402c01489a71f322764493892520e240ac2fb8fd100ae24f47e382a1238e089438783871f8127664d38f991e9a3dd40148963834e019249fd00f02ce3ffc0518fe5127e42dc7e8493fa01e059c7ff87311e9a01c477b8057127a44a47e3493d807a175a499c03b1f3d1ece01b885a82cf01c40518fe5201e3d342a290070fc6059c02180451f563f4461991f720161394499806c82cf028c7f2900f00e2151480387e300b21cfc7a68ef70f663e64015920500ca2494494902b0dc626242fb8fd1127a135487884e50baa402c61985e90e2a3eac3d4811502ce17141d884b920ca00dc01e82d71eea3f1c1508332927b403c0518fe51e9a1ecc7cc802b240a01940388545200e1f8c499c929135e249c8388545200e016477b871509e6426c2a5857b0a2642e483991dd18623f1c01b85cd1eea404438791c68f6701c42a2900700b23d3477b88170f66009c01680291f8e3dd438b84f3097241cc84d85cf0a5630c240bcf4d09ca269c80547b381463f9480780710a8a401c3f18f4d00d224a44d7803b0f6615ea3dacfc70baf09c42eb47b38a261c548ee47a98a9628c22fbc733212d01c60518fe5201e3d347bf82e301c601c47fa87a9205648942fb8fd11172456a3d4c0711fea1b847a680a31fca038c020900f124a24cc03480650f523dd403987b31f3248140cb8fff1f561cc445c8fbd1fa11ece3d48f7509aa1b8438a803b057a12dc7e38513054202423d4c4d51e9a08547ff92051f3200cc4d3900b09ca464a370cf4d004e00b40158fc71f320af613e87170736090a038cf4d01463f94071900f057a3dd40388027000600b40158fc71f321c5c4d3900b036e1b84492806d09aa139442d90068dc33d3407182e30082496a038c2bd1eea3d340518fe501c6403c1718041056e249c4929071205643ac51085f71fa21b847ff84f300e20b0c3e987e1122e404c7e3889109ee4042370c21512e117de39989f889ef0e24605407181463f9480782e31e9a038c15e8041056e24944948989244a02d44f887e3200e01c48158f751dee1ea48ce8fd1043a017c2a0853d24850b0e3d986e10f690af67a680a31fca038c80782e3008200a403991fb056f3d3403281b70585028e8078f4d056e028c7ba82bd04f609fc13a8fc71fea3f4439984f70bee3dfc03980d9148117de26a8f4d102e3ffc02c909b0a8a175480384e52016269c61985f71f31205e7a68029056e137c80589a71f320e1c0d6920919e113de80782bd04ea3f447a680a31eea00a415b84f7200e17fc7bf85451ffe03ac807873322063d322ffc7330052036490d44f7a01e0af413a8fd10e6609fc7fa827b1f8e3d340518f7500520adc77b80ef148a487c49f806922263dfc7ff89271f560164838909b0bfe17e42a586710e2a24f47cc838704521c3c80885cd0d1642e215ec8171fea) (ReplayFast.packedGroup 6 0x1c43e282ba8dbf3d3402083c91f8e466c36f8f7487931cac27086ee85770f141e480710e8e3d3402082670032004402f8fff09c21cac15d8fc70ddf00b4280c709091d0aee77b85010dbe3dd48cd82ba8dbf1cac7a684e10a15140611e824107321bbc14cc299087d06663bf829882a7019c493892521d6489489184bf01661b9c833407580e21d1c7bf8075201a479413a880900be016c7d585ef02a6249c492907121d606647ff8f4d1efe010425f85d92016227428088970c0222f20ccc0710e8e0bf413a826510123d3448b87711f8e1c0c3778713005a43a411487d120220a6c354847b07120d8c0cc88da8bdf135438a877080eb01c47bf8f4d00ea054c2a8c4e709c2401c29ec5431ffd054e7a680410a963dd40a98fc7005a28520a9c26d057e046e01a914c80eb01c417e87471e9a3dfc020892521d601d47e3826d023501d60388f4d1efe010403a8fff02a60fde2738543200d054e1f38a1902a6066e3e9875c82a701c417e8f4d1efe01043a3802d124e41c40a98ff509ee40440188f9900ea3ffc42f83b113ba0a6c49590871dee150c2a7854903361f4423d88db1126402c0db83f709060d9c01d871f185a12ec88b90db0a6e04220cdc6ef0df601c42a4854f1dee066c01d8c2d09761a2c33881e7823a16b20cdc4c7126501d649290eb00ea3d320a9cf4d124a43ac03882fd0e8e09cc08dc26700be3ffc03ac4e1016d01c6038875b1efd01c608d8071201a403c0f3853d1f8e1c2439380750eae1f6c80385510bdd046e8078071201a079c29e8fc700ea1c2439387570fb6401c7a68041008e046a03ac1531f56079c03a8f751e9a28641f3854b1efe015436f8f4d00ea3dd40f38a1907ce066a41dc7090e4e1f748d091c68eb701c4806853d1f8e1c240f380751eea403c3938f4d0a0f141c2a5c0290082423a29ec75b124a43ac0f38071201a403c41d893f0fb6401c2a5853d1efe25c47ff493f8eb60f9c50c81e7201e01c4857900c8a971d6c49290eb00e2403480787db0a96401a41dc75b07ce28640f38071201a403c7a680471ffe1d743ed853d200d1d6e0a98fab03ce01d47ba8f4d0bde00fc36fc04501d6011c7e8806d1ffe25b4359c5f5235917be0f38f4d00ea3dd40cdc0292311054e0f38f4d00ea3dd401480432352079c8078071201a1c9c1f38a1902a6401c3ed875a82a7249487581531f8e079c8078071201a1c9c0cd900b00a23ffc29ec4ef00e2403480783e71432079c393872320e600f42968527097214f43ac45e984f20e74121453d80e2403477b87072022170429e419b87ce28640a98fc700e2403480785e90fba066c7f245e983ce403c038900d0e4e1d5c3818707202213ec2e6c5c7041f00f425c419b924a4894875902b02a63f1c7a6804303ce01d47ba900f0aa23dfc4b8807301b217fc7ff8fd1041e1d34136819b04cd154649290eb0a97079c8078071201a1c9c2a283b9a2463ffa0a9cf4d0086079c03a8f75201e01c480687270e12150480383b91ffe449c0f38f4d00ea3dd402180292351020e2518217008600a45098a11143241c487583e713ba130c035806902a6020c48a454180521c9c07787db091f20e403443b99e9a01d47ba80eb1e9a010c0f380751eea00a40348925244a15141dc8f7e83cf01c4806848f1f5615047e3870903cd15067a684d500e24034273900709c23ffc274900b1dee1c8c839803d0a4e14b425c85bf0a7b1504338448f80ea3dd4038900d1e9a139c80384e11ffe13a48059209201e24b43a685451fa23dfc02282e900e648d42a841e780ea3dd47a692090052010c0f3819d00c9079e7a68071201a13a480584e11ffe139c80384d500ea3dd40148ef7124e2494838902b0452083c247854b0a7a079a2a5c52d0b8a12cc860871f1f320e34808420f80e24034807805f00b2083a247cf4d00e240342708fff09ce401c26a900f23561514107cfd10aa23dfa0f3c5ef0bd219c203ac071201a3d3403a84d509ce138427490071ffe402c01b8531146241cc25a87030dda1c7c7e385af0b9224b4808802d1f323eac1c68197022a0556247822880eb403c038900d0e4e3d341078fff00ea3f1c38481550b9a010c0228fab1fa2152c0f38fe50fba1d5c50c83e70e69152e7a685cd00823dfc0aa8071201a01d47e387090a96403c3938ff50d663f943ee87571426286483883e713ba00c4036829b1f32035c01991648d673d342e680411efe01dc0228fd1043a010c7d5803f041e3ffc07f82fb10be00dc41d45cd82aa01c480680751f8e1c242a5900f0e4e3d34283806a833312547fa415580e2403403a8fc70e12403c393819902aa141e1f391e08333064c1078fff1e9a010c02280411f563f447bf81b30362402c7fa85f5033105562a58f4d02aa01a2170c0f71fc905567a6815501f2401a0aac20f02a901d62a5820f1ffe3d3401a893f1f3201d47bf804105c201ac85d8069032e06b480580e501c63eac7fa90071fca09e449682bf237d0b8603a8f7f201e01c48068727124a0f9c4f88a2114323f943ee87570db24232089c1a71e9901d603a8035041e3ffc49f8f9902263f9415f91648227403c038900d0a8a401c3ed8f4d063603ec40f8bd7022613c4805411381f606bc03683e7143242c203ac035041e3ffc10d805900ee0094055893f1f32152c03f900f00e2))))) (q (q (q (ReplayFast.packedGroup 6 0x41dc7a6802b00923f4410c8f7f008224540398f75006a090c1bf839d026a16c480840499e9a3dfc02080751fca038c0d08049201a0aec7fa86e1117222647d59011016e3e640cb83091f8e245c26a88a300ce402c49585b113e6189c2ec823c86131c3c1c6806512be08a205bc049201a0aec7fa8277117202dc0d080710e8e0c221cfc03905790c267d58f4d0e2a269c3b8900b09e6069418142bb809240347a68f7f00ea3f941d08fc705763eac0d1839e85773d340d883a11f8e3dfc038874700ea3f94024900d05760e1c7cc811900b63d34016804101c60adc493907109ee40444959087016e2244809920107624194831818d06120ee63539024874302dc024900d03420e8448b43039ffe3eac805860906050e8613887171dee24f401e84ff09e6016c17f900b1ffe18247d591e90607176460940b7809240340d08f4d1efe01d47f280e30082064c05b8fab06063fd41cf8fc7122e135427f84f300da402c7ff89250bb243ac25f439f9e9a1c540718041005a0aec1c382b707123e644929011134e174401d90eb201612e426a84f323da3ffa181c7151e9a038c0388747008209dc3b8889f09e613f48098fff200e1fcc3ad42ff84e2090a05bc193009240347a68f7f00ea3f9407180710e8e010402d88b91fea02dc915906504e20b5c7e3802d00ca249c4949071131213dc80882bb06fe0e1c7cc8119090a0cc41508f7500660b1e2e8814a85773d3401680e300820194493907109ee404449590871122404c24383f884a33d340208250816f3d3403a8fe50092403445c8ff500b6064c7bf80e300823bdc1d880b7058e3f1c2eb802705750b1e7a68041005a0aee032892b210e0fd2128c4f309aa0ee205bc3d307b2012480688b91fea016c0d080710e8e3bdc05b843f06061dfc13387d104e21aa47e388db07120bfa11ec4f31ffd02de0b6842f06fe012480688b91fea016c10e8ef70e2a24f47e38389070e40447cc803b0ba209440128f79097501267a68f7f00ea3f9407180710e8e0aec2af823d032601b4492892b210e02dc133922b05ae0ec40248fab073e485c7fa42518066052a024c1db009102de2af8f4d00ea3f947bf80e3047a064c036892521d6010402f80b71ffd08f615d8f4d00ea01c43a38ef704a23e641d08fc70f6a016c1cf826724563fd4184830307a606b421f8f4d1efe3f940718b43020e121401a82c7181e113411e47b58abe3d347bf80751fca038c1288f99057606847d58197182e2d0c60887f10b16401a1d0c55f1e9a3dfc02080751fca038c1288f99005601a449390710576068403887470e1200c41148ff5071a40441cf8fab032e305c3f7889520250e7e02d83cd245509462af82bb1e9a01d47f28f7f01c601c43a380411dee094402d811904ce48ac1848303079a0f4c21f8ff5073e3f1c016870900d2249c83884f7045240441bf9094873f00e41d0917884a33d347bf804100ea3f9407181a10576157c7d5839f0f6a00ec128801b02851ed680887071e9a1d441bf87b5124e41c444982291f8e47a41cd8c1718221fc48038a01115613d47ff48939e9a1d440168fc723d20e6c60b8c110fe2401c27d88aa8f6b3d34034806d005a47a47e3455f9e9a13841fb8ffe873f3eac15d8f4d00ea3f947bf80e300821bbc7e3802d0e12157c1bf839f04523fd44b281a307ce01922afc03b0abe424a377c0390e420e8c121455f803609467d582bb1e9a01c43a38f7f04a206742af42db93ce177a15dc2bb1ffe3d347bf80751fca038c02082da8b8b00dc25a42db87ee3d3416d806907ce286488a875c85b70fdc7a68027005a00ac0148fc71f323dd43918a31200e1fc48db86ee85773d3403a8fe51efe038c270872b0576402c16d802d00523f1c7ba826f0f6a3fd4298916d11250b6e3958f4d09c201d47f28f7f01c644ba15dcf4d09c21cac7bf804100ea3f94071912705b506867a68f7f00ea3f9407180410fa6068415d85c51ffe13841e48fc704de3fd444986ef8dde402a449cf4d00820f247e3803d0e461cac27087b50a26224c25c84fb206e401a449cf4d0b8e17248088f990e0e00ac0d68a008f6b3d3424585c91f3200ac89745c580e23bdc02f87b51eea00dc449893f201613c48d584b50a921714618493f87ee1f4c377c6ef05b5224e3da8f750a2614c4449900685b73d34034806d005a06dc16d8fc691270fdc3e989d70af51ed61fb87d30f690fde03883f71e991ed67a6802907891b7e38491c689171c8c01e84ba878b1bbc03442bb8ed640320d0c7d31e9a3dfc03a8fe501c601c415d900d100e201480390130dbe3fd43da83c51f8e06847ba82cf02160a845b941a180e21b7c7fa87470f6a099c16b86e11e9a038c02081a100d224a44c4848b06690f1677b80710e8e48ac1e2826706120c0c21f87170732115c11f47b58dbe3fd47a680e30082017c7ff875b9e9a136c370875b00d11b7e7a680e30082121c36f805f00b63ffc7d584db034601b43adc929135e274a36fcf4d00e21d1c77b826705ae0cd44c583e7056e009c01687b485773d3407180710e8e0aec36f8fba8ddf0f9c8cf46df9e9a010402f805b1ffe3eac270872b034644c215dcf4d0fa6038c038874700823bdc7fa82bb04ca48dc915830906063ffc00d801107923f1c36f843f072a0df4378824285773fd47a687d301c6) (ReplayFast.packedGroup 6 0x1247e88f4d1efe010449283e720562864107900d0e5a13a44fd812d230a3f940d081d51fe9083e49290eb015e3dd4006803b00923f440388ef70e2a059c8038817128a3ffc27991dd097214ac2a78c2c825b0f9c50c80491fa23d3439684e90eb102be006803b00923f447bf8f4d015e4034396812d1f3e4044383820f201613a4283420f815e4034006803b025a3e7c80887071e9a3dfc06c8029008201c42e484b90e463f1c10789270aa201a2107cf4d005241c427b82291fea0dfc0df8146825b01247e88f4d015e40343968f7f09aa152c492902b008246141f38a1903aa04b47fa41d580923f44396800d00760ed47d5875902321c243838fc72022058e1d182c6825b01247e88f4d1efe02bc806872d0a96249481589f9041e3f92057cf7f1e9a0364014800d00923f444d3900b015e3ffc39c811789be44ba057c715001a00ec8ee8509001a1c5401d84f30972173c8ee807100fe019e2a1853a801b01247e88f4d1efe01040388ef71f3200ac0068ff5035a019c06b8065124a24ac0279225210e3eac05787250e721cb47ff900d00ba1c5427991f50a86153c2a485f90ce2045c7ba810b00e6202405a8771049209ec1fa83871f8d045e01b8c18815f01247e88f4d001a3fd47cc802b1efe01040d6806701ae0194492902b233a3f94057900d124e41c408b8fc709ee404411e88910912404a08bc71500e2202439d8f4d005601040d680d700ca2494875827b04a21dc2057cf4d1efe3e640068ff500923f440338041005606b406b8065124a40ac8c2919d1fca249c83880311f8e02bc80384e70e4600f41d9824d05ce0b941f38a190eb21b7438381172022212c12240af820a0cd2027c9250dc640ac4938219009e0ed408a86e5049602bc0b140679e9a3dfc0708f99025a019c2418f4d001a3fd40d6802b1efe0104032892b210e08f47e3803d03aa251a11ec92b210e3d340d6838707f107561bf83f8825b3e647a6800d1fea06b40158f7f00820a6c0ea900707423f9403a812c83ab0a6c03384831f323d340068ff5035a01247e8802b1efe01040728065125226240ea8fe505ba0cc20eacf991e9a00ac0068ff505363dfc02081ad01ca04b6032892720e20aec8968fc680cf3e647a6800d1fea06b40248fd100563dfc020823d0dae1b74033900701ca0194493892507ce41c48158a19233a09348c28fe505ae0b9417383b3025a0d9c14d811705763f1a096c0711e9a1f4c404900d09ce1d7208bcf4d1f3200ac0248fd1001a3fd47bf8041035a0394032892b13e6249491290eb124e24d410c8ef905360afc7ba80730122245428985150a2e075408b812d136241cc32d84d5128a02cc7ff86970d2613c4311900a80cf08f436b8f991e9a00347fa81ad00923f440158f7f0082019c1d08fe5056e01ac501892705ae41c41b3829b05763f1c15f833583a63dd215dc38704490ade1d08fe51f32019c11e87031e9a00347fa802b1efe01c426a82bb201a1cec15b8771124e249413d907120563f1c19a838705ae1f7a15dc4d50e063d34384870709d23f1c80885cd201508f67cc8f4d001a3fd40d6802b1efe01044fb80491fa208f4806872d1f323d340068ff5035a00ac1f38a19057628047ff42bb87ee1d6211ec23d200e0e847f28f9900ce3d340068ff500563dfc15b8927124a41c481582bb05ae0cd215bcf4d0082038415b433580923f447a68f7f008201c419a824c87433e647a6800d1fea06b40248fd100563dfc020807101c60194492902b233a0cd639c853c80cf01c440688071fca019c806423d9f323d340068ff5035a01247e8802b1efe010403880e500ca249449483e72056262450c823d0fa60cd47f28809201a1cb42738756866b1f4c0248fd11efe01c451a82dd201a0cd44028487202508f67a68f99005601247e8800d1fea3dfc02081ad01ca0194492902b00e208f4806873b07423f9416e919d04961ce41da8fff1f5630cc80584e50e2a13cc3b88bc105020fb481f822b17550e8611e900d1e9a3e6401580491fa200347fa8f7f008206b40728065124a40ac493907105760b5c126824b076a3eac1d0873909ca480c7ff43a1801a3fd40248fd11e9a3e640158f7f008206b40728065124a40ac4939071047a403415d82d7049601c439d90eb128a3ffc38a84f30ee22f0413d83ed22490aee1b4836704f60a6c8748fc6847b3d347cc802b00923f440068ff51efe01040d680e500ca0f9c50c872d09ce1d62006cf991e9a3dfc070800d201a019c7f280491fa21cb47a6802b1efe01042af8069041f0f9c50c875903431c0c38487071f8e404401e85e8816f1c8c107406780923f447a6802b1efe010403880e3146a25bc1f3806500d2065c0d784e709c23eac80590071ffe1d14496400d9e9a47bc7a6802b1efe0104006806500d6038c7f2827f20dd00367a6800d1f8e00ac7bf804100ce09fc05b4135900e401a033cf4d001a3f1c0158f7f0082019c05bcfe501c60c2456d4067a0de01c4404892521d601247e88067128a3ffa033c71500e21cec910400d80e21cec7a6802b1efe010438b827d001a3f948f5889f11462264809900b202206bc2d8807500ce24ac4f9862b0d72256c803407581c23d32006cf4d23de3dfc0248fd105ba3d34071827d0e2e00ac0208065124e24948159225233a1b94451900b001a)) (q (ReplayFast.packedGroup 6 0x113c23a86ef1972152447d835309362d94100841d17f91bbe2838ca508ea113c1048b6506a61bba311c6dd0fee19543118a2a99eb115c5164c19812e3062678c647189530b63d588d09833024c0124c17817a01f2609c34f04560a02605c71b097117360a581ca8a0f141c2e68507148a17ba5d5d145119d2b6e2e68a458c8e256e47f895a94831a7c47786ce9477004400d869b0c66181485481c2945b1a14481875a944b240c2ce86d2933711d434f849b1106236a283c99b0a0e280c1a98a1583e607bc5ea4a039202127a4fbc1c907ba0a1a3dac22b074d141e20e87b48677113c19d850693e3168c30249e986aa276648589d7883a127a4e9c58f0da527062c7917c93371ed44b6c90d0c8e256e3428816927f1a1429b493d8d3618cc36749178c664372449c7ab0db9205e34e86ce8f6b07b43da8353101b07bc5a647b583da1ed4402c1f3189d1ed60f687b48fbf1a742c786850da11ed6486849f083630423bfc98113351d6e3ce88c28ea7104424f473588ea1bbe47a849c8dc3243446146dd945a234232dc90d0939188e4de85208bdf17bc2fcc20303e22ff22f7cc3d03da32922e7c6a1206117360f981f11b89145e458885706de145a2afc46f0abd15e623784510abf101424d455588d611b4643455188a214522a7c4390599153603f81d68a9311d447d849c8a7b269452843d9811e0f6229bc69b0c621b3a28bd14911a514561a3850788e2127225fc857119d12461c682b2880724341d043f786de182a1ecc3d307ab0c3428f43d3888e19ec04783cb8266075a1d0c63d0d021b3a1ccc419072b0d6424f4335818a0c52186c9cd129d0c0e4f48a5085cf1c8411f42e18ba60af601d8cfa856f11bc1fd901c842b094c18740b388de100c24d40af8e2a488203ac04101c60192038c055204d003610a80b3001a01c47a68ef70aaa153403a8027005a00ac7e38f990e2e475203ac07500e200342a98fff1e9a151c80384db015e47ca03ac071001a08542a98fff1e9a151c80384db015e02cc03a8927124a41c4875894522463f4436b827504e209dc7f28fc71fea471c01684f704523dd480883871f3200cc7cf42518e72093210ac0b30ede01d209cd1c701da4432057c071001a02bc7a640b3801a01c47a680b3015f011c05740b3801a01c4057900d0e563d342708215004e00ac7cc80291eea448c0598fc71e9a4034270872b00ea271c4e2892f143204e413c839b1fca09440a385c913b109467a681930e6904e60598fc70e46403403a800d00e23bdc7e590110746174412282bf028e0a1c02b80770436009408e8139091614dc295910e842b3d3480684e10e5602cc7e39127042908f602b90b4842b3d34034806b05c2085403a41f98e1200b4493892520e240ac4ee82291d0e111c146812c81673d3480681f91ffe1384395802d001a01c42a380b2841f00b4076910d0dbd07e6006855300e104d6075806c825b1cb40228e87025a461203ac00d00e2154c03a412d86de118c092c2ef130224c2090c72d0e121d4a03ac071001a151c03a8ffe8167044c8034075a00e01d47e38071001a01247e8873901663d34016811381f244ba059c00d00e23d342a98fff09c24034038873b1e9a136c09a85ee80eb00340388f4d00ea13542a98fff09c2136c80690070e761c5c403877080eb01c40068075015f154c7ff407580ea003477b80b3201a1c5c0968113015e3eac0908395073200f41209135087e077c1e58417030d0486059900d0e2e00f412140af9e9a02bc7cc802b00e200340248fd1008a065c51d4113825a3d340578f99005602cc806871700e21cec00680491fa21ce403a821b008a3bdc00a8243072a0e741cc81131f5604940cb85a700d62494875805123fe402a089c01f024220d4380877f087e0c340ef811301a904b67a680af1f3200ac038800d00923f440228ff5035a28ea057c0b3201a01c403a8f4d001a01247e8804500720af47fa80af023204b44928491041e01aa096c071001a01248e440b383f202cc7cc8039073645aa059c0b300e200340248fd11e9a011409641f9816601c400680491fa23d3402280af03f201d40068f4d0dde046480887071402083e0148f7500ee4212059cf4d016606c47fa40b39e9a02cc1cd81a71f31044e06b912e8167064c8e88fab0166044c7cc40b380ea3d34038800d00923f4402280390232090c38183d480eb3d3400680551f560674006805500b23ffc7a68075201a1384057807100923f440598f4d09c201141cd81f99f3204b60158a3a816700448b540af80e200340248fb71fa101d6038800d00923f4402c8fff00aa3eac008871704860dfc8f480751fea0e5c1da90d880eb004438b800d00aa3eac12191e9001a015402c88a3082e0c0a024c0571449003600680491fa23d347bf80411df202bc7ba812d2016269c2e4900d01663f1c01681d500ea01a426a84e7232a43020eac709005a1cb40208927124a41c481589dd045227ec743918506de111c17282e70343182c4b982b0816701247e8800d007604b480589a7201a1cb42e480af1eea3d347bf80410e46122c8db84b90a2614c47ff84d5200e251407289c1138e44bc2bc9197125e000c05981f900d904b60578f75001a3dfc7a681a1201a059c80380e5102e04b20d0cf4d1efe13a4070812d825a3d340d9806c825b) (q (ReplayFast.packedGroup 6 0xb8c16e8ea2954319bc33486630cda391c16f9074815b07440e680ac846b019c218843d05a219bc0e784370cc607440e68eb71c563ae47409109055214ec012821d06223a5c56f82e91c9202b62c280d480cf10c421e82d10cde073c33181d1046a3adc71591291d020aa4884853b004a08743798e97158a019c1138eaf12ba1ce4029902b049a073455085470b0a39240568a5ca2133a0415481cf03a22b9c28c8eb1004a087437984b709fa0a0c5624235839e07448428437086210f41689109046a0c3c88781cf03a244b488a8024a25b38a47108e2705ba0a8c56f5115886e10c421e82d1221208d4187910f054a2b7c88a912d0b0a160c52e832715d944b615286f315ce022c52e858b096d4456218843d05a208d48848ac50de619bc33480670ab124460e781d1222908d68878431087a0b44884866f0cc6151c29d85530a8e073c0e88235054a2b9c28c90851d363b2c01280050e72014c3798227096e257426a8910846b151c0e781d11c621fac8948e270546009437f86f30df21bf45628aed046a12da894c1cf03a24212892d11100d1445610d802495cf073c0e88ae70049443e218843d05a244240e781d11c6e3a84012821b0de63a341508ac500ce3b4439c8e3704363a34150802f0de6443c57384b7011613548978e16a21f38dc10d8e8d054219bc331853b0b0a151c52e80dd1ca9019e3378663221a019c25b510d89e60a0a884c1cf03a23eca882c72b225d440e8388a130ea92b7e0e781d115be009287ac2a31c4d43c60358075008e38842a28e2ea1b30a3445882b1034225cc80f897b11a60eec17550d78d12115486b476d84a6101c14342358eda0a0c10d8025046a1c023bec77d0ce142be10f821d061d42a60bf81830049428e34888b10cf2267a84bc25b05050e8e1d1902ea12b1e5c3c78700908b21144288700a12711e4353818521a1424634786911bb5423e23c817303c54236353817503c9422e353817521a1422623c818103c50ad633586670c0d0abe15a8423055d41de2c18772a0df1a443498cb0a0c7082482ec1f316c520161048a668bdf20048fe433b900a0cec2f74adb8686043a34dc69b0c621b3219dc80515b60cea77cc35d1df14156060810e88f721b423d86a911b540ee32e86611e99404e221831d202540de1ae8110a05f1c84122502784aa0a0232bc6570b690c5e43586a511b50c4e18b8435062540863a88288a03b23cc435905e8c4b21ac3125013851a0ac2808c07f0211403e0bc81c8a01b1a14659c69f11de1b42516c685145923de47b917e942b10642aa4805867632cc4028a14a01711c41b25007883a3ffe480849a9feb13448bd499b91f61144342899b11813f962288907016520164b688048dc31a1422886e09fa3241c34286ce98231a64236885718213f2e226840f09353f1e190828d0f12023c1584fc1a46e156a7ddc7ab1f6f11b434c88d0996f11d4478849a99670cec6598901196d3eae2388347092d3e7e03f82aa997b15ac36e4cbb8e3a090265bc39503e63442659c80513a7191c48689d2993b1bdc8e94c93851a0682643c321112531ee8a288d298230584469902103b92ac642583a6901b104424d439588360e52402c33b100a2434406849f08362ac25fec71d047d20364068359156120160f68804901b07b44064ab183da30424eac8f5031d195629086550d8117e64bc892103ad1556482835b093d0cee19d8c7b089617e465289010aa9205e1a0849c8aab155465c88170bf23294228868b1182157c4258c9d19260dbc5588cbd08ce08144ea8bfd190e107483d4ab188ea3e7a4eac33b18f60a342aa8cb9102e17e4652845121861e6c65d88b10d22238c481c7ab229223422aac8170bf23294228868b11820cec63d8ab113aa32f44818c870aaa0a347db855f0a6e212c64e8cb7192631be34a8516920732942288471093a0d0463748178bf232942288ab11966240c5258fab197227544838685197a23042af8537193a32dc34a88571f7611c424d889b102d3eee643855511a63ede3d5917f19753eae2fc8ca5120208145fe841d093e08245b2835918dd3e7e24d841b18dd3e6642488c09eff11444808514920717e465289011205340625e8560996b0a3419082b0920717e46528451067631ec48187830f12230c65d8685197208241028b6517fa0d7c7bf849e92070cec63d85f9194a11444f6808f1a023dfc5fe89030d0a081465c4903867631ec04785f9194a11444818cb913da17e4652833b18f634047bf820517f9240e4f6894b08a2241c481808f0cfe075c6808f7f17fa04bc0988c9321ae32d27bfc41918dd340624f849b063611c468082b08bf317e481d4f7591fe1b3a481c7830f12230c4818cba9e9b16443e280c90ab93be620f876b051117e62fc820b197117e634285f89a030a3464345f98bf2312e32383ae982f23fc283c84b11810cee19d84830a0e17ba515c511182d1e6612f91608f231e643c887008a0f0cec2838a2b1972191c625903a945b24248bf4a2b84160cea501c64711fe205a19dc507194a0cec65c820504122ff45b286ef86a6152620e8a028677141c2a48cbd194a113c4838a2d0d0a0cec65d88c3190e15543d587a3196619fc4838685118220dc425855f0a6e21246498c9d196e32d434a85a110ae04cc4698a4b001616ea2a4c507194a) (ReplayFast.packedGroup 6 0x37404840ad80ce02b46ff803b091f074c70142a3912e1b8a056c0ad0546123c71781cf03a2150c84282a31c6203ec3f5848f1c5e02b4033802721ea389c386870512c225944c483e7066e154c710820300e9123e15180ad00ce009c21886630eea3884071848f1c6a201c26f8e33112e2312403c02701c6011c034892720e244a4713870d0e091fa644b8e3a8eeb009c375848f1c6a151c71884db008e01a489789270dae1ce48388e29009209c4382d0f521d2389a375c0fb0a8e38c2151c0ad00ce009c07682a30dd61dd43f4848f0a8e394a247c0470fce1c14270872b091d1fa602384a301da009c03987e9007a00ec7458e69042e089c4ae8965001e0f9c09480648fd31f9c38284e10e5620e42a54775804e150c07682a51d9e1f9c3ba892712d2261c19982d70076398c2a38e4d146a01d474c8197035a1d1c8328e75079a3b023bac66f039e19a4331866d03a241c411390851eb11bae15180ed054a02b40338027086210f4168866f0cc614ec3ba87e90a323b64765803d000a085c36f895d12ca0f9c2a9810b1c9e010437580748fd319bc331853b01da0a94218843d05a21eb23ebc4e70aa63b3a3d8c9a312c91dd633786630a760a8c07682a500ce10c421e82d10eea1eb60888b8c8eeb011c07685191db200f43f383c900091bae0138b8d14be1464043803b001e04a473242a3854602b403386630862231438691c712ca0f9c4b0893701da0a940138431087a0b4421b877501220024039813900ca1eb440388911132225c24c86eb09be06dc76085531c951bae76286eb1dcd1eb607682a5086210f4168866f0cc614ec5c6810b0aa6225c3c5c78b1d961394766478b89b6137c76b47758e1a009c28c877509aa13f42798139008e3b2a3bac513217210c486546eb8fd2121c6a442a3839e074415186eb210a10c4331828111322312375c2a5015a10c421e82d10cde198c89486e311223a543f48ce1100e14ec002851919b91b8e218866311890a8e0568067086210f416881cf03a21bac15190850e761b8c91542a38dd602b439d80ed054a019c0138017086210f41688663087619b413887ad1c8a0a8c3c580730eea249c49a80910a2600ec38a84fd2172445c41f8c4d0ba51eb6076823d103e24a42a38553135e001474287eb0a32136c2bd478b8dd602b439d8067086210f416886e30f9241923bac0270f5a01d2371c3b1103e24ac843803b1cba1b8c1fa920107163a544488e908dd71bac13882771d051bae05682a5039e0744842873b245610c421e82d10cd219b474188b900de39bc74988a31d12181c2ed81a508163082151c431087a0b4433786630a76042c0028519171902b605682d700ce009c375878b0e5e0a8c38690e912ba288470c82d70eea1f5c3d88731087a10dc6ff8e0f01ea41a4708478b9c321e2c6ff478da0e2261a3c5c7d7054a0ccc4c39071044e1cbe01e8e068dd710f421b80ad06220c5416b8067004e44a487a86eb0e1a43a44ae89611442262439783330fce1f5c3f487eb1dd638e477f8edd0a8a3b4c023813909be2274772472f887a10dc16b80fb01da38c471c90690eea1f5c3d887311c5d1bae013866f0cd2198c33690f51c4e3a3c07687d70666261c4c5893507ce00ec72e86e300ca002402380911eb214642a280048dc7073c0e68193035a065c7418e6f090b0f340c340ad80ce44a487a91090fae1b8c3758e0701da12140568e7e890b44a437586e31c0e03b4218843d05a2019c88487d721ea009c397878b20ca1e3413b8e83103e24a44c48485066d207e07680270cde19a4331866d103e01a409a8047008606dc7ac8e6f18663a2240fc0ed21ea009c33786690cc619b426a87ad00ea0194722804700863d647378545235605ec29d80050a32307a3d6c1ad0f591e360138e0701da0a2474583cd1cde010c3c68065032e1eb601d8e5c8f1b1c9c38287d70eea19bc33486630cda249c49483e71342262450c878d221e1d5c28c8e4509c200142a28f588f171c943a687411d0a3a2c023870509c2123a397cce104ce207c5b946eb8dc6019c89491090eea43d43eb870d044e258450f878a8dc710c421e82d100ce44a488487d721ea198c334866f0cda405c0138e271bfe1c34874895d20561bac3718e29008a17da371c7750fae389c386802721d241c4509895d0dc6445471a874104ee41947168e27042e005c218843b00761c5471183a50e020e1c4138ae31a46283439787ad1c7a21dc69b51158e4e1d5c26a84e109d238bc719803b0d6646ac42f8e231c4a17541d88043032e492a375c431087a0b440e881cd046a335c6708e2905c6099c71087410dd60352887c2e301ba0cca884ce390076074c7364fb38cde19a4331866d034e01d40329075008e15147694adf8262307a40fc7410dd7164440f423585be335a056c2df0e66011419986eb0499019e0e781d1210a019c218843d05a2073c21b81d1046a02b456f8fb306212b7e87a81cf03a22b7c884910f1de60b7c7d98ea0a21f2b7c57381cf03a2146488a910f1dba0b7c7d98e9aa22b073c0e88fb31541443e0e781d1039a03542c580250de612da884cadf039e074471c82df1f6638a287ad10921ea38da056c23500ce10c421e82d10cde073c21b866303a214ec012821d062202b45508adf221244b471b510985420a947464aa19542)))) (q (q (ReplayFast.packedGroup 6 0x240e781d1123238cc772883b125b4214744491980ce20042c888778a8a13d4037843d086210dc21d831510722dec5ce8aa10e9a41948d5892d0be60f8c137840105962f0418e8b8a9073038c0768e20904f13d419d48158cde19a42ab47b180a609aa3aec58b0675037603980dd215506e62a9810a815b37fc03781cf03a202b2004c06f039e07440048dff015b421470386df107641c470c8a1303a2073c8428e070e121d748b980ac801301bc033843d039e10c40e89085059600247138709005a06e45098a1920e20f9c114809106fe064c0d281af1c4a388c392c03b22f106e60e881cf210a389c384875d216245cc3f88e391c5e150c71840098e36002407681d1039e421438d81b907ce28643ae90b10fe23a3c00284858a5e17ba0dcc029039e073409a8069032606dc0d280451d0639bc2428e7e812343c4392400981da00a415086df041e20ec4b0896520e20024023893707ce284c048875d0a261f4c3f887a503721ddc76947599c7a3a4c107883b008e010477e8ed50aa6396a392c06d026a03ec71843d187a21d1c3a18ea687a33bf43a58ea2849f011c26141b9837238c476e854b0aa6393a0dcc5430a8a38e42a58e56815b383c3f885431c2102063bb911680df38ac0408eb5015a01bc7558e0b09d206dc09a892707ce41c450c81cf03a2421441c8e81004a1c2410e87590e5a3a5a037c06701023ad4056806f104e073419d8e2b039e074470580eb004a086c10e828314b606262c58110830f131c19d406f830e02b40408eb51c56258c0c48e9700de3af40c98e0b09d2246409a406f883e01ba0c4c963004e064c1f58df91c561cb43d88e730372382c73084e9008a04d41f38a19007a21dc8678e80830f02b40408eb500ce073c0e687250312061c1d883cd07a23a5c49a881512c6093c0228e0a926b19b430781cd104e460c19d4725839e07443928935004a087474b49359ce6020412380ad0e4a073c0e89085004a24d40d28e0a926b0a0c540482789aa138c40fceb1025b1c6c0964725815a020439247b18f6220562748e0a8f631cb44b18e2b0eb228641f38e0b034a04d2392ceb51ce6382c02184e912c6009c01e803b1d02398485d892707ce41c450c8229071a3aec43b88831d7902b60408eb5015a258c40f80271d6638ac033843d0862198c41384d51c16139c2708eb11d5e00f401d852f05963a0473084b30b8e1ec4114896507ce1c9437a87a5102a230241fc1cf039a17d40c4482781023ad40568963004e3acc7158e0b104e462441f89351d55258e384803d1d0124d648c888f1d7924661f38a1910ef1ca43ac483f924e41c441cc03d00763a040188e60904f011c02280431d5e3a5c3598e72903f1c6c03340ad9d66019c15380ac8553073c0e8915e854f1c6c27d812d8a5e12da056c0811d6a37e47158067039e07447588025043608747408e97005e1c2439680ad05521d5c5098a11143241c481583e721d208a4153829d0f62302c2788e0b1d5e27fc2a5812c8f6317242e38e61071a3aea154c6f30eea0aa2056c0811d6a07440e780250de63ac43ba80ad0553135426c84b91d5e18b426940ad9d623ad43ed821b1d02087474b8e2b005e37e4705828301de011452d8069021602ac0fc4081839e074405680250862198c04082a91d650206715821b1d0200bc10e80ad00ce020440f84d509fa3ac48868eaf1c16011c3d880ef124a01a240fc21d1d2e086c74084310e2210dc331843b0972212475d88c1113e221475583e1074e3af41c483b715f1020630780811c15204655c81f116351ec610e8e9700a61ce40e781cd205643ac02884c31ce617540c883b112a10206715821b1d0200bc10e8e97086210f416580ad0eea019c0228ac50102022426a8069124a43ac27989451d5d1dd60e781d1247502b60338e2b087a10c401e82cb0e1a02b23aac7fd0eee31343b8470d8862198c154c897113a2302151c1cf086e10ec0e68189032206f41f040ad807639847058eb3035e02b4705871109aa12ac27e84f31d623abc87f92571d7102b6705803b0cc619b4056852f1f0642e2056ceb31d6213943f540819d661c4433486630ee2203c4088ebf0d963ac435c84e51a21019e218843d05a2019c0568eb71c561ec401e8e81055200ec7308e0b004e089c4b08965126e0f9c1518eb501023ac428c80ef09ce0244004806881033ad4740822712ca0f9c10b8e0b09f61c343928eaf0946011c270877500d204a404089188e4b24b440f470d9d6a3a04113907114261c347058725104e138475785431d721f543aa48279d020aa470581cf039a1dd466d8193032e425c0c38e72903f15147398e4901b2201a3d8c03b1cc2382c01e8e81004e3acc0d787b109be13947578eb10a8a392402080d9044e257c03247b19c1600ec7308eb3035e00f474087758f62089a056c067015a1dd23f5c1cd06751dd671b8027007a00ec87a8e8d1c2e39ac07687750fd63b8c4038e7b103e3ba44ee895d2056209c09a806509c2011476886b31d41209e0e781cd032606b48c881891d8e0ec42fa83cd1da22544750481f804e201c73d8c331da2011c4b148078086065c03247eb835e04d403a84df09ca395476885451db51dd671b892720e243a436f82bb0e1e3ba476388991de91c16218843b1aaa33740998adf1a62104c1d246e380e6) (q (ReplayFast.packedGroup 6 0x268407681cf03a2139471990850db2269c61981511c72388c712819707b5045e0378075134203b40e781d10052045c842819b1d3639fc2728e9d134e30cc72f8e710086065c18488971d49066e03780751342045c07686d9005201140cd8edd09ca3b942be90a71866019477e8e7d124a1cdc1de8fc28db310c421e81d1039e421416580ed0e7e01d40378067086e1ff42a980af02160c3c140841b09c515f677289a7186639b40cb8e7c833710f40e880750cde19a421b81cd0f4e0c440cd855c87b7011467b85f6837320f441a88851181045e0378075134203b4033843d039e10c4334843703a2421427982cb022e06e402280431d363a8c73f8e710fc60a844898d5111be3a9c4078d5311923aa20dcc1d1039e42140148069124a24a45108989135e06e474d8ea31cfe1f8c15081390afa0cdc6a886d90dae203c3d788e71d5106e60148069124a40ac0e881cf210a17dc74782a10272336c387828111323bea08bc4f30e7e1ff42a980af02160a0420d86e281db01d4004806f087a073c21881d11c6a385476c8e9f01da045c775908505963a2c14182a103722dca08bc04501da073c0e887e305be17dc4b5898906660a848428e8a80eb045c00483db1c2a01bc71a80ed00ea3bac21e81cf086210dc0e88545062a394c171908505963a2c1508107170504a60838b74822f00241ed8e1500de38d4076802900ea3bac033843d039e10c421b81d11d9e011c08b82d70622087438d90850a5e00941658e8b00760a8473481290e523b8426f90bb012224a4777898910fa0ccc3f08ef0846b073c01c839b037e050a08bc00907b6385403a8eeb046a0874398806f1c6a03b40148067087a073c21881d10e3642142978025059600ec0948729022e3b82394c4fb0eb104a67348e8b0542085c02384a301da00a4218843b1dda0eb4387838d0612471c698812912ba021c007423580ea00241ed8eeb00de38d421e81cf0862074474f908505963a2c14182a104691c0e7148ea31d32037472343db87b6019a375cd4703e631e2371d03f178117ce33786690ac1138e27184f517120c845e544f5863a0c945c944e397062e941958b9a87b71c44331866d0a5e13f415e84b30e1a3e0a1d1c89f1132230203ac06700ea12120a8c02d0052389a095c03907450246023910107b501d6218843d22520b2a004c067087a073c21881d10122002484282cb0909002603380910eee002426a806f087a073c218843b0cda074438d9085059601d46ff8e071c220a8401786df09b2138c07a89611c1e384c49b87450aa647d4700810b0be61b8c52e85130e0212cc421883480eb10c421e81d1039e002484282cb0122135403781cd09d2139c27089a11dae38c48d180051d96085c15086df0aa647d44ae89650216393c2fa83e714be2d7403980411cee054403a4091839e07448428091001201bc0e881cd025637fc70c8e071c221f7415086df01ea25844c4910f0666380416b819b82220352095c1cf03a213a427384e113423b5c71891a31dba001476587dd05421b7c4b0896513120f9c19982df1d36087435980251cee00ec4038e648123002426a806f00ce10f421891290596066c27484e1012238cc7138e2f005a1c6c29782bd0966151471185c71072388471d80410612064c0cb89a2812300a407680ad01223a3c36f852f057a259473683e71f6502462a287dd01223a240958e5081231f742a2843108761c6c153852f007612cc2e383ad01223974720812b85421b7c3c6910e812310f421b8545062a03b401484f505423914039804105c6023c6b2812b025e0242095c08f02562bc4579891489eb1f7401484f520e21b7c722807300820b8c56e8ae11a4604ac48a44f581da00a44938987100e443c1998e430d662a82056c66f0cd2198c3368f59015a3b4a0cdd12900de37fc70c8e07015b1f74393870922061b7a048c92700c90026894872900de02b404887dd0012389c71c802d0a8638bc0cd9104890b1c6c242419b8dd620e2004c06f0e5202b4004802901da296c03781cd104e20fa048c729033601bc056800900ce024401480ed0e0620ec27a883f943e3a2227ac431087a0b2c2a184f510ee354404785851bc51c0e3958047079201a474483e714321d5c38187071d2213ec29787598b8e12ca048ce331c4e1c2401680911c5e1cac02390a0812301bc2a18e3910ee1c9c06b87570e160242394c06f015a00244d0883f1c6638c43f889352252389c384802d01220f9c50c87570e4e1ca471c87590be613c48fa483f839e0744842806f015a2684004898b1076246441f8a1e923301bc05689a1131620ec0048a111d11066e03780ad001224644d0819b005224b48948a5ba20a20ee3a8866f0cd2198c3368f59041e20ec022804100863b4c74c8e4d1cea012485a83cd051124b6056806f001224640cd81cf03a228444968a1f841e20ec0208ee50aa63942508c1cd09e20cea506c085001d20fe36f820f10762594020804307ce04d40c9883f1cfa154c721419b93421f4c71989352252389c016809107ce28640cd4091812201a40c98043134720fc7124935839e07448428934934303ec0768e30923302b4037891901ee019c40087d300de19bc33486630cda44a449a898b1eb220ec769498b8052441249ace271c5e0f2602383c89233019c400806f015a) (ReplayFast.packedGroup 6 0x1d0c15d87772372386c3839056857709bc7088e0b1bfe1cbc337843d0862198c1688e170a760a9428c87ac84df00240178e0100ae3824705872f1bfe06fc16f85471c3106fe70080571c1638541378287018606fa13bce051c12383c3348437087619b470e83e90c1a17741de8d6c837f380413780571c1200fc02c8e0f0e7209344b58989037e385c4b490710dbe381c38e801104ee0a6c122839b091d09de70080571c1200fc02c8e0f0e7209344b5898900aa38140e6833306621fc43f784831c22387c382822b03e2082c1018b6d168228ec3648b6b0bb2384a137c0571c1200fc02c8e0f0e7209344b58989037e385c00881cd0eb20cc413780c121e509be0e681f118cd00be004802f1c1e01747028e0b00be382416e8437015610f418787ae837f0a943f38332805f02ac3378669097a156436d874d0f1a384c2518dff00e60024008843d086210ec017826f0e460a9c27d84b923620b442e483a9048900be004805b1c0a37fc705803f0022381c0178e03037e1c3414441bf839e06fc8ec402f805e0a8410b8115001e257436f82bb1c2a09dc70646db80121d3402d8e050156382c0e681070db51d6614d87588f5f02ac39781cd020e076c5af478d81561cbc00481070f1a016c3a6c74d1c111e3630784bd0cd219b40e68e050c0a076c2ec8b6a8eb30a8465d8e068e9b002470587391bfe01cc397803f1f791cbe3978e2b01d6382a397c0f701e237fa382c1cd171207c45ae46e3a0c62f2236cc6f3004916c6480849c8afb073454f81ed15010e8e33786690cc619b471782a11eb10b0e72982dd1d3d06e673f8a351d1503b647588c0810b19bc25e911e80eb10f421b81d1039a03542a9831080df12f440a400980ea06e470880851d96011c112806f134238c400482c30cde19a42ab85590afa218474d83a301da00122bec075010a06e4708806f001215f41614225839e07448428150837306e4289806f001201d404282c300ce19bc21e81cf086219a40e8908505961b8a0dcc1cf03a208940dc90851c0d0e8e1388048837310c421e8223059608946ff806f0542019c0048075010a0b0c38881cf03a216c470188150eee1ff439d9259037200ec1d1802509522b140a2814b08260a022d8c08500ea19bc3348557086210f411182cb1bfe01bc1508067001201d404282c30e22073c0e887770ffa1cec92c81b9074612a427f84ab1c2600945768ae90fe616c470f88b31c350e8e21886630ee20e8c140422580de002403a8085058608942bec70d0f15089603780751342002404282c3044a38bc0e781d10afa4214713457d808e019c388806f005a01a4492892921d626bc2bd8e390eee06e44a28e28844b01d42be806f0db210c421e822305962684042822515ce353401d84ad0e0a1cbc7314225886210f411182cb00de01d44d081cf03a20894012811114b90896218843d04460b2c037802900ea2684042803b095612c46a7872f1cc604c4099806d12be0892397c029008e03b236cc06f00ea002404282c300ce19bc33486630cda44a47ac80470052268438889ff00d23a3c492877721d61cba2bdc7e30af515f62be892521d601bc150807500ce002404282c30e221b644ff91291d1e1ddc397c1b9128a39fa0dcc4310cc610ec33681b9222d1b8e92c85568db30a840e781d1210a3a122bec06f054201d44d08009010a0b0c2be8047008a010c74c8e851cea244445c80391d82398c0d6806c8afb01bc0148075134201a219bce8f1d920e7c73642c39c6a385476c8ecf1342011c26d8029039e07448428e8b01db483409c4085801203b40428e3503a2073c10e80250076074c7344269907a2302042c1d1039e03b410e802500ce10f4218843b0cda1c4404287770ffa445c134827105961e9425591ab10ca03d2134c7110eee445c21d866d246e219c07ac83d1069021627987eb00de01d403380ed086210f40e881cf210a0b2c07a89a1043a009401d8027010a38c47138e2309ca38cc6198e250086065c18487e8810b19a433784f30aba46ac0e881cf043a009401d9085004e10c421d8085000a399415082691dae06bc16188b9074a3b0c1c38b85183603240bd885e858709a476b81af0cd219b473b860700860c2443f8ede84d330cc73b8043032e0c2444b8ede810b13cc8d581d1039e0874012803b210a10c421d84e5010a217c8ed8277074a09a47448e671d8a0a840d68387183605ec0e34269886e10ec8538c3307c5021627991ab03a2073c84280c9010a3a3c2be8ee5054218e45a2408585ae07440e7821d004a00ec84280270cd210dc3f1826905423a2472e90a71866237c7498e6f0086045404288c9113a3a52042ca7b058629e45138085123509a65c9876b16e503d6334866f09e615748d581d1039e0874012803b210a009c3a68dff1c22386439780f50fc60a8413491db246e02bc064880f203a21cc70f8b9511923872134ce03086210ec13b8e0d074a0aec1c389611a6a26244078337090e387a076c07500de073c0e880ed1bfe384470480f50db2386416f87330fc64214703802f05420ccc4c3898520e2288413490e88db303b46ff806f00ea384407a86d8822f1c4421d866d0eee1c0444c888d106903b607681171c52011403780751342073c0e890850db2054471c819b80d244442fb40ed822e38a403a8e3100de))) (q (ReplayFast.packedGroup 6 0x87475081210e0a154c73d83db1de5048602280ef1d1a00b40188e37087a10c418d82cd013e035c0e6833b00d213cc1f38ee91432048208dc031006e38da08bc0311c6e073c0e88ed1022e3a8410e80570291045e0188e37087a03bc218831b059a045c04fc1d1006e027a08bc0ef1d1a035c70b802d09b62182077c1cf03a242140af80ef1d4200c471b803502363b4439181171cf601540c38e551c2e3adc4a280e5057e271c120892f04f201b40d88ec6822f046c2b1866f0cd215640188e37006a074408b8eb701fe0afc04f41179c2e053c0778ea102363b4401f815f0ac6073407d811713ea3bdc0fc8153067507e60ce806c82a703bc750811b1da2057c39c892507ce43ac50c81531dd2220c3f887570e0e3bd20c3c11b1da2057c0778ea100aa28f472a411b80ba39ec02c8e551c2e00fc0af80ef1d4200c471b843d086e07340c3811b057e3adc18782dd18ce339c27884cd1dc633a40d281611275061e72a80e51cf6057c0778ea1006238dc01a81871dd21cb48898ec704f23adc16e89fb0fe225ac4b7898907ce0ccc034829b0056251c1cd8e6a830f39ec72a8ea1087a10dc21d84f304f609f475b830f1d8e0f7c16e83b51ad5057e0778ea1006238dc01a84d5225200fc70b84db09ce13943828ed11dd23b8c73d8059134e46c472a8e6b01ca00ac0af827d100e013c763415f8e2e10c421d813591460ea412140ef8ac619bc33490e1006238dc06fc0351221021e0e781d1004900c62b1807f01be395401880ef010e3a8402b806704da0b1a077c0310ac619bc331807f0a76135483940878062385c07780df1caa158c0e781d1026a3ba48428029008a01a449290eb2056249c12382190cde198c03f853b039a016402a8ed11cf6045c251873912a2130c13e816102be31c40438914826b00c406f8e550ac619bc331807f0a76073c0e88751210a41cc24580590c7e140a018ce17005203bc06f8dfb1d1a061c77484e70e1200c475080450a8201a410781f880633a3470b81871dd2139c06f8e5500fe158c0e781d1043a015c03382c704e63b1c0d88135124e41c401886e91cd50b1e17d8057145e1b6a0c3c0df1caa01fc0c38ea1116e015c0044187830e1c5470b85630cde198c03f853b0cd210ec33684d509b613941de84b721723b4477190170022005c39f90a70b8e2b420c3ce17008a00a407781cd00d22494875833b02a713cc4a28ed081bf385c05585630cde01fc334818701be437c00440df8156158c33786690aba1b9476381870052037c039807f039e0ef40a9826d04ea152c7468ee9124e1c24838822909ee00c41bf8ef51cd600ec163415385fa010451783e900b63b4473d84a30346054a372c1870156158c33786690aba09cc05585630cde19a417e83e90ab1061e750804101be01cc03f824b1de60ef42a59111030d0ef62b1866f0cc614ec26a84db09ce13947688ee91dc61c548ee90b9002218b48fa418780e6037c0208ea1030e39ec10c80290a96249c49283e721d6056c50c894505ba3b4475b83bd230a462c3728ee9122a045473585630cde198c03f853b0e2a00ec8ee43bd8ac619bc331807f0a760ed412483bd1d8e00344468ee90e6e43f474647378cc619b413c9073007a1c8c24584f10bd2090c1cd85d2830f3a8402087050a96249487589451da21cdc81591850762061a39bc72d0e6e3ba477b84f312251c1626d84e709ca3b447748c331dc5061e49290eb039e07344a28ed100ba061c0c8424b85d21ccc51f415b84324894815824d049602c4372815b001d1b8e26d87d68dbf07cc65346db8cde19a41f485568bbb341c262c1f118e50a960e682a5039a1b8a24bc1ed16d90f6e0ce83da891f3ad42708eae890f2a240f68aac87d3017c8ed42a5841607c45b64277839e4762137c72f039a2d6c13781f316f909be3ff86690cc61b42113c66f0cd215720dfc4871c7d045e7508e7b1da23b1c76d873909b6444a017c1bf04ee1dac004802f1c02015c70480551c0a06fc13b822704fa38341da8dff1c16045c70b82a5086210f4168843b086e0f7c3978b870182349469e8325092e34e2113c277001200bc7008057037e045c70b8dff00b2383c70480551c0a381c140822712ba40ac137895084ef0024008802f1c02015c0df8431087a045c1688e171bfe01647078e0900aa38148d28e07044e2574815839712a23834137c3bd111a387208bc1bf001200bc700805900ae382402a8e0b087a10dc13781171c320c4416f87e104ee221470f4117837e00240178e01022e015470280571c1201647078e0d076a0e5c4b789c50e7200fc8f884c509aa176415d8e1284df06fc004802f1c02016470780571c121ce402a8e051bfe382c397803f002219a421b843b0cda0fa415087591c0e09f470683df076a123c3fe826f1c2618142ec8dba891f3824705843d086e386418882df137e35c4243880f1c3d045e00e873b022d0fa60df8009005e380402a8e0500ae382402c8e0f1c161cbc01f86690cda0cc470c87fd04de384c30285d901862fa2137c1bf00120aec26a826e86630b7c90585f685771c4400e843b0cda1cec3aa426f837e00240178e0100aa381402b8e0900b2383c4fa888b1c3906fe004802f1c02016470780571c121ce402a8e051bfe382c397801d1c2a06fc16f8e1904de384426c89f51c3a) (q (ReplayFast.packedGroup 6 0x19a40ce855c815f393c73b8e311d3606b4014807305ba02ba0cec01d00621ddc38e87450e02016402e805f007e1fc40ce8e471c863884396802900d224941f3902b1432469c3ab8e5b0e0e20ac72c419d80ba017c3348663039a06b4492902b146a39c419d81db033a13c45a086cd08320a920d6c06d0a96044a0b1c4370012016421e805f061e017400e80311d2e392475a8e2b1ce63ac4396802909ce487c2a58eb9124a0f9c3bb8745205628648d38ebd23723aec38387570fa61fb43e888d51d7d055600480590e5e055475a81ad1d62089c2738162835b38ac00480591c92017c74b803f0062061c2ff85431d71061e26a815f8a5e41ca0aac00900b2017c397815505862a840af816380b2132c2a1810b16f5057e55084e70a863a6c16e8e4e82ab10dc0048059087a017c187872f0251050e3818e96826b132c0304105806a041208dc71b1d1213a410e866f039e19a4331866d03a200ec0a480251eb2016c3958e6f034a176402889c313e641fc60584bb0a5e140a089c19d1c49041638e82c90481036610482a4810714cc89c406b83de2ae2033d13d21c9019640987110f49013e0e781d10db100c602784d500623b6c21e81cf0862074427e84ef09f63ba47688ee31c2e1cac0328e370a62039401b80a701ae04040828e551d6e0b340d9908500da249481590eb146a0144750805b1cf501960188edb009e385c27d8ee300ce39ac0d780651d1a1c8c01e81d1039e421401484ef1da2011c27e8ee90e5613540e6806b124a0f9c81590eb1432093c02889390baa39ec77a805500b639547508a3512a23adc1d885e90396062a033c0651d1a00f40188edb009e385c01484ef1da2011c27d8ee309fa3ba426a81cf00ce01ac1f38a191272058c77a4067807a00c476d804f1c2e13ec77181cf032606dc0a1839b1d8d019670b802900ca39ac01d80311db6013c70b802900ca39ac27e8ee90e1213bc768872b09f63b8c26a80671dea24e45098083140241c473d819305aa08a2033c0651cd600c476d804f1c2e13f4774870909de3b440e785d1028a064c500406580623b6c0278e1709fa3ba438484ef1da213ec77181af1401013e0188edb00ce00443f5804f1caa016402a8ed11c2e39ec27084df1dd23b8c0b38715134e46c471b84b91cd63bd408d80290b5e04540cb8e8d0e1e0e340aa404f82263a843f58067007e00440188edb00ca39ec02e8e171da2138426f8ee91dc6059c4d391b11c6e00a406c811b1146013a08dc9a70e2a059c218843b026a10f4218843b04f609f416883a9128d0196033801100623b6c0328e17005a00a47468e370e46216a032c0311db6057c033803f00623b6c08d80e51c6e01cc0ed8e1700ca3ec4492406580ce00fc00880648237046c0898067002200c476d81ad030d019603288070326069473582771dc506b60b3885b020a1c8c141418780ce00fc70b819d00ca249491281db060e38da08dc11b1c2d057e06b80e501b638da08dc0311db6046c06b80d901ca38da08dc1cd21c6046c0188edb0862198c0828e3703a639ac0a9c9331189046e05581131d4210f421b81cd1d6e0c3c16e81db18cd044e3f58067007e00440188edb086210ec02b805f00b639547688e171cf6138426f8ee91dc6059c38a8741134e46c471b84b71cd63bd401480d9032e044c45187711d8e0ea42cc838b16ed044e13883091d1903be014854b00e602be0ad892480cf385c0578ee903a2073c08d8025043a3a84396811301de019c0188edb008a057c72a85451da213840a9415f83a2073c08d8025043a3a8408980ef1c6e02bc77480311db610f421b80ab01b229ac2708ed10a863bcc18c82e914c1054e0e881cd01aa0b5c17d9123146e3a8208dc03b1cd603bc0e98e36822703bc71b80311db6044c01d81d31cd5045e38f87288227073c0e880250de6161425b40ef80623b6c21e81cf086207440778105210a00dc298811681df00c476d80e5806e14c489c40af80623b6c0b380311db638dc03380e51da215142a18e551de601cc70b80d9008202bc13a824b1d4102be0188edb0e7e019c40c80ae81cb073419d8067097a03bc75080531c6e385c11284df1dc6269c45180e481df19bc33488b723ca1582072c1d1039e4214075804f9d1a39ac76381ad00ca249c4929071205613dc90c8ef511023bda018c0311c6e00dc0898e5501de3a346fd8e17005a0394020811b02923a840a98ec7009e01a4493892503aa41c48158ee909ee486477a887f1ded013e0a98ec7006238dc01b811b02923a8470b81131caa010407280ef1d1a00b427384e50e0a3ba47718e7b0e2a46dc0d18e6b009e01920a9ce1702a6139c2728ee911463b8a0a9c0311c6e00dc08d81491d42385c0a981131caa010407280ef1d1a00b46fd8069243e07547798ee90e8a202413f80ae8237044c08d4153822603bc0188e370ac610f421882cd021e027a0a4c1cf03a2087402f8024823719a433785630ab1045e16680a68227046c0188e37022e3adc07f85630242015c7508ed11c2e136c0778e8d005a1ce408941218cde19a40e881cd01aa0c042ab411b806238dc01b81171d6e03fc04f81cf03a2073402c80d5004a1dd4180833f06723bcc0578ee90fb62b5a08bc0ef1d1a00c471b843d039e10c40e8831b059a027c06b8e17005a045c02c811b004a) (ReplayFast.packedGroup 6 0x2c47d780418aa60372001c00f0062000c0288041004e00b401580ef0086158c29c81d1014e0b2472e871b0bfa12ec2e48502808700c40e88539020a029c16480071cba1c6c25d82a70ba23a2408d8e910372441c49c40418062074401b804101ae02d2020c043006e441401881d11d9614cc0418101014e393414d82c900823a14034895f13b9010e01b80fb0226249c034806d008e011402080431c9a3a6473a823d079a06c47604113a0e203ec2b180310cde19a4331866d03a21c6c29c85fd0976029c28185c705360b244ee8f591d22011c395870700d21c2c8e5405180620744757804700a20184034892707ce41c450c81130a72029c4b19172822700c414d82c913ba3a02030c1d100c102d629c80a08007003c001805181ae00c429c80372271000e0078051043a02d400191051da61c9c3ee8031039e074401b802501de00fc28041058a72074406e80a1014e040416480048007087401881cf03a2009c001802d016203bc85580dd00ae0092077c66f0cd2198c33681d1015a3d62058c1d1016103760e880ad1c8902d6007803103a2057c030c02701690146007803103a2014439680611d5e037489780b5805a02b4740406180a21cb400780611da602d406ec027225d02d60308dfd008a01fc01881d1016a14cc04180a702020b2472b8e8f005a075403440b580c23b4c01881d11dba1fc41e480b19d1e02b616480a38a72029a030c72d008a0bd2028c00f0062074474b8e991d46011c3ee83c91cfe1c7408282c9006a0a1c12280a7073a14cc7528e9b0e0e028a007c03100121cbc008803f01de003c02b805500c202b405880b51c523a647388ea300521cac4ff80691d3624948758051054e3a7205ac009001e015c030803101de02b40588055007e1cbc39680dd005238ac7178e25016a38e43d891130e0e38b44418e3a81bb1cb4004803f0e5e01a4492902b1d0e037416f912f1d5d0376396872f225e3b4a058c009007e1cbc75a8e351d3e3bac014819a815b002400880ad0162067476740b189c20372030c00f0a8e0024007805701de1cbc0ae80611d9e38d474f802910c10186077800f0162057408980310eee002402a8057003a1cbc218866300c21cac8978029016a1d0c10b406181de002401f872f1d5e3b2c3f880608227002402a8057007e0b5c060820f1d9e3a640898e86841f002401f872f0946083c71a8e9f00521ce490a420f801200fc397822502263a1c74b8e291ce2083c3f880291cfe2dfc53b8bd700d20a1c2818925125208d44c48e5f066604545064113801200fc397896f07ce01a40368029022508967188e9b00524494743415d8dc63b642708eca816b38d47128e291c7a13844fa40b1806220043e98009001e015402b80ef007e1cbc0e68061016200a401581511c6a38947148e2309c21cac8898e2d046a140c19d40b18e5e002401f80ef001e015c3e980311002018400880b1033a218474f40619d9e38bc765802909ce0f12007c0ef001200fc39780310cde19a4007871d00c23b3c7578e4d1c5e01cc06e854b124a40ac9128a351d3202d416b82e31da61ddc3a3911702ba32743bb801d0862198c0d6c217030f19a421b843b0cda20d445988da81bb139c0c38eca80c3002401f872f00c2138439580dd00b6142c39584e11c42449c0d640dd89c2002401f80b1005238ac7108a391c5102c639584e10e5e44ba030c009007e004439780311d6a38d47298029033a01a4492902b00c239e402d8e9f0e7227e2030c0311d6a394c71a80090022067406e8eeb0eee1cbc01f802900d2249487580ef003a10c4331814f13c60184777874701620b5c10bc12902990576400855882531ddc46a87ff0fa102c60188011033a00fc0148069124a4894314400f81de002401f872f006210f421b81cd223605440568069124e249483890eb044a128c09482d7061e097c18a805b04aa003c75a8e8b1c6a394c73c821702720a8403989150dae31940ae84c2801f128c3978009007e05440348925244a43ac88d872b0986089c7228e271cde01cc058815d02c22b2c00742278e5e002401f8069124a43ac39584c3094648944938217044e39247158e7300e624540ae80b0844f0f24018820f0fe2121471842259d9e3abc1d189dd1d0904a6094872f02a200c407780ad220a0024141825d00b61cbc01f8151006203bc0568069124a43ac00e8eb51d1638d47298e79027203744f1870f1dd63bbc0fcd03d1dd902b688d80090022123c05684e1033b067426d8ed8815b3b3c71784e71d961214056419d89c2137c1538ee0825303bc09485f282c739144b88e8e82bf123c7578eb51d721c9c897412981de05443978129091e3abc8828eb4825303bc84f803110021cbc094911b0e5e041c0ce40ef8e5e0024018843d086e017c02c830f01de446c141815f0216058c1138b7504de06765b9832116fd057e00480110062056e277812c82ab1ccc2fb824d05d23922077c03101de13bc0af40ef8012017c0aa828700b2017401f80110e5e042c0b180ef02b6394c2738e4e82b71354018819d09ce13a473b8e311d36302c76b802900e60b742e4815b1cca2494403419d9c6a39e474f82c31db200a403984e502b63b844928235100e39a2077c05900ba017c01f819d1c6a39e47298e9f058603ba0cec03f00be017402c80af0cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa408080828053000401380591c1e003c70980551c0a176402b8e090e7219a43368605007e382c01886631c22135c85b918713ea38644e389c51c3a130450c874304a20e5c16b8e0d0252220c3658e1f1c361ae449c8d191bca1dbc70a4027801e0004709802f039a00a48ab82d7008238440158e0900ea383c26b80268057010401480a300550106014800101ca00ba015c001005e19bc33480510aad00a600780011c2600bc33486630202384436686bb039e07440e68037210a009410e8ad515720a040f881ed1636106454b400f800200c400785fd005d009e0298042801f000401780310e3600dc29c863f09750006018800101ba003c013870d02261e2a013c0dd000200c4337843d0cd210dc0a48029001201641878027025a1572014c00f09aa17f4018400f8062000406e81130cde19a40238557008e00c4000800f00521d0410e80dd0e221ddc08d8700805300ac023800f01ba00c4014822301dd00a6023802b1d3201140208ecb01f6003c06e803100021c44742802d00d2249481585f71da61ddc39d85fd02361c0476580dd006200043888669039a14e425d84ff22ee00a47664047820a003a014c1b30d762a5c56a8ab9050207c420c8b1a804f007439f8026801f003c020802b00121cbc01f801d006200043888e2f005201a4492902b213e015c74c85f71da61ddc3fe873b0e020454030400f81ba010401580090e5e011c007803100021c448ee4047807e3b2c0a4805d00b202ba007c51300120074397804101ba00c40008711087a10dc03680470e7e052402c830f02162e740078aa0808f002401f872f0056010400080311c5e02440148069125226bc023406d8a26002401f872f00560104000803109e638bc0148069125226bc06880478af63b4a015c04101ba000401881cf097a011c03780290056044c03980090e5e05447118e31134e0e7c7198e2d036e01b44928929125643ac4d7908723ce38f439e80ad0916052c289837f0af638e40aa81bf07f102b6000807300de00a40158e23134e38cc023872f02a20e7c71681b700da249487591e71c7a1cf449589f3205600c406e81131c62002425e80410b5e189c31585d90d72389471f805500b6055407140738062000406e806f022600b4020871100e6001407d85fd09fe14e474484bb0b5e06cc35d806d208224aa039c03101ba0744056406f81ba0004018811300e601ba051c1d1039a0c2c02b80d480e703740398031000202d402380d700d2249c83884bd02361c440e88861225e1b5c05180310eee0a6c16490e9222e39fa09cc1cd0eb902d60e880b482371cec3fe87770dfe0aa408a809100c2162c0414073806200040688072822b1ddc2188663030e23540a640d180120074388873b0eee1c0421d866d01ea007439d87770862198c442814c80e7011c39780691256421c49290eb2056249c00484a30082037401880010e2219bc21e8669086e198c33680d1062a038c3a0805b225e1b5c37387311c7241d473e813900e6058c48a827105fe0454132837f066e0ec40d183f481a31cbc004805701a1038e25e814315420942068c861225e1cc47514091803a1c4421e84370eee1ff439d87010ee202443e880610a8e095418740918cd210dc21d866d10c6236c448883480c319bc33480d10fa10106018811b008213fc0004041825a3ac401880dd00823abc07180010862198c759806100121cbc715801d005227fc0488eb91d7a1ddc39d814d02ab19bc334812901a303442ac4061806203740208eaf01c6011c0e880610a72029c89c829b0592035c7408069124e41c490690e8825b00c406e81130001046e06e80411d5e038c3f5411389fa04b2071c4d509b6207a020c0dd0062038c0208eb309ca056c75840e381c6016472480dd02923a5c02280010062044c75984f905763ae42ff81551c5625bc03083e7243e01a475880d70105044e07180591c9203740a4805d1ce63a5c0228219039a0694082872f1c5601b401480730bfe249c75c8543021613442658bd316ca29b483341058002487401840e3800200c490e800881bb004401b800880871ce467f40418e1a0002013c711001f10c433187770ffa1c040d687d0800f04cc0988b48800300c40078001000713542fe40018002003c75a8031039e074438d80370a7217f425d80a722720a6c16480d71d1600b40018e9f043a05240128ecf007e015c02d80691ca639e4493892520e243ac874897113c61c3c7758eef07a207e2001c02d01ae01140348927124a41c481590e90bee1b5c3878eeb13f23bb472985c70202154c2814001801e00c40e8800300020104013802d0a72029c05882c9000d01060008003001e010c02880408087003c001804300a300dc0a44043801e000c00080510062073c0e890850162001476e8eb11d361c2402140b18e3628c2028c031002200fc02f805902b63ac40288e9a8083150c74d80450082150c2a980519c9e038c89289fa8087011413540418a863ac2000c00f006e003c018853900060524000800f0062073c0e880a722720a6c16480d7050601044ee896507ce01a4036803f032615f40124041a272035c01881d1014e0b2414d81491d0239fc3f88045066201a47478925205627ec02040018006003c01881d10002009c0168061029203ec3f88539014e0a6c1648e7f0662) (ReplayFast.packedGroup 6 0x1b9a385c45d08d6377a384c0d708360d92383c99108511c1627c8d6f08ce3632381c45107a10e161c282aa86f31dbc143410186f20402182c641115d01ee182807a8dd3118c3d58c6e8dcf25244a7860b12ee1b962138381055510962338857228e03ea178c379087d0bb6178842505d91b8e41b88a88db7168c8c046d78c8222a2366c34908e2126235cc2d1059a00d48e2450788aa141a019c03500660e92359c0891a8d19be2388349016919a622a84111ffd195e238815c855b110c1564241a1aa0902328c3a900720e9a31fc24b117d0a8611882a08c571154429868911890c261848d068c5303ec6eb4215842a351c1968ddc8bd33f0418944c38ebe130a120c3a50bd2090215fc649057d189e42b88d28c4706040be802487eb0fd402d830e87eb0fd418a45ff8d1603b622a884b01d9010e345879b00850666044808b1aad01ee03d81988bef0c0c2ef45f38b5619c22f4c3a50e420ea217ac6ab05e9135e28485830aba1ee426b4229845217a46bd424b874e1c7412545ef936614822e8c68b0ba117a6191831f1a8d17463cd88c48b8f09bc158457d8ece0a12071c46b12f6038a153c13b054d133623a84cc8af718b4811454f858a152e01b91648a831a9c0f545398c921da44574535920a126a294c46b0a171eac17744ff8d5641da27ec4cf0aad13e6231846b1b7d13de355903089eb1dac41244f388e64142277c589057d135e2c1855d0f7e46ca266c8f90545132e0f48cd089871d2c45344c18ade0c9c23587ab0c450f3e3e383ce897f04c46e8448f82e23c7a1fcc1e919590fd63e6922b061d0fa60bb879887cf432c6e843db909621721e8c47309350f3e3e58844879b114c42887a1117d0f260658f1e878f16a4432884104990f163c89228877b18e430443b5a1a2015481243b3a03e03ea1d8c65d0cc215821d1c5090ac10b961d982e4873f131c3518556846b1a8c11a439d949603ea1cdc6a900da011c46e4397932a2522172c463076e0b948b1426782e6099c04242bb8d56434415d902484cf0f8c3a5826700ae078a1c6c63903910e2e237849a847308e40374337869a127a199c86d010d0cc634a816285ff0cfc147847d05fd0c6630a9042861719a446d4309982a0fc467e42618d5a1204130430788aa238428342ff8f8a418217ec45511fa0a0a17ac43306ea032c81242df8f3a23f404142d58e921c02164c6a302510b1e3a1887a84ff192413f42c391d6063a15fc7690a050aee0b580ca806302a43db803085530a5c6284235846a1812113c2270e960c42153c23107550a9621a82d285471f0c13842a182760e92141c79b218506f60de90d084ff1dbc457427d898e156a13dc179099a182213cc5690a3d034e0ba80d284ef0a4c21f427588a608e442683a684e726cc28f40e381c60baa067c1711051032e06780ca84e31aa446e4237846e04ec1d5426f92ee253a135c05b04cd09960b980d284c327f402b904a84a310e421783a6849f4344823818c849b0ddc41a424b874e0ea401c824084872cdc38042358cd6155a113c311044e0c52114c323065234aa113c0572455089647980728433007c0c6421791c2063a10ac32f06523572107c6ad0902237a0fcc8f3031d07563d382ea837f09841f041b986e6056a0dbc86710e21c020d6c7b90f7e1c020d2c22b0511068e351855c833b1eec3e08700833711ac643409191ca02420b3c6510cad058e2358c2c81a311cc06840ad8d1e02b20afc32309e90576228900682b7114c3da4155823e0f1a085c699021503ee23380fa81df1a74077408388aa020a036c6a900d901a6341806881b31abc06c415188a232da0a1c685148104fe02e86b2827311cc52140d38d56034a017c71d005d04b601e914c8253017c8d5411b807a251a08ac4732115044e83985fd0595042e23688ce820b04fc42983a88203094c8b040fb8d2a12fa077c5090b021572069c47d01a607aa074c8f3015103960c28fb881c7407c46683bb0c150376063810881a30d4c24e40b5920a416a058c6ab015f031c81240ad8c22410a051c4770429024623087ab064a1b72043c6ad0902236a042c17308f20f7a041c84b117d01d62288473200d01ce3e180a880df114c2a783a680db1f2c43488d680d314242c0853a80c321ac454405990d6235a028c057229d01363d190c2808f1f1c38040438b060b12020c76b103900fe43492328063120435680a911b61ef4919402f806a0b24122402b8a5214d433840298e320202013c02d0e122802007c05d122617d4151400383e23722000c031000200bc0078003243a383a001c003004e0212007c0010006003c01780310052140c2fe40298002000c7088e151c161fc40138e0101d200bc01881d10052052470482dd146a25ac29c8989014e0a6c1994029806e00ba001c001004e10dc01490af000600bc01b80868053000401781670002009c0178031005200ac0588e0e805719bc3348d008053000470a8029000600bc0188533004e38040078e130cd210dc3bb85430e8e20043e88e0f04ce419402684dd0e56448c4e28a191272386c38c85ef059222cc14483cf11b500a600080271c02003c7098e0b0062382402580291c1e00ac70a84dd147100ae0008167005d00a6058802e800700040178031000600040178031002204e40414027800200bc01880270022)) (q (ReplayFast.packedGroup 6 0x87414243ad88660eb241fc21b107d00ce01980a690db0264012486186ea46ba42dc20b04122f0242cc20b04122de2107c6a9041e120448990d09087082c421485183e62ab2426c1370321210e0f98c6c8db31b6425d483f843a0a0236fc20b0dbd20ee0f9820b040a2fea41cc71b096520ae1048bb4902f04ec09b80ca902b1abc10590c5040a2d2a409c209041641723ffc7ff19ca205466c47ff90261ffa40ac31f16f1158633585608fff1ffc5ba481386520c8c66b4219803208623ffc31d16e51cde1a781070a8e0442206c40b0ec61032394c0c721191c8e00d801102951c2e063908e8e131a5c0b081dc8e0b32d44ba81628dab1a2435484a1117a230c869842b0f9623722e3c6890e450ede03686a9076e1e4c250457988f202c222fc46108be334a214c0c714390ede39587370856236a0a6c14d076e171c057847502ba1b9a1dbc3b7029a33ca1dbc6d5029a0edc4eb80af0dcd0ede0a68d21029a1b54057857906360d4c1a38d1f0dce1c144588c7319be33ac67e869908920a343d5836f0a2e1f842148d19149625f44c888d305d621541db841d0c7222a42288757106e1ca468b47038c8204f40e546e798e607b460a46d5829a171e01c8b7c871711bc0ae414d872a0e2c35490c70f961f1c0c7803917d62e8c5d8847511b629cc36a844917220a341908451029a1a2c3448bdb17c2023c3c485c707a51b8e20d81508717106c1c546b383da334a057c6ab08e602ba1c5c49f083600e41ac8bed0d662db434c834d17220d045d1828d08d62fac3d58bb1088e22c418d845107162eec1b788071362243c3058be714a625f44c688d305d621541db875717c207b40998b55072218e4371438b88a20e2a359c41b0e05189e1b787e0881b096c1434401880210341be46078812094c42c80a287af08f421f43cd99fa33cc1f68d06866712041998317031908f61eb83cc83331f9479e40398c4e181c3138653103e43140cc823d007115f68738f0501e23c9211ec481057608b411e40f98afa03cc07c8f028afb3da40758f30847b021c431841f0d5a40c40548a1d047a12042be839a8ca7081c58d46278072066423a844f093612741a6841d0dcd035600f801b01a90c063d08215908e22fa01cc2150c0e035c0cc8215103e0c0450e80a9218a1ab4818823d090243440b58087039a00e422a8231209e032a01cd0c5083e189c32987171116091401c81ca8ca7107c1434627883e0a0220cc2071b310c061808366842b066406b845108ea1ffc8a18151093a106410a43cd823e0f32303c2071a0d08c620982310501142e1038ddc879b20c41be42ab86de1124146846305de04944be897f0ca6252c4f6899903ae0aac1c383c085ab27b41554215831e0d920ccc19903de08041038cd318c201d46ef4199840e066440f81e90332377410a90c5103e35ec3d58457009a372404584f71b62119c2b78b1b0eae374428582331b320f34425808311821e0c3ca865f0cba1acc3138dd702ea18e41e3860505aa181a359ca4b137a147a119c4490465142e2338949203e189c6eb81750c72341c1e5c41f039108560cc881f03d20852119c67d079508560cc8d4708961acc40f90c5042a37746bd870b09ee36c428582330856422c6eb8455100e3662285c28d0f56436465a869512e6375c4bd908d0156142a119c7830f12430c6e441998e1206641198812866f106419b4813883a127c1a68812846701d438441998e1220ac3ff865708a220ec41f80b3102e119c45880d7101e1eac193828d108620542078fcb093e10cc1b2883b107e035c41c884b11820e9c13f868b04660cec2cf8199014a1e942ba87771ed9210e146836f088e049406d81a0907320ec8618083033220e440a483f8f061e2486181ef198120ee0f78c7e8fff114438480d708e6126c24e84190ffd1c263848451228611cc24e834d0dcd1c268a181e908a2450c239849d0e1211448ac849a9057035c415841d08a2126c23990ee9073111c1b781a09057080462f48298156423a413c649067504060b68100903f081c0f78cac903326e407d481783de328240ac1ef1929204e0f78c72901f07bc6464807851a1ba2373c20118290e0e373838303ad1ffe0f483648fe720dc45e47f188ce189a3f7d00b09350b9e1738bfd117d1d6623787588ebb1144237875c8fdb11443ab47eb88820e423f4c29d071d1f9e7938f2909ba3c8a247c0cb091e00923f1c74921ed1f861468447121d1f761ad914a8fb71c7414447d787de0e42026c457009909a622b82688f9b115c21f47c1883e1dac14347bb91d61d5a36ac44f0da91ee61f783c087ef118c1fb47b5906616ac1be47b186f60f823bdc65d0ef51ebe233862710ae05648a347ad88ce31ec1e140a1803e0054050443b887644da3ccc7a71195189e34a86268f1b20942a3881c8f17212442e4775845a0a223b8c63910e622b23aec9010eb3101424c47578d123e623aac47320a51d361a68473089e45023a0c79b11791cfe42b89ba8af721242bd473988b611846df4737807e1cc634587308daf212436b430181520c0450e473388e2205a398c79f0e5f211c45e472b8d16430c46087930f3e42ca394c1330721153e345879b0a9d0c1642483048e4f16842da4723909222f2390c8eb06651c3e355870d885640921c1c387070642b415546e7888e) (q (ReplayFast.packedGroup 6 0x2a4603f823294fb080c5c14a33818e163c5194a638c8a134a510c20b15fd222e5e7820b152d214634888d0902322c414687ab01c518ee4738b3e8b870e5456a458786de1f221c4c5c307a5087631d85868043005c011814b0042072c0d98a908043256c10e8aa514c60e240108a9703e6082c4454021883a008436cc85110210086010820b173900860e6841d002e007401186ff00422c6c1038a73170e19240e181750b5a162c06e86ab24221b621c4c6f3002e0e2454b81cb0c9212e21c4c1f304160e24445ca7d15120e2e0e6847316fd0e2600e80230396070431c838900ea0e2c0c843898c72214458b8173160a0e244388ace8713086c4458a211646215c7c28f8f07123e6a552c13314c7256c57f81f30412082c5528a63015e2bea10ecbab12b6087420d8bcf840a080c58d421d8de6087400b821b050a1dbc25c4bab92b6081456a4af18d062bc20dac1a91e2106ce5d581ab036606d47894bab97563ccc0d48f18975706c40d38f8a88071a7420140eb8c8e27ca06dc0db01d52e7620f841d159d20fe20f883e94831a0452047b990ae1ee25c5c8ff0fbd256e4ad863d0c862e1e00b86f309712e160bd922c8d9723fc49f45878d3a161c3654b8383e229f25bfc451209d1ee61b787b890d321a44319095120523763c78b7f11ba197433388c3085e1e025bfc42b086a230c330878096f708b41404af990a646ea32dc05500ba180215cc4730d420ed44b88139039a114437089070cb6126c15c8154803300640088af896f311f45214b779096056a5bac58505892d960638f1e96b711f406281e296830c748764af98d42033c05f81e495e72b8c46d4af18d3a16043684aed90f221d438045c18d161e7c0e686ab12de1694284855d22f62b842e088c495d3131c48a4ac990d620f40238830862b0a3c18a833d061e413456482ca91f7151c05441c5882e071234fc69f11f611d446d47258e4a174a418c6a511ad01c63508a4300e24342023c7cb008d1cf639e88310e01198e460865d0cc6236c827803e95cf29248c143bd90e605ec1de463f88aa212c31f426988ae09a418088c30f2a1c02571c74321912b863bb87450e012b7e3ab8903085a10ac85f88d90f7a425256ec76b10452b5e24090468b6311442d8417782da05dc4364ad18d52143c3e3855c80b31a9402c4acba07230f41008bc08dd72a8437581f118fd21b604a886c832b3e0478981951e392ab65f881f1181d15f62be8aac95931c7404040df81be002255cc015231d2ab66e88dd70c2a3112001c6df00063302550c1f3041631e253cc0c5211d0c56147833d06290cd623e833494ef15c44fa816294db1a9c4df41bd837a0f42535c6ad14b92986193846b112528fe2378a3e87f70fec84c4a5f8d22058a52ec8f1218d296e4808082947f0fec17c415582aa10fa3f7c7ef093d1f2623587c8947b11448a04a3b81920c4a51cc789033528de342917c946b059c4d449d7881e275a4dfc0c5137d28c6478905a945f24042af4a2788ea05722bbc8eb08f515b62b6856b0aed288644e888b010d287e22b879d117d1d6e22b875a943723c40a64a1988e619a24ffc44d13fd284e240908a9423212c506c45507512806480803893ff0dcc1fd83a887bf0dcc1fd846f07bd27f6239880c93f71da441249f9882a08ac1d549f5a17a1b024f9c6830b02437206dc0db01c23c2a075cf0d01d63d4a4f1c5470da50ee623983b893bb0d7c4ec49d786be127a4e3c68b0b3d2716352867093870d0c0648606937f11f481249b98d3a19c2366c44d0d9926c64a689df0b6926be226849c8deb1bb437a87a4934f1a8436749a383e2080c5f849a18aca1b7a2eec8430bb9251e3428946892f450c07e849716a9262e862881516aa080c5e449899026207c5b681f11791261e41d8a1b130b07b41018cac928f11444a346cd92161044366497f889e0d5424e497588aa1a1460b49718d4211cc868496f8a1241e24b5cacd159e0fb456449659f920e2480a456d8ada2f5c2b28bdc8adb15cc2b68de289331134466849892c7315c0478c2492c30f4419d45778ae215dc5e7495f800a40241c48ff092bb1134466849a92a3114445f4947920e230232dc4510cb525162c390dc91f3212c47c493b865612321dbc8eb076d24e62288905050524de0f488128fdb24043f649358f36240e47e85c6909f23f4026436b8f260daa3cfc79f109e23123e4c8b1051a240a384c46d03b909fe20f827e8603115c180446588ca1c22080c40702010a9e20982a681a3113c06842a98f920aa2497c43d00021e0c21882d08a2f119c28b461d925e370430e8c3c925f188430d8c408e27119c6b442398e2608e2496c1f3040a2fc2495c20517f11a4e348869318ed24a664d80fb196121461058850924f006400880a690c304dc43049258d221a4c3478cce92371a443498b709233049c0e049158d4618122b0c6650ac1244e4898d0d0c22343a489c61b0c2e34521e2c70105260f12488c6ed09a523e622a88c4919b10cc21583a6919304740a248b98c92140a45bc44d225513f635184fc90c316ac43048a3841243ea44fd0730966430438f83aa91231c5425c461988ce2eac1e1457d8afa310430c8dce8afb18743088c4281fb07cc3579143040a2d02079c57d21ce03cc07e8f0090fb1e5c3cd84ba90ef0d7408748718436) (ReplayFast.packedGroup 6 0x2592139c27312f125ae071897292cb081c101896514b233c453f453d9162129c252853c92cb25ac4708965015228742a3900c92d725ac47dca1d11de23ec806496b840e25ac5c58a7a92d71a8410182070cfe129c25288b1171629548188a6512d629c429ec6950a7a03ea4b5c6850d4218cc7ba496591c2239456186a10d0a1b3c4adc64704062a724a2c8370b6524ee1018a54911721044f385e090fb002c2da486d91fe1b42422c685125d179e25384a310ae179a1cfc4c70c060e7a327c127039516f641b89468b7316e432785bc8d730dcc506433f851e0cfc0ce80410d71210625284a7133d207e2c08a22902f268419d40a38672028a11cc6a10c464342037c7630456406c11c806f0526210410e472f8d0a1f8c39784b28fc714bc41c47df888624ea10dc47508a21a2c10d47db8c8e269a3cfc1e90675059634e858102c91de638c87790439005e00b888a8f23005c40f4741802e1f6a10dc0170435170600b85c08033005c00c4177802e05da395c01715c1011e00b80468e07005c5764701802e2b8a134c01704d11bf600b8ac880e3005c03846f9802e21b21e2c01707891bce00b90f68db3005c40b46d5802e1c0a1dbc017076d194e00b86d48c7f005c3f14623802e188a247c017091d033e00b80ce8793005c1e445f5802e1caa1e7c017079d135e00b84d6835b005c0d6439b802e0e6a15dc0170575032e00b80ca8063005c018403f802e00fa294c0170f21067600b819c836f005c0db44bb802e42a209ec0170279121e00b90948717005c4224243802e306210fc01721a5087600b8700804b005c01242118d4228cc06391f50ab101ce5e181f116cd01ae3b484b880cb1a2c3a0402388d640a200bc017071500861468528803b105c31f40178046005c00e887d00422384379879b096e0874035835f0eae10ac032401d80d601cc011835f00422384021828301fe10ac00e407380461bcc00b89030975008e10f8021848601cc03586fd0df2084421480b108fa1f44011802115f50846121821100d61f7c36c401d81621614032801d090d084612188eb00e6084403586fd0df217d40f483630fa2008c01080648047031c2c780228beb23fc36c421195fe01aa00ec69d0df200744f9917b0c66298a032c0b10db1008e5b2801d0046156c0328a330bea283a039c06b06be0d5c1ae834b06362b1c5628acf08ba110c4a28073136a12341f585790ca625aa039c9450d5601ac1ae834b158e0d5c562828d06be2b3c221895b0b220c6c80f88fd00e62b644b28acd01c603ec3d38ad30aba1ca43cf8a8104222b524b2c9450af201aa4a2c94500d5256e03580c7128b0d7c51686d8925f190c4a248f38bda19c22cac6a10b2a45d246ec47d0f9923160f4898891172404228872a90e31a2c462486990461ddc41245d791fe420202fc05f0bad20fe433837b07c5207e344884911fa240c3cb878f11822294216875f226e1c02403c5a512dd14b625b84b90a5a149c2dfc5bf0ce1201600a80110319097e23b833d215e097a18ac12703ad0bc655681ed134631b212fc477051e0c3c12f8457062a30640e782f0862b115c23b828f125e427418a47eb882e28423edc8eb10d2212456f479f8cc227023b8c6ad15ad1cf63178af88e2311344fe465388aa194a384c8e314bd0876340821c8dff23b446e422184421cf2372c40b170915ee344857a87f711bc1fd46458d161e7a1c1c6990e110ba6225838285cb0ba4172424f876a093a071c8b101c518ee22388068a2f1a5428b43c5835a0f122e6c7110fb5108621086e484731c4411c45c38412207a082c41702090e8e20587708543104c15042f584420bd2018c8f30061068e284858503450c2e23780b4843723c45798a5c83c311d447a831683bf10ac05840658df200740638a330e52163c32284d30ab5008631d824312b61b642408aa515ea256c31d838b00d60d0c01087ab152d008612185c312b60c2c03588710856194c2e6863b14420e2c1a186fd0df21b6424087d1043e086c010889d12ca3fda010c2430b86256c185806b10e21dbc21586530b9a0e2c1a186fd0df21b6424087d1069e00740e4802103c2077c0ba90cb21360e8c03245cd802e008c42488970b99194e110821b156118ee1c5806b06860d3c18d8243043e2c7c5728aef08960a344ad85c30db22c6c240847916462c5c58288711162038c3a8876f14521fe42b88b0e8b87256c20f830a890f29f4243438b8486256c1c5883f15f50e2e4ad82430617222c5e78a88848724041c58243153e07cc4ad8ad484870e54035421f8486170c10f8b1f071607cc55e421f8c7623842e186af00d610a436c86fd0de6087c110845102a211d4331843f11060c2a31dc5c311c618ec1c581f31581170e12188e100d6256c2e18b1a8487238403586fd0df21bcc37f86530fd61f7c12147eb8ca6120c035863b085207fc55e465380d623a44728653167610a424186d88ca723843ef806b80d61fac533820b0ca51fae035838b14ae256c0f98a728ca7256c539421387da0dbc3f5406b80d6256c32980d704262012035c38b12b60824035463b967e18ec58f4b3f91d2238c5914ae7898e2b9a59bc5bf0bd92c5e58f8aef0f562c8a48bc633122e05d484685450c112bfe1a788ff15f72b3c1058ad495eb082c59d4aa584162cda54bc20b15e9)))) (q (q (ReplayFast.packedGroup 6 0x58c3d587c9051a293c529836d0046260449182eb0fbe091c17281f107d62c2c0428aba8a7b00642918b2b0b661ae42f28b1d099a2cf423088b1094e12944d28a5111a21e9c34b8abb0a7a2bdc0b18b390d5641dc063869e8a7b006434b8abb0b66179458e84cd167a11f4103908b14ea2ccc53c853c8d2f00642f281f11639148e35c8019099a2cf445884a7094a19fc4d489491396276c34b852316711a5e00c85e5163a1ae425284a7099a2cf4458867f0b6611844d28a5111a21eac57b85cf83d2173a291c67f0032129447e85228b671ae400c85e5163a133459e88b1094e129447088e516721a5c595867f135225244e589db0a4716cc580808305be1e0c575808f0a4516ce33f80190e5e2bac3ad8a1f0d1220dc2d98b2e8e5f19fc00c84a5011e0f4c2918b2f0e031e0c48146978032133459e85e5163a239459c88e10d7222c425384a5126a1a2c3cd8b2f0a0e22f433e8b01106e26a434b46b98032179458e84cd167a1a6434a8abb16661ca434fc20714e90b5616a8a4a8a7b14f458545e5803217943f68b2e8bcb00642f28a990d3e080453a469f8032179454c80af03da2aea2f2c0190bca01d455d469793b616ca2f2c0190bca07bc53a89dd0c2b24040a645e58032107433e84cd167a22c425384a5089a01d455d869903de269453a8a5113ba3eac59c8af702c623840ae85491096296c1cc843306a6092a266c0190bca2c7423a86690999179600c820703e229d42148aba8bc310bc62845df8b5209322e7c1f1157516f63db86fe81d718bc07545b3894e04cc2dd40eb8d0e03aa266c8f5099a05320f5c6a7097607aa277c4c709dd16c647388e31641165e46a87008a4b134448a439f919e234442a87a7073d146e146802289db129c33a85b4879306ec1e444eb819e078a05fc0bf01720092251c4730575100e05f9088819725bc2d380ca85b71aa410d421191362284460420f90fa292a0a1c3ff0d7104e61af85b08033050c00c86cb0272266c59a4157826616d209cc14302721a5c10784ed04220b6c0ab8a9c85b700640a18139041e13b434b821102c23f945864211880619f400c84a7094617844f3800b0b7a16ca107c1d908062114309833a8273050c2cb8019108a08445938ab30a4a04e4107860f13c5084620181430032184c107899b1585083e0a1859709d600642018473041e084457880af1f962cb453d8b030116222c1868232841f006409c8403094625c40a786a10cfa211425385250d3e083c42a85e513ce002c2da85470b2e13ac20185af108a128c368868303a617147b542118d960ae400c41438032100c25388b10a361a5433e88f713b6050c2e7861304220b6c2da85b3029e215c0938133106e25c455489ff154d173e34a88b11082279c00c8403108a2acc4b8814f0422179c30a8b090b9e2a320a1c84503b20cec28d86951162100c33e81ed11ee276c00c84a70c26084416d85b5029e058442a8127028610740e0451b8d96100c33e88b10b2e13ac00c84a7094a1a14370894712ea1e0c41b8afd026616ec4ed89e113522734346851b0da216045944597921a0062275c019121a13aa276c99b003113ae2b18a36828700642018a87026628fc542401988061b2c00c8845094e128c2528b111632184c2768a8b02862c9445886950b2e2abc35085cf160e119c42b85df13ce247452688cf11c213ac2b186d10ce6267a275c6cb00322c640a18b250d2a13b45458597155e173c583846710ae100c4228b110c26129c25185df123a293446787f113d6272427587d9145a2c822cbc8ff0d96006458c8143164a13b45458403108a2c4430984a715e22c4c33d821111ee053c0b089db160e16d42058918828700642768a8b0c8e050a276c0190d962c64201867d026221145888613094e16d44ed88f7164a27844e485af201a23bc2b184ed14d2165c39748f7894e129445886951351100e00c8403162a18f4201801911ee2c945208b148807100c4ad42db894e128c16d495b91ee266c59848f792b625b447b495b91ee1b2c2018a9303da0ae455b48f791621b2c00c84a7094a2c5458c869511ee2c4c33f89ab139a18f425288ff0b8e1b4c3c185630a35084645886950421222e252808b0cfe14721d7c7e3022e22f2108c4a70946222a107ca1d0aa6083a075c509186207440e780eb02f213444f840eb8962009200cc0eb075e191c422858f18961984341895b00321ca410843af84060eba47bc63d13e50ebe07588f7151e1a0c2cb83af0c1e44fc0f88a7e9277208434dc83d03390ebe07588f7151e165c34180d712762a6c6598a9d075e18f4549867d11ee2a3c2cb86830d362a5425384a3094a22c434a88e5135a269429e89df123a294454385b50bc2177c19889c10266053c42a8a831142470c542493b81d623dc547868312122702075c207127623dc10380eb14dd259624082ba92b723dc0f88ab491ef256c35088f70d0a3dd24adc8f712ca28940f8895a92cb25940f88abe92b7081c52c48f79346256c4d3868511ed0b6e42082da934f259432389a689db128c03184ec934718c431e89fd0406268a4fec9fd0c8e183c33d88b1094e128c1018a950d2a081c49d884113ce1784506c14f16c927f632381f1040629fa488c4b50966004448849a784062a6a4d1c64715250ebe1d78a549343076419d496583e2) (q (ReplayFast.packedGroup 6 0x23ac02c47bf8b221dea316c6770cea314a30ec28d0711143e0988d94810b18b4042890285bb166c4fd4141841605020c2c4431681050641d82050281054e12190488283205461f8c27212630e447b8c49016210ac0c28b65018e1a4433b82dd11fa311c3848a5113a21b04307850f0c3a15ec34487d70282054a287c4c70b16143a16ecb650306031c6248691184e424c39282dd188e1c2452889d10d82183c30e858b0e9f1d3c4378ae685bb309c2c887bf1f9e3df416e8c0f06ba3f7a0c2c0c71162118c47088e3188e1d5c2c88185188230741468389185e020c1e385070f2e06b43bd48f788522052392c6a70eae168c34490d7109218b4215872521a10e26225836f0711237621489869153372c4718dcc86532f745ef87ab173d0c7e18f8d7d065a349a18fc327063e35220afc32f02be0ca469647bf90be41943df855a8ffb457439547d78b4626b23e8c46708d62e623a7c4c7213e1d3a089d07302260b323a7c4c70d4609f43018a490e9d18362a4860c8f6b1ddc39d87fd0fa11df632f88c08e87005411689a689771a2461841eb83c605fc0f585110975054e67d815281d71a8c0754603898e1802287c6a30ab61564301850f0e8644ca39ec8bf12e222a2336c66d0e790946115825120911d3e3be87d08e7b1ed421f460d8c6e2ba22e9c36f025e1f5a267c6890e790f16430841711ed071636c81c4846b131c11a42bd88ae21242bd90cb10ba0af217fc28f11b9098e3ce8902830b0bfc351879d0eb60c0450f865f107a0f140d6886f0ebe133c3a7881d0c1a016c1a8818504c504f6344850f0a22087c09e85d2935b212434487248b3f1abc2cf45f3839e17ca4d5c68b0f51001e0038b51025e2eba2cfc59f0ada4012191c323065e30aa4d3c37d0dee48aa4d2c65f23810ce6147833905951c4e230846b0e2512ee0c184bb226a01f24d1c35105a1267e267886f0c1125c643287a09287104c19c822b204d15260bc894284f718dc13d42c1881e19a44258a5b0a920b04466474d8e9a1abc4c4849712df240419b88a292b71594866494382de009247bc637201e00920e2c63903890e7e2c4839e91df1c242b589f48e9b23bc3a6881502ea23bc31c83ca91df216408a88d5841208145a1479990aa1e64189488b8456412416788b304a1218e48081fa9083346c4718d1c83f7218c42085b1111607ec1068a451805222e42088630b6232ac0fa8a451885218e42085b10cae081c1008c428f87171c36b8793036d1bfe22b875689af006c269433f91fa115c3ce8a1f060220f419f42a38a12436c26b42158f860a8c82f806d0dfe10ac431803f090e085243ec301007d211641e81ac908316c441782071bad0e164f6844108ba0a341c287e0905f08242d8480d901a37644718dda8a3b1aa428e44a791d6129a416c82f22a51e863d08795043906e6204884b0371203647488e71be9027604e84ec8fb71ab4240851c8cc71dac20f8d810cc622b23a5c74b10f51ede3b5841f0ee9113e227834d0ea91d6620e89428e5f1eac01144ab89560aea35cc34913b11ad61ee88ac8d3f1dac453439b873612e200cc019245d1a5e605806886ab113c1aa4663850e1d2c129887a8bcf11d447a880c8b63198c2d886570cc606342f345b197ce1a5c2d880750cc51a5e5f3820516a5198e5b58697178e07fc5f386851406198a34bcb6b0d2e07cc5f3469792da198e5b581ed16a5195e34288ff0fb5179e5e3820316a508e6047901280ef11e411c80771485179623a8a308b63082c5e342b98d520ae2159c783074e088c159451d91d60c0415c44ed8d16217428487a30ce220b416290a50e3e420c1cdc0150b590ae646d8863073506f64868af0831b1a842398451120e0ae40de8fd0823f047c02d818c82d31aac0e6885d0d16010c284858321b61c7c852809d035a0f1425c84c902d1129e03682688933212c4808498894b088c156435586aa242c3ac41d388ae013425988390429006600c8209040a082c0f981d314d2295403a8a5883a70064102820b094e129427681d30a3a2a2c59286912146279c5b280c7211e1ca40a78b190bce2c1a28ec4ed015e074e00c8209040a082c0f981d3094e12945578ac314fe1ae434890a31496058c32b8aa289db0064102820b03e610a434f413988e604e20e9c8e1003219e425384a50d7a1afc10586b50d2e179445889a91396276c33185b10e5e10ac3ab8283162a2c4c27681d30a391cbe00c82090416198c534820503e61a5c2f288e301621ae2331c01903e6082c10282090d2e179447186b90cc611cc397813914a91cbe00c820503e6082c10486970bca238c03a86b9955e29fc52c89dd157d1a5e00c8205041607cc34b869f955e289c53f469791c200641058209040a021c24080a923c6287434b80b114d11a5e388823d039a114403a843f14aa034403d466380ea2a6a2f2c019040a082c0f98b25158601d454e437b86f603d22e7c639078e020c4258417090e16ce43788a881db03b404184551096197c32e87970f1e198c01f8433106a235c3de8486810b1e443cb878f10de219410e40198032179458e808504062a6229ec07f0f062dd2291c6ab018e13362c28772810b00640428af70bca173c58e40858032148c595853d0cfa2cbc49a8b390bca2c74424885d15d60cac2d986b9088a133459e84611162) (ReplayFast.packedGroup 6 0x354269856086472d0c0f78bf0861b0a3428b430996ca031c32d877b23ea1802046c155145a023213cc77b0c0247d44938108811b05540468c3f17160cba046c155011a0c2411e8b4b0d0a115c47f89750dfe24bc4618c2f18822b2c045878304660c3413c430982aa023411e83a1061207a41918207168d0c8e18481e9064611743ed868508ae23fc49788c3077614dc43a878311ca1eac0fd86950db90c265c58066811b0554184808d188e2e2c1d0c20716ad02365c5808d187e0cbe1038b4e811b2e2c3508685065e30745a587890ade023447d8c4903d2309c32688e10742141c62083d9185d19362b7864c865f0cbc47f80a5104a23ec0f483bb06ce23947b343bb840e2d62184c067047b2e2c0aac3bb139611cc1848c550cde11444828139016a30a44bf831b18460a340aa8c61116211ac5178711187630d422588dc82ab08f40aa49cb892e0eec1848905072a30524e0c79d06ae074e47e875b0d12074a46ec08f06de0e240d0870118b10eee4c583090b220eec4c383fb818e043a1ddc30906ba3052184c30907f60c241dd835312021d4c0a643bb86120eec1fdca0116a90eee1848f7f18be31546118789061230a41dd8b55007215bc04688e111e2193463043bb9846317c6148321051a31543c483090896023c65a8973203e25ec0578c0508d2237463088b10f561a647dd81a105d6234c470824710aa0eec0a683fb187523760a48a1a861327244c589c111ba261c6228c5f185231842228c450af202c461d843313960fac18483ed16ee30d24e5cb65018e239422e8325091a26d480f833118ba05fc0c18243182a0d3c08349c1938227260f4898693833114611844318be0cac62a8c29051a272480f89c118c223943d58fbb0982038c6028b550af230ea4e0c98b138210a460249c9988a110c62f878912e6023c65a49c183b2261a46bc68511ad26768368c0c91db40ec28344c1811a1e24260870491af14dc0c6464d94c2130632684c0865f0cac1978b4491ab091c60942d389160b4a43ac5670ade2d32434cc41026630ba191c869184e0c8c5a34869864a0c9c5a548258116023c5a247bf86b228f23dec12f0262367a3a1c8e10e211ab6041884b08aa0b7c20886690fba1d0a34fc4730a39034606881548b7b11342af4409933a0c621ffc0c70f7d00a62c8876b06ba1024411882510d21e5c0db88a7107a00a4143424b88aa212c04183ff06e61e5c3c7824b036e1a7a271c74314b512661af87ed091612620e9c2dd03a5057e0af84e2876b16f4476875b143e19741808603107a235c3de821c80f301e443a41558d5a12041da91e3143a07342288a6b02a201ec0aa4277852a21d213ac37308f207343e6829108a609dc13a479983d22e6a0a1c84b0285181e0938a108a83114451742f98686094c3cc860684eb0ffc42582750ca206dc31182f8887f1fb46c243f5818a0fd45ad43e38186043a1a2c7970f1e06da185c35f061509ae45683e307c21dac3af826a863f240428342cb91aa2f2a0f5c1eb11d2238c62441eb98c6239c6234041868a010207fc0ff03d210fa072c54102fe060c12180e5039a115c3e682cb063e07aa200c34b080110fe41d843f01f925c638d871f12a103d62d480f492c72dc44738b6291ef2dc44718b6e91b7236c6a588e91ac1236e47388e31a91235647388e917dd232e5c488e7172921e6129828490eb11dc88e44018f8a2b74200486f91c636d2200c34b0192100214bd2590f4a0a5c188482188120d0c12983788ffb1ff447388e919a91ff665788e3196117a6064886e887f3dfc07f44018b2217a2126c0c90f8a17a20a0c0c904bd03fe0a081e101fd08f623a86a521a205fc1dc81cd08a223c42f2815114ba236c03d887510f210fc11e8401049a0d9233bc56b020625e465a40ff81fe19dc1028209169d19de0a080af040a03fc0f98bfe81ff03fc33b8725840a08245a34677828202bc07f8655840a07cc5fa41038cee27444d9865481ff050410288f711aa050441088f7077211cc22882050ffa238435f88e30e221c9424e89c1186e051c62d835301fe040c09989631ead1ff634889710e9a1ff446589c184122d5a4b8c0af028123de10280fd03e624041ca8bf091ab08240578b58919715ac51c48218282242c41087dd11a921f61048b48904305044858395027224b2405c20916851ff61048b448f7307cc60447b78d2227d4465474f8b2206b4410462788d622c431347438866092a167c83d043908ee12187a105a20b3c14991350476087231ac6350e9d0c7e008874280df1054037415f863e035c0af46fd993a1ff22e9c4490ba5180e475887c8bcf107c82c45cf86a21eda24cc4110931165647e85ce80430c8401045658d06165227ec46709f90cfe16f833e842b23b410a40ed91d603b21bdc86706f5052622685e681470a3c051405f8292017a172c8b105c913f60ac87b889df23ac37e43c78156008a0a0c20b02810e2e31a84ee849b23b42de845512e20e2c32f88bf0f2e121c381824c8283050441d427d91fa0f1c04185070f2e121c33081ad09f905060a08205187d050647b81410ac6159440a80c7016210ac4d6860304fa202c4618803021d26b61028c3c9017031c13e880b021d269e458861c92e311541c588c091ef05041028c3f0ad6311a37ec8470df921be2c5827c8faf))) (q (ReplayFast.packedGroup 6 0x375c6e280c10f06432c6e886130b42055a060cdc50ace006c1a7841f045e1fd43a88775096d0246203834f0b1602440878423089202ac17988d51b3102462c583e3022201fc12181d702da246203cc0911af60fe46a380911af6112c33f808d1bba1e2420f80791b6206945258955132e040447082391bae18e40e5812703ae253c4e682af018108e623683430baa058442b87f108ca1e9c0558313048e095c12a82af0786134c1b783b10a0e3662080c1a51496040431441a58cfe252c4de85de8203107c33f86390396049c0eb8949129e407c4e68fb70f4e17a40604079868637746a3878908ee2084129876d1b8a1d9c2b3829700f223842e380831ba20f646cc40799bba0d0c0468d470f1206940008477080e094c080876d05021c5c14b8f77124e00d40128245128201e2048cddd1a8e1e243d58091195a02342258cb512e6407c4bd80210156423c8468db10fe2375a048cd471bba0c8414687ab08d61e244588699011a19fc2258cb50e0a06844b9897911c20db480f8921083e234c0eb8855024e1b5c5088dd107a63662037c271003601bc68f8239012105562c5810e812302440aa833907d631cc38583cd109608dc1bcc0b116ca10d40b58171019e090c515415586720554472846118e633ac222848d136a407c19887291a310ce60ec85dc85db118440c40919a3e024411cc1f103d231ca048c1f1012208e42228ceb0cfe1ca447284610cb61b842a68d5907d60cc480c85b2812308e438c406f84e2006c037809103d20eec03781e90146115c1a1846111ca107c00f822d03e2328464a8ccb088a0dbc1f6885701f610945258a4d029e263c4cc81c1077e049c123838f04460a02116c41f068618e40e481cb02f205bc12183390bce08b40a542af8192162c56d4091803609c40378091044307c42654091803609c403781f103d2006c222841f11ca0d0c63f809106561e24047867f01922b6c2b1858b0f3e0694650822101f6332c31c81cb024e075c4a789cd069908865258a4f13da247c15787fb044640820d2c3430eda22144e1409191ca0d0c63f832b0f12023c7f38f6701922b6c2c585fc80df181c1a7806f03e21822037c607069e07c4301834f05da14743d58325083e328403786390392072c08c817904860d3c08381110e6e162c2a28f2b1fba3f8c26f833a80df1eac192834f083e08bc46380911996212c03781a510ae056c3ca87b504423fa2176c41f069e06e4253851d0123325466587ab064a23941a784570662293c4c0891f012202ac176824706f20a1c19d87510ace1fe2048c8e50662292c4a58695021e041c2b1807f012208cc3c190cb198d1bd62c587b28c0f118446388b103e211143998cd11b163574047867f083e15e46de860711c2362c6ae828d01621ca45b280c708561d5c6f783891b4e212c041850704fe1bd48fc91670761181e0588729086637cc07d8a4b1296189c0eb86071b4d1cce22288e5083e08e438c87331a5635bc047867f01621ca45b284331b12053c42b80fb149629344a5899903ae26ec0938a111acd1cce20f84450cfe196c370854d91ca02c43948b65086610d46ac814f02e20cc442b8a4b149a252c4cc89bb1a66284419181270a9a28aa370c7ab064a2394370471991ca11146468c7f19420c943d586e0847315e4472844508c2323463f83250f561e24146808f04721c144b9869512f6332c17582470dc91b86146896b0471196e4728d3b0f12023c38286950e5236e211cc789047119364728461191a31fc64a83250f56110c14683ed01c626d42d946098a3a3342301cc8d0a3b2d94063816b02e2090c083415388ae147200fc84b1286054c4fc801f0645179e08380bb0da908be3b3822f0511177e0eb81270bbd09c600d82710bce01b46ef45e79bbe0b0c6ee8d7b011a341c33f8d4708961e2465a89791242075c09389b30bbf179c060c34d1b8901be20b834f00dd028e19e82530202028c20380c080df01bc0d245b38fbe12341928d2a8ac311044f6890f07020ab2138c271003601b42b0451d8c721472060c0c101762dec012456183e2334c5b280c702d605c41218107069e348228ec5b30e7913be32084172065129e0bd838c82a70cf414781528943049c3f544378c12269439588c280db23ac03643e38b160f8a138c2711bee0f3e21483bb83e23342197c343020d09c613881e904e20b0c1974271803609c433f8445085236346af80b10af211740478789086610ac6df901312f227b449089b703ae049c1dd87df11c21d5c6f881330fd636a21ddc3eb07da28446d4427184e20cbe0f88cd284e3111433f801b03e21bac646808f0f12404c4bc89211366075c47583bb198e0cbc13843bb824e04cc1a68c951972105c82c43a1829e07221a6c5670a3d09c632987bb060a10ac92c8270865f107c2ee4323826e04ec01242cf8b1604220a9c94302a508463e383cf008e1c0c2ef4155864a33aa06ac2911455016618b886b00b213bc31c842b114a496445f406d8602115c036851d094e10cc06a84a1059e22fa06ac65f0f2a1e8445d8603106902360478d4680370554046823d121a24fc51687ed031a006c483868508a21a747e88211093e0d34191401b928e1b8438c86f50f4a1ddc3708947107a1de40c689070d0a114434e892f1fa208443f7849b0e6610dc33885ad0036) (q (ReplayFast.packedGroup 6 0x120c00f848304231614064823880af08bc0f88483003e1a2c222821100ae08ec129c1cd0d16142405880c70d5616143948b650ee610ac338816b193a17042d6423b865630a46308c3b051a23944088973136a08ec1f583ed186a23e44258783055a088c46680b080af1ce4195844519a6323465088b111ca1eac02b828d102211544b989b5145208ec1f588f910961e0c80982ad0fee01fc1118563074e04241b680ab024908462bc82108477123487684611b19084611d822f03e2120c00f868b191a094c64a83fd06e608442538cca842311541468cd311ca0cac1988a4b13da0842129cc8d051a334c472845f0906007c195844504a6332c12a89b5091a0fac2534255991a334c3d588e508be407c4bd88d105de1a3405581a58a120692129c28d11ca22c4195869506621f245258a5313da248c24685610a7a108211dc483006900fe47587310f76190442485c7085a10ac85f8793007e087446c873b114908e656d85dc834b17cc0d1c6a30b0a068c8bd86fd09a20692108c8f910961e0c25283a6817b102c39887c2807b1154352868b0a1216140c385f3017a030c37c8025058a3eb401d8793007a0844381883111be22cc1d641878d4a1a2c28485850ee645ec2f98ad109a21be429d8fad008e1c0c2d481871389087e32286a90d161dcc56887cb0b2e011c10f843b100d061635480c9030908be24181b9876e007a0d2c6f9058906163e784cc814710540c240918906144c101801e80af193465040358af2261a019c325063a3572017ca1f107a1d3a00ec01f003600cc02b88fd03e2007477c88ed192a03144df832f0cba00d4017902f1179007647e834b0372105c4258083003a1e5c219843906ee121c0ce84c30621015e02b8033003e07e439c834b003611040518d3b1abe0dbc45881f118fe2d6c069814f1ab2215c4dd89971332243c526828b01221fc2051c033003e015c00d81f911fa0d2c0d28d2119fa177406985dd1a322d6c23e83f510ae053c21780a30eae345a0d2c37f034906e60f48c94830b0db42138455056622fa048c7a70669015e00f80330036015c53c84c480af0d2c3b5876c8067007c00d82150066024447e816d1ace105c42585070cba19842c88ceb06ba1dac3e088a710be453c02b855882db35bc695844306de0fb40c280851b0e0f4c099894d13220e3c111816c830b35bc69588fd1b1a362442b81f1191a06141168d86830b07c46468a0d014505b677c8cea8123006c0f8870b191900ce00d801f030a00cc1178d328067006c00f816d030a111433f8215037222c422e831d051a023c47e8033082e020c3c182b1034225e41b68921062a2842019c215037200cc047828d063a11140f88c950e52369411c80910912088c16a80fa8473215c679835d083e1f047ae8fd7124e453a019c08f051a0c7422288b108ba363c22a88fd082e020c3c181a106da00cc00e422f88aa23f420b884b0eae14e444f41b99abe36a404788fd082e212c04185070b2a14e43c1901303e225e466989b30a3e158c0638278830b006c00f8185037108b60ef875683730dfc66f81a582363be20c2c44106fe05b422e801b003e085418e828d0cfe023c11688b1034a0ba44be89b7030a23840dc8cfd06de0e240d087831206345a0dcc41f037108b6047828d063a110422e801f003636fc1b783ed045a0e240d087011be108b6690835d083e3ab20b6c01b003e08540b681f111fa092c11640338b2240dc43b80bd006508b63858c94817302e419181c082db05b40f8870b18fd075647e810a82db0dfc222867f08ba0c74146808f03e205b445882e9034a25f44db818511c2102c08581b903aa0f4c4a4860b06da31cc23c826683ab1c2c66341b986ba3be43b58f5d0f8200bc12381d51039069618e844512960e140eb416d83e21c2c669415791fa092a085c40b12060d1436b410193761dfc8b740c186ba1f02051c9bb072e0f4a048cef90799007e00f8dc90036024466080a306f2031c04b8107069e344a051cdeb085237b40f4846111ca355c19584431b060a343d580a31b6e038c4b989b50b660fac1f68da11a26212c15380c0819f260417282ea818302c45b28435119a033c1118f9f1455028e818908f0d1a0f1a048c01f03b2000a037c7291ab1007e037801f1a0d01e604985490391007e0378271003601e422b834f0122028c0f48db1195a007c6cc822d1bae030447086ff1ba204043d380c9055e0c4c12b8129076209a2080c7f11822292c055894b15220cba060c85702c236641b7841f0d32042c30c8a4b14a2091c4a5895705021194055832f00fe00bc11983e6812301bc00d827100f20d3c048851d195902460378ddd04e235ec3d5801b00f20d3c22b841f0122238437f8dd1018236c40808dd70c72054c0e481cb109620f40bc816f029608ec3b1877482031a640b088570fe230442d08a4d0156247408785e30b16184c6e240c18dfe37441a7841f045e19fc22b81b9094e10346cc8dd704d2112409985a10cbe0dec3d0821d117e0a4c41b82d100fe075c4a689df0b75024600d841f0d3211ac1a78fbb14a2255c0488db10182375c31c81c9029e05e40b781dd048602ac08340c19f7629444ab834f083e08bc23280ab021e1bd408340919f76293c48f89811496002c4a5846b0036107c3d5867f08ae06e425380911b32) (ReplayFast.packedGroup 6 0xa428386730cba212c09881d71292253c4bb8203137e35ec146860b0146341a0eec59104f906b60c980330052055c1298db0834700740d0c193130d007601988fd0052141c425823d0b2a105c29c801d02031644184401d806600a447e823d13ae000c019802901d2055c47e823d13ae0404233884b082e14e42ca850708aa1d5c00e8cad1bae37446e2869902c2215c2d086130bc627bc4ac859103ba02ac13c41019b6200746db40e9806600a407680e9020204e41018dde820303b435940e9805200cc0768ded11fa08f44eb801d1bbd02e6847817308060ff405c406f8b36043a01ac34b0f8a28ea014c03311fa00a401a879b0b3209c466f4035806a00cc4ee80291a8e064c00e8d56805300cc014806f00d71e6c47e868b117a20f449a87310b32010c0d6809900d6206a037c035006627746cc8193003a3682014c03311fa00a43ab842b016200a401980350c821e444818783126a1d0411788fd0eae10bc215810b010a277412a8cad1b92375c6d8836f00de35ec1a58663079a068c3d3822680df0dbc23688b1088e0a343138517034225541718464805300cc47e802900de077c141408d8816099a037c0350052111c01988fd13ba01bc6e88dc90e1636c41b780e91bbe22c4233808d071208cc099828b051a25346bd899113be0d2c23e825707e903a601a803313ba36c447e81f901d2021c1308a1d23c635ec04687a710aa02ac0a782ab06361f04683406f806a00a4223803313ba064c00e8de704d236dc1f6836f08b604cc080822f1162088c03780d316b637a40a788571376265c4a5898f121e1fa411942239162116c1b783ed088e0a34305898d071e088c77c8d128203116c47e81f901d2021c50e91e31b061e9c42a80ab029e0c7408042698e1600d2014c03311fa00d4014879b0b3209a4138c35d09e909a64ee85dc8053111c01988fd006a277401482551ba237246d8836f07a604cc4a6899113be341c12bc67b13ba1dac20f8ef904460e4c41b88af0c1e18e42da85a11bad00a6019803513ba00a412ac035006627740c9801d000508be01a803313ba064c6ef801d1bd905b635185f30df101be0198d7b02da360a01ac033006a04e405e86e6806b00d41348d46806b00d46cc8203186900d601a8033088e261c12a8c451b6204bc1178dd1010a1d0449a8dd71bbe372427e839700dd08be47e836f088e08546ef88b108ce05646eb8a6d1af60a343058389131a372411785d284ab261c01a803304a6080c12a41598d2a13f442b81590811095647e836f08b6111c11e868b0f361cc449a823b117a00c462c8c29106e3184099828d042622c43834253840630ea01ac033061600d211dc8fd06961a2c3cd85990e6224ec45e422f8d161e6c3f940299a0e00cc47e802880df023433f81d6806708bc03780331bba08440378033017a3772117c06f006618546ee41db8d162dd20bec64f03ad01be0ed806f02fa084620884510cd2212c27141e58f0621c20edc61500dd05f605e806e81c7189c52540bd92020e52037c06f03d2076c037405d80ba2132037c0e30326007c03780331af6038c0c9801f017a1eac1db8dde817b00cc6568d471af602f40718193003e112c34585ff1bbe23e434c8783060e0a3419080230156066c0be8704817b02f40f480bd03b7038c0c98211003d068e236816110ae451c3f8417d8ac6404205ec0e30326007c03780331a8e35ec14683211b32038c0c9801f08961a2c656846902fa377c45887ab017a36c41b786e9024a375c2ee80ab0c72107c0e4816f034502f607180bd0373102c25340bd81c6064c00f8585006635ec0be8ddf0f5632b434c8d47051a0c843458dd70372102c05e864111c2008c05581db039106e66bd8ddf0f5632b434c84691a8e0c846cc8dd1026619f42d081b9004225f44c189810016255c527838311a6176c2da41b98816064c00f8585015606e40edc177021106e665681db0156374433e8193003e16146ef88b11af611a46a3828d1b3206e40f28109039201fc32482e91b8a3e8c7d084db1e3907968ae86fd16ea026425c84f1039106e67d2901105d105f607181930371038e0be81e9006635ec0f28d99047636c41178ddf02fa31146a380c716ca094c6eb817f01c6372434581a281c7351c22587ab051a0c8404682210cfe25cc4bc80e3124223840eb90d7097d094e5b2814f1bbe35ec3d5869510ae1fc45258a4d13da247418c8dd10c56078c1108dc883cb05f40f48033047636c41b78c4507de351c223822f1bbe119c458817d1af60c8414687ab0f5e375c35382531b921a2c09280ab03ca05fc0d142539a8e0a3419088b10f1206866a3808d034108ee2bc817c845f10a40be422188963f1a0bec033130a3112048c321192501be214825280af1a2c18f40338066088401980911bd6015c0f88cd104a6080c62f4057879e00ce04880571aae00cc12a8269018a2d6c0b8816b0df20cbc66f40338122015c6ab868b088a34ac019817d1a76095c11d806f045e34ca037cd5f11ca0fb4176806f04d3080c61142578852095602b823a82fb015c0488d570d160edc0be823b89061baa10fc585043d08be47c81e3818e1aac2c281818ee61bf48bd40578406015a0bec479018e1aac0f185090b0a15740c0817d22f61be437e8b7480af015c0f4822e8473164c084422f80ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2d72133c40f09de212c48080570916257212fc1e9006506160c286de82c30584056425d86760abc4214255898e22e20a1c41708aa09540a1425785923d3212ac37307d20c8c0e88276849730043088c0280fb0a5405d850d012a01f20ffc57f0a0506b60d68c4883c700cc41d80fd082224040f141538de21bb443d406183e6018201ec03d02a62414356415382a600f4080803303e6333402b8cbf00c207fc1608c7c83ff07fc207856b0f120844358819b02a2333a0ffc8e111c63f2c23a8cce82a700f40808033049607fc0f982550a26054c07f42558e9a078412a820911ed0956128856b0412246c5ae8a3916e107fe28981fe849707cc12541e3893e0d4c0f14253927203fa125c03d0066092c1298153881e2404425815303c5094e02b820916cd09461048b6e849700f402b80fe847b1dac457422f840a301a01ec033007a089a030c205180500f6030803d03ff165407f406185fa00f6019803d045e01840ff422f91d20184043c1f31955018604380ff03e6105c47087fd109601820ffcdd903fe333201ec03d0066089e0f98223841632aa01ec033007a01e610581f3195d00f61058101006607cc01e405fa19a0cea01ec8130d5e212c41d84cf082e18e402f8ca91936118c01e8003044632c4384817f14a231e44e8823700f241bc4ad80d5078a0cea111c8eb00c100f640985ff20de00f2108c44b0f12023c33b403d830e00f41ed80ab1962041463c87ab0a3506961028c42830f1a8c3458187034907e635185851fe904160828325063a3202082ccaf064231e2080c03301d2320c0ff8d6303fa2e5c05e8ce281d303a40198101058204140f1c0bd0421077e3f68ba083a71fb4694405f8c72212c22a841706e60ef443986e50ca20e9c02f88aa80c318e4030416b9736239c5d3410583e608245af410183e6082c64240e98066195205cc2df02ad00ce10580e9020a05ac0e980af006602e46b48d790cf210a46bf81df03ba04046be41dd8d1e238c0ee89f501f5077e0198d79082e183c30890331aed07762b5812b1ae905ae074820b020a01d41048b9a820b082c074810502d5074e0578d62820b02bc082416b81d21c92082c205184d034647880d081d303a4214810481d3041405781dd020a03a41058d9b1b3a05ac384869114a227440e981df1a5e19e40f18d930ad61ca406383790d82365c04b8617059e36420f1c1050256074a0efc46b02fe04ac6c941dd820a07744ee80e904160414063859110ee33ba0eec105015e074e074820b040a30ba082c10501d2082c1048075175105ae6cd88e31b390526419837c820b03a4102887c81d305240828481082e115442588eb057222fc38e80e9075505260828429020a052440a410582d6041420b884b016204ac46684ef09150606471817f864205fa082c16b00ea05ac10581d303b607740c0874d03f6114c34884170cf208245e5870914a2274442583db046e2f0c2b586c10c220bd40828bc4830306040eec8e304122f2a0c0c15f08d608245c48bcb02fe2f0c0c08455109621c20edc2091799074e0b581c391fa068e20b80839096435c04185070a7241f20d0c6110c2e37020c0c78302be1a445e58b890f560a340cd80230ac602ac355818082d7082c35781a102d6238486b87430a0e1a2c07f820502e24244621857d1892310416f85a102ae30e442b80c70b220ffc30087a7097a17dc3f8416b834219e410586af040a068c348884b1432031c0b5859111fa0b7c12581dd21ae141c61c8c43188215f4300885701f6168425e85f682d7031c235869108aa1abc62387ab0e1229444e8816b01fe30fc621856b0d82185c2be89ad0c561e0c36e831b02a906b607d8c38834702bc624408791c2021a0d0ca191029060e308904482ff1a443d587891979040647e85951096141c20b8539020105c610281ea82d7078c438415b8d160a8c2e841458b3221da095c729018e1aac5b2816b02e204aa019c639006604ec0ba81c2825716148bd86f90ee60b3c8fa40ad90ae03ec18180ac823f0bd40ad40e982762592072cbe501f62ee2043c68b0a0d00be0e684810152021c50e802f23c5029e08781070b32029a05fc591080101ee0e5812b115d00be03d83d6803f046488c401d803a00a401780af003e03941018d06805f007405f8353005e1d4c48080be81cb00bc00f8193003a0d3c425841513f2056c1288375012e051486b862b10a60d3c445815b04860ddc3d0825d182502fe0d0801e805f007405f835312020c040178614817f007c00e80bf01d20cf4147819303420734062847d05fe0c3c072811f16b503a600e801f0326097c0628986817f007c00e80bf01d236646d883ef06de05fc3ce8357089204bc48188fd1ba2287c16e88371b8a0e4430f8993139e16e20bfc0bf01d235ec00f8db1130a068c6ef8d9907de0dbc6ee87ab0f5e375c00e8457018e2d9405881ad030605fc21a82bd048620e416941ad8b1618d20d1c06d003903a6101801e805f1e7401740bf803e15e44c2401f803a270400f40a38f3a074a00fc01d0052007411e86ef003d00ce8468861017d00a604d87a303b50076019802905fa00a40198499003a028c1018d46814700a401988fd0d5a007405182031b91028e0d1801d01d200cc47e802908aa1d5c05182031ba1028e047844b035a119c458803311fa) (q (ReplayFast.packedGroup 6 0x50c052813b002601740e9808d011e190448586bb1ee502365d68473083a2764485834906b60f44074842d0119074e0be80850286029409d801303a6190404786bb11fa3dca0e9c08504162f0a0b3c209010a04ec0b3827c82fb04ec0be81d3041202140bb41d382fa021410481c184162e220bfc7ed002505f600987ed02f903a65db80e9173d05f610480850286029409d801304162f0c047864111fa3dcc7b786170b12216a0bbc9d906b62dca0b3c9d906b62e020a1c013126a04ee10486ab0196021400981e9206200cc224814302ce04ec5c98ba501d22ef209dc085002604ec10587ed171104ee2b581e90d5640c43e885af02fe1e24105813b1735059e5c68329173e0c345db41438fda09f209dc68f0336077a09ac20b1055043e865852f0b81032e00985090d561a1c0e686710962169c06582bb091e043c21585c0821f40942158435219614cc7bc40858852004c3208135010a043c3f6820b1a71043e0958085021e004c3208135041607a409d816708d605fc0a187ed1b65059e3f68d68827701d46d5410f810a004c32081350fda082c6da40858026043c042820b0fda1ca46a24085821e0214348825f06de119c0098641088e082c0f480ed0f92189c52588cf10aa1b6c32087ed0f223762076c5af0e5210fc6bc4085821e02143948d5a810b004c087820b01da059c4ee80851bb5043e09580130276118c0bb885702fa082c05781430cf21a3c0098d411a921eac2b587b70c2e34fc06380b10b1610ac08790cb06361e0c36e417d82ee03ec52588b102760b5c019836f08c61f820bbc01302ee1fb41058d4a82ef004c09d814302cf0b5c019844706de118c095820b015e055e33c8dcd1bc2023c3c4856b044202444bc86590bdd04ee0f480130b5e04ec0e9820b1a4d04ee33c813a828723f4116413b81da03ec12f820b088e07a41b78a4d1332292c4a5885708ce004c320812b16ca02bc0a78d750782023c1f5817c826b102c09d40ed802607a43f6820b1afd03962208142818b35fc6be8d730c2e0772009c0c50026082410581348027039450980c5002607a4104820b0b6201d43088b8917862e6c112821117950396062805d01da09dc104820b175e2f1408a85b103d20392076c0c5002601d4105820900ba09f45c48ba9178622c435581e920622e6c5da87130c39031621480ed0416031405787291b9d031610580ed02ae02bc02e8d9503d215e46bb8dad018a0e720abc0af1ba9050e1f682ec81db004c33c820b015e017407681431162055c0f480b10e5215e422c8dc71a8a35e430e8dae82af00cc0698d96828703b43948dda81db1a3c30885a101da22c412f81330af22d940a780ad1b5634e41e98949129a26a44ef816681db18442ea805d1b9a352c6ce83d3026625344ef80ec802719e4009413580ea2f12009c3b7041608240958013026a2f1423981150b62185c2558bd0826b1ac4307820b04120174308861b0b62424c845811501a62ed422c827d17122ea442d8b9b06de189c22587c914960e7c5e5401384160824095805d002604d413b8baf178a04542d886b901cb2e8427b8be51772038c0724135802604ac105820900ba24e413e8b89175207a45cd846b026a21443d380430a9613fa09aca4b026a189c2d0882b212607ea009c20b041204ac02e801304ee2ebc5f28bc517c604542d881e909ee2e8431d8bb8802713dc09580130416082402e827d17122ea45e586910896050c0fd909301a62ed42c38b9a82871a4402e8ba90b4204d40b187988027045423981cd00ba1a2c22881e90d56128c28490470ce2004c2d681490df60a6209dc173039104d6099820e81db37543938dda81d3189c1ce40c59a86189c6d6405d8cf20172053c0c516b60d2c4028219014d01761bf805d03c6099c35789c88133026411c407d8c42185c621405d86fe097c03e80ed00b901f60f9826700ba0dfc03e803d027603a435786eb00f208442ff86de80bb07cc133837f00fa00f409d868f01d202ec02e833b14ee01e40ab81f304ce0dfc03e803d0d1e04ec05d80e900ba0cec53b8079052a29444e886c105fa205a02ec1f304ce02ec02e815707fa0a041bf807d01d211ac0f98267007a1a3c35786eb051a01e408281630f5605fc0118a4f0dbe02ac4c0823905d602540bb8247038204d4191413b8c2213bc14b405d850204ec2cd837f00fa00f42ea8649082e0afc0e5805d039104ee0f9826706fe01f401e8295149e260452589ed017603a423586af0dd60a341408079020a00840bf80ab0dbe08e4345807f11f21e0c22582b0820f082c64d407d8586050c0f98267050213bc14b824d082e01f403c81070676186c0a285950445041e1a5859b20aa041a03ec1f304ce0a04277824d0d5e1bac03e88428177082c658407d852e105c1418343055e072c0e4833b027615c430d90cd028a281c11189bd0a9202ec03e807f0dbe1e241a64297841632a2126c1f304ce0a0430786390c92088c0a1814586760a0c14a8a5113a21b042b188170ae201e41a580c9028a093214ac20b12510a4e2c28ada8507082c83741078696166c0e58283021d02ee0e4810701761522141c0bb06450a06133837f04be204a13ec20904162f32133c37f04ce078c0f4837f04ce078c226827d08223eaa13ec26701f909e61048bee84ef08245c742698412) (ReplayFast.packedGroup 6 0x15ac3fb404b8026005419e834f06ae10a42bc8b65012e1ca40a785630b16082c02590910cf2016c04d80a31bb6370c6e7861b14ed028e848867903421b04502901f0e12342a04dcde11bb236cc0568dd280b735e46b48d7f015a35da025c7290852005418d8013069e0cf42bc80b108b2025c2b1820b2122162c21583570cf2432c3c1804b1a12224c685404b81da03146b440158026005404d8015019205540098015051e040200ac0130052004c28e820b190a329c009851d009619e422b806d196241bc0518caf02c615ac52889d10d82183c02d8ca9219a184465280151955016e0b18a4f123e1eac86587830fea31b43a8841f050e0f2c02d86d48203115c08940dd8e2635fc2318db4802b041400a8100812f0de404b80dc820316ac306409b81361614080410583120f8c121410380da004a080c33d021903d60f9822e81d703fc0d240e9925a1b9a071c62d0035030e06181f881ab240446b409590ca03d2049c37f03c500f61bf803c80f7048c0a4404b8126035200cc4fb075d005e27d852c802700643f681f30026005c13480170032004c05e8c64802f08240258017002607cc5b4404b802e02540258017003201744808649083a11440ae8a2f0fde11c4523876f039601ec1428723229d02a649c890512e212ca025c0130096186c19d404b8096005c04ac019083a004c2aa88a28097012c00b809500322404228859f0d16230420e8ff300ba046c7e2838712663e5a04ac0190096005c0098095083a18e448084510cea1abc19d882f145e054434785a101521b04503800b128a23044e3895e815315c42b9827904a205845de409580ba046a025c05d0026005c023c1f304122d8200bc01913ba07cc00b804b003211442238013083a07840dc80bd1f5631dc3498c6b18ce0dbc3e48c74802f006400b801300ba114405e8a2f008e244a025c05d002600640f9804a802f00644ee81f3002e00640f080130032005c02e804b088e0064228801300ba107448080bd0c723eac1738fc51fe60e0463a8c6718ee1a4c3e440178032277400b404b817a31a200bc1f30032114400b801300ba012c00c841d02a200642288017002610740ae8a2f1f56116404a8cc90422322a04ac15f19aa328c4d38c8e8097325c108841d1f560402023c41d20b2192439181c90232064200bc01913ba004c00c845100ba240405e82e703e610740a884511f5628bc05e89010cf2011c6348095083a114405e8901002e31d42b889610c921d8426481fe808f24943608a05203e011c0258585012b32fc6628cc3193e18ec644404b888e00147f8838118ea31dc3e48c66807f05ec81a40198032004c4094019812a164400c80c90152082c009805d0d5e1bac04681f3190a012c3a081f320de00fc05d404b8dbe085404781f30196252c503894d13be252480f829702660a3433c906f0176256c458846b06760e244688c9b0f4e012c11386110b4228d2054c0950032017c035809580260064055820b03e601e440980c9190a041435786eb051a025402e808d01521b7c04c8023195102a600980190156082c0f980791026032464281050d5e1bac14683b7012b41bc3978cb080bf160c2a7404b8c6e05ec11a4047992e326438481008033004c4098013027a006201fc46b0c821e4447e88550216233c071810680471eec21580e8803307cc0238013041632bc63c86bb012a321400c86df0f12023c13982208033004c1058095190a041402386bb0d6201746488449195e31e4555805f007e0a343d5846b0e121f240cd8023149e0dbc1b887870f0a260448f82eb0ff2012c396801912d2461204ac013041631e402e8c91195e011c04a86df011e1e24224805f04ba1b7c35d86790c2e089c2bd812707aa075a023c013041632bc63c805f0152321410886df01d61aa42c28773043e10c440384af008d03ae65782110dbe19e405d828314ee03aa054c05f015211fc07440a98026082c33c8caf18f2017c05d828302fa1b7c3c4856b011e040c3608a51140e1a244de88430a420d0c56d85050002162c618822705f2051201fc03f01750256009805f01520cec30b809481d712a419d409581d6089a02fc1430416004c02e86af0dd6023404a869103e60a5c657813b190a1c2404c8a4b14a21b7c4a589d1019601fc08482390ac6017a09dc05d002602340f986af0dd6059c0bb86de812b07cc00980bb00261abc375805d011a082c14b8caf02fe321404c86df0276061430d86110676089c352886b012902661e9826f0441025613d82390132025437c854924790616009820b0d5e1bac02e808d02fe32146578211076e1b7a0bfc167030905f600981778526210a09dc13b0026017435786eb011a1b7c09e81f302cf0a5c03c815f8f1215ac1ec4143802604f62c8813c8153164c054413b876e01ac09d801300f215c4413413d90ee210a09dc60f0b0a004c02e808d041619e483786c1140e252c084807f03e6032e119829681532b6c421408d841607cc64840858296073c890401382fe023411280cb010a004c054856d011a120425682ba81d323ac329871b057102a60098085011a07a41b3815f11d602a432984851fbd023603a81cd0026023404281fb0c5e168c35381750c0a46f43a485250b4618bc09e84ba811b04ec0468209010a05dc04281c0811b08240b3817d010a))) (q (ReplayFast.packedGroup 6 0x1d3419f8457143e1e743ad826303f6018441b865d00b240c409985a1008a16dc4ed89e507ee254c14581d710b201fc4d1404d8412000c0358937008601ac001827d11ce01345e1808f0536029422388b1102a204c35b86bd00c20a3423586ab206201141c483f7178a25244b98903109219040eb878309223dc2035c209040a000c470806b0fba2d0a035c00311c21f7403a88a2809b238403289390006204c02680d900d501be20581b7037d01ae34586ab00be0a8a030c00302d501660018bc511ce2f92022c003177e239c5da404391c2063c104820b000a08540018bcb17360edc0368bc31712008c04c8bc4800b01b4002403d82ba03f2002c8e1031e000c10a84510e6a1b8c1b24003800a23841ca800500061abc05780e88007001403a8003007a01ba001c005000627741294003800a000c01e804311c20e544204043800a000c4ee813900c100f600281e1000600f40688060807b289c00240358d16010c28480c302d90016002803d02e200d401e80050e5207cc3fe403d806a00f41db80fe807b00d44708317085621ac3eb8625000a18e4022816f02f200f437c804d0bea430c39d88ad083e0d8c2978110808b0c5c2198095085621ac3eb8437134a211c460403d806a23840368058806b0014001880d0852089a002c20b000a000c11d80eb000a238401a80050006238405f8a79010d00d605f863907461b940bd83bd10e61da415a8256800b00d4002806b01fd00d601a88e1000a18e442180c1083e1dac35a83ca806b1ca4002c06b0416000c11380031b8e2704001821511c235e46ed846b116200f46cb8d45051a16442bc80b1018e36bc215887707121d5c682400391c2000c2a88004804f11c41a383950a2a127c217840507e9001600288e3004e000c0f48044800b001400181e900f1009e10b8003840a000c013803500fa238c05787b880fb00140138003015e03d201ac00308ea1efc01a892d004f000c470802707320014057806f83e601ba01ac0af0005009e5138003800600143578987040a10a40f5400384162384001802711c600d423d804583e602ea01ac70b0005009e00180050e1601e2001c1f30d7e1adc00280270ffa041c642806d08c601e43578aa108960a341db8003011e08843c4897912ee24844d981d70a42049c32c80231262032c1b687eb0119009e01388e3006a10a46bf4035804e238c01a806d0a3a0d3c6854035800a009c47180330852037404b88db06de112c0958156804f00146d980270a3a0d3c6844027800a35f4231803311c235241468429025602c46f088a9085622c43ab83890135001600289dd004e1b34049402793820014337859111c200144ee8139061624b41af841b0ed609c441182870e8e0a2414385cd048a00448324005800a175435780b905be009c04980a7130d009e00288e1034500161058005004e23843ab842b0d5e02c44c3402d90d204bc2874027804e166c4e0800511c200b43cd827100f900b62ea86af0afa19e41028c3f185e31040518c1c804f175435780050c9615f40a386bf004e16447c94027840a21a2002c8e1015a1a243ad87d30baa035c424864103aa009c26a859b0ed209fc45c812d246e00d435e86bf1e723f348008005005a01146728cf904921402013c0ad0c822384344875b0baa08540ea8791126a240c42482e10b4a1d2c060812d0f1e19943cb8757086219ac379875f0c7e1af435f859103263fe48008005004e3ce2056c06b09163be44e086790baa1af401a80ad1a06336468280a38b42028a056c0330119028e09989b107a501be63a88e318ed00d61a58591006a03243e2855b00de04a204dcdd311c6375204bc86f1b65016e21481cd00b61754025868b0a12031c35581e901622d94291867108563274087915280b701ac025c1f3040a00a4025805b06b202bc5f8405b805220ec0f48029040a03fc33c805b020a02d441d80970852042202dc029107607a40148205016a285c062805b012e026c05680a308d6060408040a38052081407f80ed014620ea05ac04b06ba00a403ec2050416303a025c04b0052081403e80e301fe042c5ff8c031802092c34780b5180e15ac3608a05140e179480f894b181203ec0b18bf917ea0adc0a08bf707a62fca05ac029040a042c07f807d0496300c025866f1802024c02d81470266179405a8905181211bc24f8f971256223c42b8f9c821702bc025c0290d5e261c214804a8213081407f80ed0d1e031450b88ef01590416357820b0af901f63f6807c8203082c60e40ed8416310a051c4570052081406280970af22d94865814f0f06028a062c20b187d028e34780ad08d608141058c47187215ac3d5889308921ba416c80a2815b08141058c48814708141058c4901d630e442b836f0f5901f603e809b805210a441d40978416309a03ec7ed009700a4025856307f620ea025c04b005220ec063815480b7024c0198bf6809700a433c80ff040a20ec10589ad01d6424403e86c1140a407c2bc81ac8053004c377801583e6004c036804b0026082c00a8029194d0056105804b00b632a48378013002a0d5c657833d190a32c40b18a5113a2293c48f87ab063619e42b5895b0d821fe465286110ea2162c12a8caa80b7012c105906f002600541ab8caf067a32146588163149e247c3d5831b08ae00a48658ca70f06) (q (ReplayFast.packedGroup 6 0xc06280fd017a02ac345803504361124081836f007a02e405d866d064e1eac458828b0249030e09880c281531f4c083400b803a004c05181230016080c076400b92021fb4005838b0151049e0f480fe8247007409140bb840202ea091ca191316004e009817507190456224828d0112182c4a48232802705d431c8729022a107c00989a5122e008602680288027222431c8175211a004c49e86d30cbe151448a4013a11610ac31c908d110622344448865083e034c3948175022a004c3be89148027267c2a28553005200e440d88230a520d82002c01d1316001400e87d30025001604b800501a642348498175014202ac074802112fa189c0e280c0800b025c00e80ed065a1f4c00288e103f61a5409180c103d202843d5851b0c7602ac84780e88247007407680890896025c34a87d3000a238409181e90141048e4258455012e130438281e501a1007e2e4801e823710ac152411997160072089c58f003904463308fbe81370444001809b03da330a04dc09b022603546e541138222080c0014111948a026a07ac0f502222dbc08985d5031a2f2c32b820316ad044e08985b08223046407a811112da2d5a08cc1d921f1044608881f71795044608985b102221fb407a890713362fbc2288be302b2157c5de41138d9603d2088c01b12ea03d2064c8ff12020322087c7e7021e3f642748fda821f137c2708fe0821b00742c786a102171a1443640df91fe14da03dc07b0ce100ce01983490216037c249800a81bf037c2388ffe8217240422680df20f5042622585f90561037e1a484950822002a022c1ef008900ce019835b01be0d641a080ff020f240401c40df8682037c1ac80d516be1a747e882010c8e2fd206fc90715e21a741ac83411fa2037c0f68647168d037e0fa86470005027e2a58068801306547c081b48003002406f843d086200043c182cd013d04164708039012a239407a40bf88f2188c885404d840e013200dc0bf0036325c08280d51b35041600d8c97017e080c32b8c36803707b461b81f11b3602fc0f789d31765000e001801a8073000c01c4103800613e2080c003177503fe0018ba281fb000c61440f580062faa076c003179103ae0018bda81d3000c6d840e780062f82071c00318b103860018dd081bb000c5b640d980063112068c0031b91032e0018dc48193000c6ee40c780062ec2062c0031869030e0018da28183000c6cc40bf8006369a05ec003187502ee0018c608173000c62f40b58006313a058c003172102b60018d56814f000c6a340a380062d52050c0031af5026e0018dea812f000c6ef409580062fb2049c00317a902360018bc917760fb45d8402f836e00ba02ec79d00ba1dac1a888fd0f19021e00182071af501f600182071b6101e6001841880bb173c03c908d143a423c10388fd0006035c02e81fb00be36c442b807d01ee039c78780871102287a043c76b083e0d446c0874b0f8101f600180d700ba07ec02f8db110ae01841a8876b00063664427879d04c6115c50f82d1103a374441e80a102660b1c0a58f8680f310d414884ea80d7000c2854061845601742e1841310960a9c46682ba80bf000c1038dde80bb240419b405b8006203a00ec0030039016629885c48097012c0018228809b000c683404b80062f245c8831d1745011e20f823c808b000c639404381c23cb2019c00319d500a60018b7c804f2404005401580060dfc30a401391d60012005c0030299001600180391791000e1058005001608140018013002a29b402d802701d900563578f7f130d004e002800b002a02bc0018205000a002c009801580161abc02189868027012c10480148017081440a80fd08e61144480849b0836202a002c0030026001400580030052004c357803313120b0402340058006004c002800b8eb2000c0148936800b001403a8003005225bc00940058412000c01480130e9a16c433c80050d5e09f44c48b9b0016098c47e8bc50eb6287c09985a10c22197441b85b72062276c1d9813480170014001802904fa0824009874d0b6219e45e587091496002c0228bc30f1621745e288370266060a022c005000600a413e820917961eac3848a5113a229344cc846b0026115c357898908921d342d8868f0cf215ac360860f0c221aac5e29031219604d43c1836f10ae145c449885905b2107c1d083c2808702f407440279202009a01ec50922a900d601a86ab039a05a402f870d02b500be0b983e4802b000c5a5805b018e310c01a8186800b001400a8481005e02c440a402f8006040a00ac00500061abc4c38015131100164ea8003000a0814017803300da000c02e801317ee07f45a4402f86fe23c4228803d0d3e00ba01ec20508ea07cc01e80bd02ba2fc2002c2db0095000e002804300060114473827c808b08240218045000a000c026404391c2063c0028043000600cc4094045841208540028003008601144b18937006501365e588e3179901160ec80050006204a002c20903e60014022806b0006238438888f6808b08240f980430006011403a8b60808b010c00182051691010e02280030086013447488e303b50116104804d008a010c00182ca809b08240268205008a010c0018b5711c62d62026c209008a010c001807503e623da022c209009a010c001806b04fa22c440a88130d6e1af447088cb0892) (ReplayFast.packedGroup 6 0x3d240318f36810703dc0788f06810318f43218c0a80fb3cec28c8f0880f31d148fc40278ad2009a03ac575004d01be272802680cb1384013406389ba009a030c4db004d017e26c802680bb13a4013405b89ce009a000c1210001007e0dd801e80af17ec416405392ea0052026c3f307e233b2025c99d181d011e01390b9021d010e0318026807f06f40014033a27a080c0f68b628063069c0d58f42805f159c0134015803a0052012c8e10072008600e800c802b003400a802114324312010c497002b009427b8025002a008401984f280430054006802503d2021a00ac015001a00c43e9803910c6009422a82d7064e00bc03e88eb1096105c02f8857007e011c01082a705ea0ea436c80431ef5011e01887d30072105c4438885009a0b5c4fb403f801a0d9c0308368805f01d4012c00d1312011c2a08988802b003422a8861005e105c005898900ca011c1b9817b08de0adc2de8a3f07be00541b28259054209b401f8025074e17c42f581d10a2222d43384047815200c2017c00d05ae034c4c4840f006622dc02d4027804e011c4d08ca50196195c0138acb01ae011c01389a1005e3292013c0270676012c05a8201015e024a025c96d003a024c48080390fa611440598030808f0cec08680470676195c81c4047803a081c0494035948a000a017c10d178100260ca819f001100a601487d3145a00c2014ca2d0a8200744c48029003a262c205878f0f2e11e40b9802f107e121c12d8020805323f4014804b19ea0d5402e875a8053011c01488fd06960074044859d0bae230c40d88990069012e2a088fd0096230c342805c8097015c47e805300f2211c10e80290096206c023842d08561144037858d131501be0db840b00de0f8412d836080f323f42eb88bd12a2017632e80b90019015e02b8685001a19742a080b880af00a447e85e11185012e47e8053008e1d943af876b043a15040254053907a0dec32f88bc80970aa41b0404791fa00a43ae881d0ed6011c00e8020808f00a447e881d0ebe1d9434285d7118620f444b842f043a1e0433386ce80531f4c516801d006200a43b588090eba008201ac89710fe10b4215826a80531f4c51680310a8223f40148a2d0fa600c402e801d008e0032014c0790fa628b401888030eba1e5c3c781b70f3a1e6c00e805711fa102c453883d0052003405280350e5602040258f5f1eca3d8c7ad8f611eba014c26c8a0880f31f4c516803110061d74081406d80da031409980e280db04bc0614047808e22f202bc05700bb211c4224057900223f43e989510bae22f400e800d0062011e32e80b88053211c34d40278d0a037c0c6833a804703cc24a80f8802b114429a400d801a008c00a8027089e00a2013c015004e0404011800d01da01b404a804700d602f402b80c7001616c40728325024d015e20b8029109608dc08f40159316003423980150cd2031a00ac0570029009e013898b09ee0032013c00d00460d5413a80268047008c02e807900661d7203cc05d01fe008c00682651315017600680230e42025407e804700d602c414683210a8203b405e872f1052262a011c1010162011c02e80c7001a01ac00581e90b6203fc31d8095076e008c075809901cd0176080804700d602c40068a1901da262c02e8095090207a415d836704c208c4014405d80ba112c07e812711ca0cac14687ab1022058c39789b5149e033c876405d88b2116c231846701da00cc04a88f5135d011e02380579316242c3ee8028808f00343e984f70061003624b805700ba262402387d30a820032023c0eb00ca02c404780950cfe03740358789004e1074023844b08da22c41468321012204241b684a080cb27a4160802680bb125c513898880af262449c8057004d011e07f8033116d01168f18055143900c603580c9001a00c40018939040e0362020c449088a0302018c06b001a00c4026890508a210741e880448063107c018800d00d615542e1403581ae02b2018c00d00d6011c018822511fa00d40f4808700ba0102023c8fd10960a9c02382f50fd604dc1e4404180fa017c23388b100f20dbc10380a7022a038201ac41f0ed60c12018c45106b61d52006c0c900d6003400e80a3003a2854014400d803a0324051806b003a040447e800d07d6020c046400d803a03b447e844508b626240e180c706de003422b879d143e0ed437f8837012a039c4588133042626344c9860b12420a2c119807f05a20d44014400d803a23f400680e7109219040238028801b007405880ed11fa070c063836f088a116c33e813300ca20dc423883d042600c44c68993012a26544e78921116208cc3058035053e0a2c146829d0f3603fc069819d03f601041b585a110ae1cfc11f821d0b6e00342ec87491f69019600e81c3018e04cc05888fd00ca029401a8029083e011c13f85cb1ea903260c980c9020700744c540fd8d2a040a056c08b006a02b2064c06b120a032407e806a8207002c2d840fd88a2007410080dd08e612741ad80288193064c0ec801d092d02f600e810480d7007407a806b003a03d401c8483019102ee47580388173431481885c28157000c0a381b281131a1400e403d8d0614244dc40358112023c075401b825e006a009c0131e961f647a740138faa1f947a8400b8016035c09180130d4e07344c5820103d2424c1dc847308a2)))) (q (q (ReplayFast.packedGroup 5 0x24e0e68091804a062a02fcf311e5e017c79a40359572010c01a408d804e00d2018c0311e61018e0d381b11f11005e016806b0b9600ec2e48527002e19c4378808d023a018c2d6408f8e2a01042594033805a01ac3388033166e1bc4259408d8076232201ec021007a00dc25c86f10dda135c2d6401380263c5a033c06500be3c5a025c04b004e1712019c04b00d616fa018c1a91e2d00a60198066803701340148030800b006c002408b82160012040c081000900f601e80048113027c00240878222001203bc0770009021634b800481070594002407f903e001203ec5d7000901ee2b2800480e301c4002407595e20012039cb79000901be077800480db1b14002406b8d860012034c63d0009018e319800480bb18c4002404d8d3a0012025c6810009011e484800480871a8400240418b02001201fc8ff000900e64868004806b1b4400240318d9e0012017c6c9000900b6363800480531a1400240278d060012012c6470009008603480048033190c0024015804e012a006c019005e0032005c8670f6100160108029020e081c06b8005118a0282002c0d7131200b4240802500d6081c01c8005039a00541bf820101b215bc03a80d10c92002c355868b10ba1424254809d112a45c404281c6805b081c01680e900d600140e6801506fe010401c80d70176025c00586ab004a218c2b786e901a20a2c345850900f61f32012c06b040e001422b8039012e00b407481cd002a009406b800b0d56218c07d8695149629844a5878321960384119807f011613b40684015802a081c01c8901018100be017801901e90036018800d007e266c3f68bdf17b2010c5db86cb0b62056401a40438a8200fe039800d007e03545e1403f801a080c32b80028063014c5d64005800a029a016c4f70a82040a013c04d010d008e7e98f2100ca3f5200dc68305ed006603a80270135004e78d805f1e29001e0c980130232001a009c013003217140c981a90046083401640198326051c3de883909661bb40098019006200a400d4031805e00c40cc8f3e806300fc0cb806500621f947d49005019a3ff2018d0031ff603347d340198026171441c90b90f7a069c02e4013a172010c009819300da00c40d58f410d8e0062018c6c903563d02009c4b30e3e064c03680130d9220e436388bc8027010c2e28839032601b42c7858d000e006c00980470a86151406d87d50061011e0c980ab0b8a42e4031820d0356020c0168495008d004e47087e50026151c06d4043832601b4021858f000d017603e8f46807f06bc02e806f21723e5200ec03f003a240401f800d005200e2043c04b19f20fbc67740639e8a) (q (ReplayFast.packedGroup 4 0xa14144887904b614242ab906b0041001660584b5017e01dc0024029803a0094014402b804a073400e8029823200a2008c02b00ba01a400c891100620044605803c8063017403480191222009c26991f50dee1bb4037839b0f5100ae02e8069003204a405b801d004a0734018909b005500c600c8069016e009402e8129039a0074008889100570a14178401d88a2007401c805d004a126c2af84730315007e0208116803b01a4012801d0012014c0a34013a05a229a007c05f001e3fac02d8fec801f01940308fee8003017403480250002228401a80010017226c03e400180d2003c03c80010b8a012c026807f00aa00c2000c069004a003c03c801f000e002c000400d809a022a003c003113e001c009806703623e32005c047010e009c03d853b15720202000c119012201a400f800f004a01e4006804f00da01fc010808500aa00040248ab9005611e400585ec809f01d40064031806e14ac25c804f0de223ca007c02500d2003c00f8119012a22840238083001b000c006806300610256034800f010e025201ac08120fa00d204ac04d0aad015e338917100ae229a033c01300ce016c7c8400f827e259c488800f00de17b44d540938aee024602e809100d2009440280850969024603480370b8a12e437885ed00ba024c90880430121) (ReplayFast.packedGroup 3 0x1ffc1b0801500450016000802f003201a405b805d004a0a141448005000e3c7c40283dd0025001e0178051003e229a002c2fb00e5000600c80290002024c8f1400180d2009402e8019005600a40028001008600c400880b7003a009c01b8805000e003c868807b086610ac23e83a5002a020c01091690509009e034802500ba00640148001002212e425a807b010a009c021852b049e11f48ae8082800b010c05b803b1266430425c8c0b0de200140f39210800b009c17b8071119a051a000c029008600c40088019004a01a42bb800500760002018c01900d2227404690b88003001401b804308f2434405b8001000e))) (q (ReplayFast.packedGroup 2 0x149c02b400f8a7e00ca003c01900d2023a002c001003201a4047802500320004089806b0056005c03480590fc6004405b801d00ba0014003800f100a4344004811b0112000a007c001005a00bc00c805d004a01a425c902d096a229c29381530ee2478c0228332800f409478f870f00e610cc08d88050482) (q (ReplayFast.packedGroup 1 0x1a40008017000a001c02080090005001e016806b157212e425a86f10a4e23ca002c001005a01ac017802b00320174034800508f243445058007001e) (ReplayFast.packedGroup 0 0x1f801b001a01a400c87e3001600ac00c805d004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38604 : (runProg 6 (evenMask 217) (s38604,get4 s38604 0) p38604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h68 h78 h80 h98 h103 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2869,Z7797,(R u1 Z3 1)⟩,⟨(R u16 (R u14 Z788 14) 16),Z3741,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1444,Z4930,Z1444,Z1444⟩,⟨Z2235,(R Z5958 u68 68),Z2235,Z2235⟩⟩,⟨⟨(R u14 Z249 14),(R u124 Z3081 124),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1036 u68 68),(R Z4058 u20 20),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u93 Z1595 93),Z5218,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2356 109),Z6354,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z383,(R u126 (R u124 Z3303 124) 126),Z383,Z383⟩,⟨Z1184,Z4451,Z1184,Z1184⟩,⟨Z1861,(R Z5363 u20 20),Z1861,Z1861⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6719 u68 68),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z555,Z3540,Z555,Z555⟩,⟨Z1309,(R Z4798 u20 20),Z1309,Z1309⟩,⟨(R u103 Z2058 103),Z5545,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2731 u125 125),Z7177,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2890,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3818,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1469 29),Z4960,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2260,Z6030,Z2260,Z2260⟩⟩,⟨⟨(R Z295 u78 78),(R u124 Z3097 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1107,Z4194,Z1107,Z1107⟩,⟨(R Z1658 u80 80),Z5253,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2412 109),Z6430,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3337,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1205,Z4539,Z1205,Z1205⟩,⟨Z1948,(R Z5411 u20 20),Z1948,Z1948⟩,⟨(R u113 Z2557 113),(R Z6818 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3582,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1350,Z4819,Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z5620,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2778 126),Z7344,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z2976 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z932,Z3866,Z932,Z932⟩,⟨(R u29 Z1501 29),Z5005,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2284 124),Z6102,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z332,(R u126 (R Z3207 u125 125) 126),Z332,Z332⟩,⟨Z1134,Z4250,Z1134,Z1134⟩,⟨(R Z1788 u39 39),Z5280,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2456,Z6498,Z2456,Z2456⟩⟩,⟨⟨Z505,Z3422,Z505,Z505⟩,⟨Z1232,Z4734,Z1232,Z1232⟩,⟨(R u103 Z2008 103),Z5455,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2605 113),(R Z6863 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3645,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1383,Z4849,Z1383,Z1383⟩,⟨(R u98 Z2170 98),Z5710,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2820,Z7544,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z3024 u60 60),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z980,Z3994,Z980,Z980⟩,⟨(R u29 Z1557 29),Z5050,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2315 109),Z6186,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3264,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1157,Z4315,Z1157,Z1157⟩,⟨Z1828,(R Z5323 u20 20),Z1828,Z1828⟩,⟨(R u49 Z2495 49),Z6630,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z531,Z3491,Z531,Z531⟩,⟨Z1248,Z4771,Z1248,Z1248⟩,⟨(R u103 Z2029 103),Z5505,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2662 124),Z6974,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z769,Z3712,Z769,Z769⟩,⟨Z1408,Z4884,Z1408,Z1408⟩,⟨Z2211,Z5749,Z2211,Z2211⟩,⟨Z2849,Z7667,Z2849,Z2849⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2873,Z7816,(R u1 Z8 1)⟩,⟨(R u16 (R u14 Z792 14) 16),Z3762,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u124 Z1448 124),Z4936,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2239,(R Z5978 u68 68),Z2239,Z2239⟩⟩,⟨⟨(R u14 Z261 14),(R u124 Z3085 124),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1041 u68 68),Z4078,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u16 Z1625 16),Z5226,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6374,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R u124 Z3307 124),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1192,Z4475,Z1192,Z1192⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5369 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2526 49),(R Z6725 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z560,Z3547,Z560,Z560⟩,⟨Z1322,Z4802,Z1322,Z1322⟩,⟨(R u103 Z2062 103),Z5572,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2750,Z7240,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u49 Z2895 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z907 u20 20),Z3826,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4974,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2267 u60 60),Z6050,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R Z299 u78 78),(R u124 Z3101 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1114,Z4207,Z1114,Z1114⟩,⟨(R u98 Z1749 98),Z5261,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6446,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u14 Z460 14),Z3353,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1215,Z4599,Z1215,Z1215⟩,⟨(R u98 Z1956 98),Z5424,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2577 49),(R Z6823 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3591,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1356,Z4827,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z5646,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2792,Z7376,Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u126 (R u124 Z2984 124) 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z954,Z3881,Z954,Z954⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5011,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u124 Z2288 124),Z6122,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u103 Z336 103),Z3216,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1140,(R Z4262 u20 20),Z1140,Z1140⟩,⟨(R u103 Z1797 103),Z5294,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2478,Z6518,Z2478,Z2478⟩⟩,⟨⟨Z509,Z3451,Z509,Z509⟩,⟨Z1236,Z4738,Z1236,Z1236⟩,⟨(R u103 Z2015 103),Z5460,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2615 113),(R Z6873 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z3656,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1391,Z4854,Z1391,Z1391⟩,⟨(R u98 Z2177 98),Z5720,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u103 Z2829 103),Z7563,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u124 Z3030 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z986,Z4007,Z986,Z986⟩,⟨(R u29 Z1567 29),(R Z5195 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),Z6210,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z363,Z3284,Z363,Z363⟩,⟨Z1167,Z4342,Z1167,Z1167⟩,⟨Z1838,(R Z5334 u20 20),Z1838,Z1838⟩,⟨(R u49 Z2502 49),Z6654,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z537,Z3500,Z537,Z537⟩,⟨Z1252,Z4777,Z1252,Z1252⟩,⟨Z2043,Z5521,Z2043,Z2043⟩,⟨(R u124 Z2671 124),Z6984,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z774 u80 80),Z3719,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1412,Z4890,Z1412,Z1412⟩,⟨Z2217,Z5802,Z2217,Z2217⟩,⟨Z2855,Z7683,Z2855,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2878,Z7846,(R u65 Z19 65)⟩,⟨(R u16 Z796 16),Z3793,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u124 Z1452 124),(R Z4942 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2243,(R Z5998 u68 68),Z2243,Z2243⟩⟩,⟨⟨Z270,(R u124 Z3089 124),Z270,Z270⟩,⟨(R u93 Z1076 93),Z4094,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1643,Z5236,Z1643,Z1643⟩,⟨(R u45 Z2385 45),Z6390,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z3318,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1196,Z4515,Z1196,Z1196⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5377 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2549 113),(R Z6748 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z564,Z3566,Z564,Z564⟩,⟨Z1330,Z4808,Z1330,Z1330⟩,⟨(R u103 Z2066 103),Z5598,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2764,Z7257,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2934 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,Z3843,Z923,Z923⟩,⟨(R u93 Z1487 93),Z4981,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2274 124),Z6070,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z321,(R u45 (R u29 Z3121 29) 45),Z321,Z321⟩,⟨Z1119,Z4214,Z1119,Z1119⟩,⟨(R u98 Z1756 98),Z5267,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u16 Z2442 16),Z6462,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u14 Z472 14),Z3370,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1222 u20 20),Z4671,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u98 Z1963 98),Z5434,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u49 Z2587 49),(R Z6831 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3596,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1360,Z4833,Z1360,Z1360⟩,⟨Z2152,Z5658,Z2152,Z2152⟩,⟨(R Z2810 u39 39),Z7514,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 Z2990 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z962,Z3885,Z962,Z962⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5017,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2299 45),Z6142,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3235,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1145,(R Z4274 u20 20),Z1145,Z1145⟩,⟨(R u103 Z1809 103),Z5303,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2485 u80 80),Z6582,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z513,Z3456,Z513,Z513⟩,⟨Z1240,Z4744,Z1240,Z1240⟩,⟨(R u103 Z2021 103),Z5469,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2628,(R Z6880 u68 68),Z2628,Z2628⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3677,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1396,Z4861,Z1396,Z1396⟩,⟨(R u98 Z2182 98),Z5733,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2835,Z7625,Z2835,Z2835⟩⟩⟩,⟨⟨⟨Z194,(R u124 Z3034 124),Z194,Z194⟩,⟨Z1019,Z4027,Z1019,Z1019⟩,⟨(R u93 Z1581 93),(R Z5199 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6242,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u16 Z367 16),(R u126 Z3294 126),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1173,Z4385,Z1173,Z1173⟩,⟨(R u98 Z1846 98),(R Z5342 u20 20),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2508 113),Z6670,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z543,Z3506,Z543,Z543⟩,⟨(R u29 Z1261 29),Z4783,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2047,Z5528,Z2047,Z2047⟩,⟨Z2677,Z7019,Z2677,Z2677⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z3725,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1419,(R Z4921 u20 20),Z1419,Z1419⟩,⟨Z2221,Z5846,Z2221,Z2221⟩,⟨Z2859,Z7711,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3799,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1456,(R Z4951 u20 20),Z1456,Z1456⟩,⟨Z2249,(R Z6014 u68 68),Z2249,Z2249⟩⟩,⟨⟨Z286,(R u124 Z3093 124),Z286,Z286⟩,⟨Z1091,Z4103,Z1091,Z1091⟩,⟨Z1654,Z5246,Z1654,Z1654⟩,⟨(R u45 Z2398 45),Z6414,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3325,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1200,Z4531,Z1200,Z1200⟩,⟨Z1940,(R Z5403 u20 20),Z1940,Z1940⟩,⟨(R u113 Z2553 113),(R Z6757 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z568,Z3575,Z568,Z568⟩,⟨Z1344,Z4814,Z1344,Z1344⟩,⟨Z2072,Z5603,Z2072,Z2072⟩,⟨Z2773,Z7285,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z2967 u60 60) u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z3855,Z927,Z927⟩,⟨(R u93 Z1493 93),Z4991,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2278 124),Z6086,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z328,(R u126 Z3199 126),Z328,Z328⟩,⟨Z1125,Z4234,Z1125,Z1125⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5272,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2452,Z6478,Z2452,Z2452⟩⟩,⟨⟨Z489,Z3382,Z489,Z489⟩,⟨Z1228,Z4695,Z1228,Z1228⟩,⟨(R u98 Z1969 98),Z5443,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u49 Z2591 49),(R Z6856 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z594,Z3619,Z594,Z594⟩,⟨Z1370,Z4842,Z1370,Z1370⟩,⟨(R Z2160 u34 34),Z5693,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u103 Z2816 103),Z7540,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3020 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z970,Z3983,Z970,Z970⟩,⟨Z1553,Z5037,Z1553,Z1553⟩,⟨(R u45 Z2309 45),Z6158,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z354,(R Z3259 u125 125),Z354,Z354⟩,⟨Z1149,(R Z4310 u20 20),Z1149,Z1149⟩,⟨Z1824,(R Z5316 u20 20),Z1824,Z1824⟩,⟨(R u49 Z2491 49),Z6606,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z522,Z3467,Z522,Z522⟩,⟨Z1244,Z4750,Z1244,Z1244⟩,⟨(R u103 Z2025 103),Z5494,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6951,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z724,Z3696,Z724,Z724⟩,⟨Z1403,Z4869,Z1403,Z1403⟩,⟨Z2198,Z5739,Z2198,Z2198⟩,⟨Z2845,Z7653,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3042,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1026,Z4045,Z1026,Z1026⟩,⟨(R u93 Z1591 93),Z5211,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6270,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u16 Z371 16),Z3299,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1179,Z4422,Z1179,Z1179⟩,⟨Z1852,(R Z5352 u20 20),Z1852,Z1852⟩,⟨(R u113 Z2514 113),Z6683,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z547,Z3533,Z547,Z547⟩,⟨(R u93 Z1292 93),(R Z4788 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2052 u39 39),Z5536,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u113 Z2713 113),Z7087,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z784 16),Z3735,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z4925,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2230,Z5907,Z2230,Z2230⟩,⟨Z2865,Z7769,Z2865,Z2865⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2870,Z7798,(R u1 Z4 1)⟩,⟨(R u16 (R u14 Z789 14) 16),Z3756,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1445,Z4931,Z1445,Z1445⟩,⟨Z2236,(R Z5962 u68 68),Z2236,Z2236⟩⟩,⟨⟨Z250,(R u124 Z3082 124),Z250,Z250⟩,⟨(R Z1038 u68 68),Z4067,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1606,Z5222,Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6358,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z389,(R u126 Z3304 126),Z389,Z389⟩,⟨Z1187,Z4467,Z1187,Z1187⟩,⟨(R Z1869 u68 68),(R Z5364 u20 20),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2522,(R Z6720 u68 68),Z2522,Z2522⟩⟩,⟨⟨Z556,Z3542,Z556,Z556⟩,⟨Z1310,Z4799,Z1310,Z1310⟩,⟨(R u103 Z2059 103),Z5554,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2734,Z7207,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z3822,Z883,Z883⟩,⟨(R u29 Z1470 29),Z4961,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2264,Z6034,Z2264,Z2264⟩⟩,⟨⟨Z296,(R u124 Z3098 124),Z296,Z296⟩,⟨Z1108,Z4199,Z1108,Z1108⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5254,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6434,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z452 65),Z3339,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1209,Z4550,Z1209,Z1209⟩,⟨(R Z1949 u34 34),Z5418,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6820 u68 68),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z573,Z3585,Z573,Z573⟩,⟨Z1353,Z4821,Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z5633,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2780 126),Z7345,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 Z2978 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z933,Z3868,Z933,Z933⟩,⟨(R u29 Z1502 29),Z5006,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 Z2285 124),Z6106,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u103 Z333 103),(R u126 (R Z3208 u125 125) 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1135,Z4251,Z1135,Z1135⟩,⟨Z1789,Z5281,Z1789,Z1789⟩,⟨Z2466,Z6502,Z2466,Z2466⟩⟩,⟨⟨(R Z506 u78 78),Z3427,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1233,(R Z4735 u20 20),Z1233,Z1233⟩,⟨(R u103 Z2009 103),Z5457,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2612 113),(R Z6865 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z3647,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1386,Z4850,Z1386,Z1386⟩,⟨(R u98 Z2171 98),Z5711,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u103 Z2821 103),Z7545,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨Z159,(R u124 Z3026 124),Z159,Z159⟩,⟨Z983,Z3998,Z983,Z983⟩,⟨(R u29 Z1564 29),Z5053,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2317 109),Z6198,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z359,Z3272,Z359,Z359⟩,⟨Z1158,Z4319,Z1158,Z1158⟩,⟨Z1835,(R Z5327 u20 20),Z1835,Z1835⟩,⟨(R u49 Z2496 49),Z6634,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z533,Z3493,Z533,Z533⟩,⟨Z1249,Z4773,Z1249,Z1249⟩,⟨Z2030,Z5510,Z2030,Z2030⟩,⟨(R u124 Z2663 124),Z6976,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z771 u80 80),Z3713,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1409,Z4885,Z1409,Z1409⟩,⟨Z2212,Z5757,Z2212,Z2212⟩,⟨Z2850,Z7669,Z2850,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2875,Z7825,(R u1 Z9 1)⟩,⟨(R u16 (R u14 Z793 14) 16),Z3763,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u124 Z1449 124),(R Z4939 u20 20),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2240,(R Z5982 u68 68),Z2240,Z2240⟩⟩,⟨⟨(R u14 Z262 14),(R u124 Z3086 124),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1042,Z4079,Z1042,Z1042⟩,⟨(R u16 Z1626 16),Z5228,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6378,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z402 u68 68),(R u124 Z3308 124),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1193,Z4495,Z1193,Z1193⟩,⟨(R u109 Z1905 109),(R Z5372 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2527 49),(R Z6726 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z561,Z3550,Z561,Z561⟩,⟨Z1323,Z4803,Z1323,Z1323⟩,⟨(R u103 Z2063 103),Z5577,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2756 u62 62),Z7241,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2921 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z3827,Z920,Z920⟩,⟨(R u93 Z1484 93),Z4975,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2268 u60 60),Z6054,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z300,(R u124 Z3102 124),Z300,Z300⟩,⟨Z1116,Z4209,Z1116,Z1116⟩,⟨(R u98 Z1751 98),Z5262,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6450,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u14 Z465 14),Z3355,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1216,Z4603,Z1216,Z1216⟩,⟨(R u98 Z1957 98),Z5426,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2578 49),(R Z6825 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z578 16),Z3593,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1357,Z4828,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z5654,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2796,Z7390,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 (R u124 Z2985 124) 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z957 u20 20),Z3882,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5014,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2290,Z6126,Z2290,Z2290⟩⟩,⟨⟨(R u103 Z341 103),Z3232,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1142,(R Z4265 u20 20),Z1142,Z1142⟩,⟨(R u103 Z1798 103),Z5298,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2482,Z6570,Z2482,Z2482⟩⟩,⟨⟨(R Z510 u78 78),Z3452,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1237,Z4740,Z1237,Z1237⟩,⟨(R u103 Z2016 103),Z5463,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2616 113),(R Z6874 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z3671,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1392,Z4855,Z1392,Z1392⟩,⟨Z2178,Z5721,Z2178,Z2178⟩,⟨(R u103 Z2830 103),Z7597,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u124 Z3031 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z988,Z4010,Z988,Z988⟩,⟨(R u29 Z1568 29),(R Z5196 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2322 109),Z6214,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u16 Z364 16),(R u126 (R u124 Z3291 124) 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1170,Z4351,Z1170,Z1170⟩,⟨(R Z1839 u34 34),(R Z5335 u20 20),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u49 Z2505 49),Z6658,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z539,Z3501,Z539,Z539⟩,⟨Z1253,Z4778,Z1253,Z1253⟩,⟨Z2044,Z5522,Z2044,Z2044⟩,⟨(R u124 Z2672 124),Z7001,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z776,Z3721,Z776,Z776⟩,⟨Z1413,Z4894,Z1413,Z1413⟩,⟨Z2218,Z5807,Z2218,Z2218⟩,⟨Z2856,Z7697,Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2879,Z7848,(R u65 Z20 65)⟩,⟨(R u16 Z797 16),Z3794,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1453,(R Z4946 u20 20),Z1453,Z1453⟩,⟨Z2244,(R Z6002 u68 68),Z2244,Z2244⟩⟩,⟨⟨Z276,(R u124 Z3090 124),Z276,Z276⟩,⟨(R u93 Z1077 93),Z4095,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1647,Z5237,Z1647,Z1647⟩,⟨(R u45 Z2386 45),Z6394,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z406,Z3319,Z406,Z406⟩,⟨Z1197,Z4519,Z1197,Z1197⟩,⟨Z1924,(R Z5385 u20 20),Z1924,Z1924⟩,⟨(R u113 Z2550 113),(R Z6753 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z565,Z3569,Z565,Z565⟩,⟨Z1332,Z4809,Z1332,Z1332⟩,⟨Z2069,Z5599,Z2069,Z2069⟩,⟨(R u126 Z2768 126),Z7265,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2939 113),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,Z3850,Z924,Z924⟩,⟨(R u93 Z1489 93),Z4985,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2275,Z6074,Z2275,Z2275⟩⟩,⟨⟨(R Z322 u39 39),(R u126 Z3195 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1120,Z4215,Z1120,Z1120⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5268,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u16 Z2444 16),Z6466,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u14 Z478 14),Z3372,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1224 u20 20),Z4675,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1966,Z5438,Z1966,Z1966⟩,⟨(R u49 Z2588 49),(R Z6832 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z583 16),Z3613,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1362,Z4834,Z1362,Z1362⟩,⟨(R Z2157 u34 34),Z5659,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z2811 u39 39),Z7531,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 Z2991 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,Z3886,Z967,Z967⟩,⟨(R u93 Z1531 93),Z5022,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2300 45),Z6146,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3237,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1146,(R Z4290 u20 20),Z1146,Z1146⟩,⟨(R Z1815 u97 97),Z5306,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2486 u80 80),Z6586,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z516,Z3458,Z516,Z516⟩,⟨Z1241,Z4745,Z1241,Z1241⟩,⟨(R u103 Z2022 103),Z5472,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2649 u60 60),Z6896,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z3689,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1400,Z4862,Z1400,Z1400⟩,⟨Z2185,Z5734,Z2185,Z2185⟩,⟨Z2840,Z7634,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u124 Z3035 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1020,Z4030,Z1020,Z1020⟩,⟨(R u93 Z1582 93),(R Z5203 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2329,Z6246,Z2329,Z2329⟩⟩,⟨⟨(R u16 Z368 16),(R u124 Z3295 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1174,Z4387,Z1174,Z1174⟩,⟨(R u98 Z1847 98),(R Z5347 u20 20),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2510 113),Z6674,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z544,Z3527,Z544,Z544⟩,⟨(R u93 Z1281 93),(R Z4784 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z5532,Z2048,Z2048⟩,⟨Z2681,Z7021,Z2681,Z2681⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z3729,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1425,Z4922,Z1425,Z1425⟩,⟨Z2223,Z5853,Z2223,Z2223⟩,⟨Z2860,Z7717,Z2860,Z2860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2887,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3800,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1457 124),Z4953,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2253,(R Z6018 u68 68),Z2253,Z2253⟩⟩,⟨⟨Z289,(R u124 Z3094 124),Z289,Z289⟩,⟨Z1095,Z4107,Z1095,Z1095⟩,⟨(R Z1655 u80 80),Z5247,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2409 109),Z6418,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3327,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1201,Z4534,Z1201,Z1201⟩,⟨(R Z1945 u34 34),(R Z5404 u20 20),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6758 u68 68),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z569,Z3577,Z569,Z569⟩,⟨Z1347,Z4815,Z1347,Z1347⟩,⟨Z2075,Z5604,Z2075,Z2075⟩,⟨(R u126 Z2774 126),Z7290,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z2968 u60 60) u62 62),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z928,Z3856,Z928,Z928⟩,⟨(R u93 Z1494 93),Z4997,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2279,Z6090,Z2279,Z2279⟩⟩,⟨⟨Z329,(R u126 Z3201 126),Z329,Z329⟩,⟨Z1127,Z4235,Z1127,Z1127⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5273,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u16 Z2453 16),Z6482,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z499,Z3385,Z499,Z499⟩,⟨Z1229,Z4706,Z1229,Z1229⟩,⟨Z1974,Z5449,Z1974,Z1974⟩,⟨(R u113 Z2602 113),(R Z6857 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z595,Z3620,Z595,Z595⟩,⟨Z1375,Z4844,Z1375,Z1375⟩,⟨(R Z2161 u34 34),Z5694,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2817,Z7541,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3021 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z971,(R Z3986 u20 20),Z971,Z971⟩,⟨(R u29 Z1554 29),Z5038,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6162,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u16 Z355 16),(R Z3260 u125 125),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1152,(R Z4311 u20 20),Z1152,Z1152⟩,⟨Z1825,(R Z5317 u20 20),Z1825,Z1825⟩,⟨(R u49 Z2492 49),Z6610,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z524,Z3471,Z524,Z524⟩,⟨Z1245,(R Z4768 u20 20),Z1245,Z1245⟩,⟨(R u103 Z2026 103),Z5498,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6959,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z729 16),Z3707,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1404,Z4871,Z1404,Z1404⟩,⟨Z2199,Z5742,Z2199,Z2199⟩,⟨Z2846,Z7654,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3051,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1028,Z4047,Z1028,Z1028⟩,⟨(R u93 Z1592 93),Z5212,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2334 45),Z6274,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z372,Z3300,Z372,Z372⟩,⟨Z1180,Z4426,Z1180,Z1180⟩,⟨(R u98 Z1855 98),(R Z5353 u20 20),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2515 113),Z6690,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z548,Z3536,Z548,Z548⟩,⟨(R u93 Z1293 93),(R Z4789 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2053 u39 39),Z5537,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2714 113),Z7116,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z785 16),Z3737,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1440,Z4926,Z1440,Z1440⟩,⟨Z2231,Z5935,Z2231,Z2231⟩,⟨Z2866,Z7771,Z2866,Z2866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2871,Z7802,(R u1 Z5 1)⟩,⟨(R u16 (R u14 Z790 14) 16),Z3758,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u124 Z1446 124),Z4932,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2237,(R Z5966 u68 68),Z2237,Z2237⟩⟩,⟨⟨(R u14 Z255 14),(R u124 Z3083 124),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1039 u68 68),Z4071,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u16 Z1623 16),Z5224,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6366,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z395,(R u126 Z3305 126),Z395,Z395⟩,⟨Z1190,Z4470,Z1190,Z1190⟩,⟨Z1871,(R Z5366 u20 20),Z1871,Z1871⟩,⟨(R u49 Z2523 49),(R Z6723 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z557,Z3545,Z557,Z557⟩,⟨Z1315,Z4800,Z1315,Z1315⟩,⟨(R u103 Z2060 103),Z5566,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2738,Z7213,Z2738,Z2738⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z2892,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z904 u20 20),Z3823,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1474 29),Z4962,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2265 u60 60),Z6038,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨(R Z297 u78 78),(R u124 Z3099 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1111,Z4202,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5258,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2420 109),Z6438,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z455,Z3351,Z455,Z455⟩,⟨Z1210,Z4551,Z1210,Z1210⟩,⟨(R Z1950 u34 34),Z5419,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2575,(R Z6821 u68 68),Z2575,Z2575⟩⟩,⟨⟨Z574,Z3586,Z574,Z574⟩,⟨Z1354,Z4822,Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z5638,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,Z7349,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z2979 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,Z3875,Z934,Z934⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5007,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2286,Z6114,Z2286,Z2286⟩⟩,⟨⟨Z334,(R u126 (R Z3209 u125 125) 126),Z334,Z334⟩,⟨Z1137,(R Z4254 u20 20),Z1137,Z1137⟩,⟨(R Z1791 u39 39),Z5284,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2467,Z6506,Z2467,Z2467⟩⟩,⟨⟨(R Z507 u78 78),Z3428,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1234,Z4736,Z1234,Z1234⟩,⟨(R u103 Z2010 103),Z5458,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2613 113),(R Z6868 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3649,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1388,Z4852,Z1388,Z1388⟩,⟨(R u98 Z2173 98),Z5712,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u103 Z2823 103),Z7551,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u124 Z3028 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z984,Z4003,Z984,Z984⟩,⟨(R u29 Z1565 29),(R Z5193 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),Z6202,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z360,Z3273,Z360,Z360⟩,⟨Z1160,Z4326,Z1160,Z1160⟩,⟨Z1836,(R Z5329 u20 20),Z1836,Z1836⟩,⟨(R u49 Z2497 49),Z6638,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z534,Z3495,Z534,Z534⟩,⟨Z1250,Z4774,Z1250,Z1250⟩,⟨Z2041,Z5512,Z2041,Z2041⟩,⟨(R u124 Z2665 124),Z6980,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z772 u80 80),Z3715,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1410,Z4888,Z1410,Z1410⟩,⟨Z2213,Z5774,Z2213,Z2213⟩,⟨Z2851,Z7680,Z2851,Z2851⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2876,Z7835,(R u1 Z12 1)⟩,⟨(R u16 Z794 16),Z3765,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1450,(R Z4940 u20 20),Z1450,Z1450⟩,⟨Z2241,(R Z5986 u68 68),Z2241,Z2241⟩⟩,⟨⟨Z263,(R u124 Z3087 124),Z263,Z263⟩,⟨(R u29 Z1044 29),Z4083,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1628,Z5230,Z1628,Z1628⟩,⟨Z2382,Z6382,Z2382,Z2382⟩⟩,⟨⟨(R Z403 u80 80),(R u124 Z3309 124),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1194,Z4511,Z1194,Z1194⟩,⟨(R u109 Z1906 109),(R Z5375 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2529 49),(R Z6743 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z562,Z3563,Z562,Z562⟩,⟨Z1327,Z4804,Z1327,Z1327⟩,⟨(R u103 Z2064 103),Z5580,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2757,Z7242,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 Z2927 113),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,Z3829,Z921,Z921⟩,⟨(R u93 Z1485 93),Z4979,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2271 124),Z6058,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z308,(R u124 Z3103 124),Z308,Z308⟩,⟨Z1117,Z4210,Z1117,Z1117⟩,⟨(R u98 Z1753 98),Z5263,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u109 Z2424 109),Z6451,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u14 Z466 14),Z3357,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1217,Z4619,Z1217,Z1217⟩,⟨(R u98 Z1961 98),Z5427,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u49 Z2579 49),(R Z6827 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z579,Z3594,Z579,Z579⟩,⟨Z1358,Z4829,Z1358,Z1358⟩,⟨(R Z2133 u97 97),Z5656,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2805,Z7493,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z2987 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z959 u20 20),Z3883,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1527 93),Z5015,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),Z6134,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3233,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1143,(R Z4266 u20 20),Z1143,Z1143⟩,⟨Z1800,Z5299,Z1800,Z1800⟩,⟨(R Z2483 u80 80),Z6574,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z511 u78 78),Z3454,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1238,Z4741,Z1238,Z1238⟩,⟨(R u103 Z2019 103),Z5464,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2617 113),(R Z6876 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3672,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1394,Z4858,Z1394,Z1394⟩,⟨(R u98 Z2179 98),Z5724,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u103 Z2832 103),Z7605,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R u124 Z3032 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1016,Z4011,Z1016,Z1016⟩,⟨(R u29 Z1569 29),(R Z5197 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2324 109),Z6218,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z365,(R u126 Z3292 126),Z365,Z365⟩,⟨Z1171,Z4354,Z1171,Z1171⟩,⟨(R Z1840 u34 34),(R Z5340 u20 20),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2506 113),Z6662,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z541,Z3503,Z541,Z541⟩,⟨Z1254,Z4779,Z1254,Z1254⟩,⟨Z2045,Z5526,Z2045,Z2045⟩,⟨Z2673,Z7012,Z2673,Z2673⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z3722,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1414,Z4897,Z1414,Z1414⟩,⟨Z2219,Z5810,Z2219,Z2219⟩,⟨Z2857,Z7699,Z2857,Z2857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2880,Z7850,(R u65 Z21 65)⟩,⟨(R u16 Z802 16),Z3795,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u124 Z1454 124),(R Z4947 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2246,(R Z6006 u68 68),Z2246,Z2246⟩⟩,⟨⟨Z277,(R u124 Z3091 124),Z277,Z277⟩,⟨(R u93 Z1082 93),Z4099,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1650,Z5242,Z1650,Z1650⟩,⟨(R u45 Z2394 45),Z6398,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3320,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1198,Z4527,Z1198,Z1198⟩,⟨Z1928,(R Z5397 u20 20),Z1928,Z1928⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6755 u68 68),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3572,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1335,Z4812,Z1335,Z1335⟩,⟨Z2070,Z5601,Z2070,Z2070⟩,⟨(R u126 Z2769 126),Z7266,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2942 u125 125),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z925,Z3852,Z925,Z925⟩,⟨(R u93 Z1490 93),Z4986,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2276 124),Z6078,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R Z323 u39 39),(R u126 Z3196 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1121,Z4219,Z1121,Z1121⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5270,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u16 Z2445 16),Z6470,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨Z483,Z3373,Z483,Z483⟩,⟨(R Z1226 u20 20),Z4691,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u98 Z1967 98),Z5439,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2589 49),(R Z6833 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z584 16),Z3614,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1368,Z4838,Z1368,Z1368⟩,⟨(R Z2158 u34 34),Z5662,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z2812 u39 39),Z7534,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2999,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z968,Z3975,Z968,Z968⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5024,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2303 45),Z6150,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z347,Z3242,Z347,Z347⟩,⟨Z1147,(R Z4294 u20 20),Z1147,Z1147⟩,⟨Z1818,Z5309,Z1818,Z1818⟩,⟨(R Z2487 u80 80),Z6594,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z518,Z3462,Z518,Z518⟩,⟨Z1242,Z4746,Z1242,Z1242⟩,⟨(R u103 Z2023 103),Z5474,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6906,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u14 Z688 14),Z3691,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1401,Z4863,Z1401,Z1401⟩,⟨Z2189,Z5737,Z2189,Z2189⟩,⟨Z2841,Z7637,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R Z218 u13 13),Z3037,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1022,Z4031,Z1022,Z1022⟩,⟨(R u93 Z1583 93),(R Z5204 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2330 45),Z6258,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z369,(R u124 Z3297 124),Z369,Z369⟩,⟨Z1175,Z4402,Z1175,Z1175⟩,⟨Z1849,(R Z5348 u20 20),Z1849,Z1849⟩,⟨(R u113 Z2511 113),Z6678,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z545,Z3528,Z545,Z545⟩,⟨(R u93 Z1286 93),(R Z4785 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,Z5533,Z2049,Z2049⟩,⟨(R u49 Z2682 49),Z7029,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z782 16),Z3732,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4923,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2224,Z5859,Z2224,Z2224⟩,⟨Z2861,Z7725,Z2861,Z2861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2888,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3811,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1458 124),Z4955,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2255,(R Z6022 u68 68),Z2255,Z2255⟩⟩,⟨⟨Z292,(R u124 Z3095 124),Z292,Z292⟩,⟨Z1101,Z4119,Z1101,Z1101⟩,⟨(R Z1656 u80 80),Z5248,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6422,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3333,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1203,Z4535,Z1203,Z1203⟩,⟨(R Z1946 u34 34),(R Z5407 u20 20),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2555 113),(R Z6768 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3578,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1348,Z4816,Z1348,Z1348⟩,⟨Z2076,Z5607,Z2076,Z2076⟩,⟨(R u126 Z2775 126),Z7292,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u126 (R u124 Z2973 124) 126),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z930,Z3857,Z930,Z930⟩,⟨(R u93 Z1496 93),Z5002,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2280 124),Z6094,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u103 Z330 103),(R u126 (R Z3205 u125 125) 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1132,Z4238,Z1132,Z1132⟩,⟨Z1765,Z5276,Z1765,Z1765⟩,⟨(R u16 Z2454 16),Z6486,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z500,Z3413,Z500,Z500⟩,⟨Z1230,Z4707,Z1230,Z1230⟩,⟨(R u103 Z2004 103),Z5450,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2603 113),(R Z6858 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z601,Z3642,Z601,Z601⟩,⟨Z1380,Z4845,Z1380,Z1380⟩,⟨(R Z2162 u34 34),Z5698,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2818,Z7542,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3022 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z972,Z3990,Z972,Z972⟩,⟨(R u29 Z1555 29),Z5042,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2313 109),Z6178,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z356,(R Z3261 u125 125),Z356,Z356⟩,⟨Z1154,Z4313,Z1154,Z1154⟩,⟨Z1826,(R Z5318 u20 20),Z1826,Z1826⟩,⟨(R u49 Z2493 49),Z6614,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z525,Z3488,Z525,Z525⟩,⟨Z1246,Z4769,Z1246,Z1246⟩,⟨(R u103 Z2027 103),Z5499,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6971,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z750 u13 13),Z3708,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1406,Z4872,Z1406,Z1406⟩,⟨Z2209,Z5743,Z2209,Z2209⟩,⟨Z2847,Z7656,Z2847,Z2847⟩⟩⟩,⟨⟨⟨Z244,(R u124 Z3079 124),Z244,Z244⟩,⟨Z1030,Z4054,Z1030,Z1030⟩,⟨(R u93 Z1593 93),Z5216,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6278,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u16 Z373 16),(R u126 (R u124 Z3301 124) 126),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1181,Z4447,Z1181,Z1181⟩,⟨(R u98 Z1856 98),(R Z5358 u20 20),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2517 113),Z6694,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z550,Z3538,Z550,Z550⟩,⟨Z1304,(R Z4794 u20 20),Z1304,Z1304⟩,⟨(R Z2055 u39 39),Z5538,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2719 113),Z7151,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z786 16),Z3738,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1442,Z4927,Z1442,Z1442⟩,⟨Z2232,Z5939,Z2232,Z2232⟩,⟨Z2867,Z7775,Z2867,Z2867⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2872,Z7810,(R u1 Z7 1)⟩,⟨(R u16 (R u14 Z791 14) 16),Z3759,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1447,Z4933,Z1447,Z1447⟩,⟨Z2238,(R Z5974 u68 68),Z2238,Z2238⟩⟩,⟨⟨(R u14 Z256 14),(R u124 Z3084 124),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1040 u68 68),Z4075,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1624,Z5225,Z1624,Z1624⟩,⟨(R u109 Z2360 109),Z6370,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R u126 Z3306 126),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1191,Z4471,Z1191,Z1191⟩,⟨(R u45 Z1880 45),(R Z5368 u20 20),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2524 49),(R Z6724 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z559,Z3546,Z559,Z559⟩,⟨Z1321,Z4801,Z1321,Z1321⟩,⟨(R u103 Z2061 103),Z5567,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2747,Z7236,Z2747,Z2747⟩⟩⟩,⟨⟨⟨Z35,Z2893,Z35,Z35⟩,⟨(R Z906 u20 20),Z3825,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1477 29),Z4968,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2266 u60 60),Z6046,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R Z298 u78 78),(R u124 Z3100 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1112,Z4203,Z1112,Z1112⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5259,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z6442,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z459,Z3352,Z459,Z459⟩,⟨Z1211,Z4587,Z1211,Z1211⟩,⟨(R u98 Z1951 98),Z5420,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u49 Z2576 49),(R Z6822 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z576 16),Z3589,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1355,Z4825,Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z5643,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z7372,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 (R u124 Z2983 124) 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,Z3880,Z936,Z936⟩,⟨(R u29 Z1505 29),Z5008,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2287 124),Z6118,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u103 Z335 103),Z3211,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1138,(R Z4258 u20 20),Z1138,Z1138⟩,⟨(R u103 Z1796 103),Z5293,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2472,Z6514,Z2472,Z2472⟩⟩,⟨⟨(R Z508 u78 78),Z3430,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1235,Z4737,Z1235,Z1235⟩,⟨(R u103 Z2013 103),Z5459,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2614 113),(R Z6869 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z615 u68 68),Z3651,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1389,Z4853,Z1389,Z1389⟩,⟨(R u98 Z2176 98),Z5719,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u103 Z2827 103),Z7559,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨Z163,(R u124 Z3029 124),Z163,Z163⟩,⟨Z985,Z4006,Z985,Z985⟩,⟨(R u29 Z1566 29),(R Z5194 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),Z6206,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3274,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1165,Z4334,Z1165,Z1165⟩,⟨Z1837,(R Z5330 u20 20),Z1837,Z1837⟩,⟨(R u49 Z2498 49),Z6650,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z536,Z3498,Z536,Z536⟩,⟨Z1251,Z4775,Z1251,Z1251⟩,⟨Z2042,Z5516,Z2042,Z2042⟩,⟨(R u124 Z2669 124),Z6981,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z773 u80 80),Z3718,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1411,Z4889,Z1411,Z1411⟩,⟨Z2215,Z5797,Z2215,Z2215⟩,⟨Z2853,Z7681,Z2853,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2877,Z7844,(R u1 Z18 1)⟩,⟨(R u16 Z795 16),Z3767,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1451,(R Z4941 u20 20),Z1451,Z1451⟩,⟨Z2242,(R Z5994 u68 68),Z2242,Z2242⟩⟩,⟨⟨(R u14 Z267 14),(R u124 Z3088 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1070 93),Z4087,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1637,Z5231,Z1637,Z1637⟩,⟨(R u45 Z2383 45),Z6386,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z3317,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1195,Z4514,Z1195,Z1195⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5376 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2531 49),(R Z6746 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z563,Z3564,Z563,Z563⟩,⟨Z1328,Z4806,Z1328,Z1328⟩,⟨(R u103 Z2065 103),Z5593,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u126 Z2762 126),Z7246,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2933 113),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,Z3830,Z922,Z922⟩,⟨(R u93 Z1486 93),Z4980,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2272,Z6066,Z2272,Z2272⟩⟩,⟨⟨Z314,(R u124 Z3104 124),Z314,Z314⟩,⟨Z1118,Z4211,Z1118,Z1118⟩,⟨(R u98 Z1755 98),Z5264,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2435,Z6458,Z2435,Z2435⟩⟩,⟨⟨(R u14 Z471 14),Z3359,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1221,Z4655,Z1221,Z1221⟩,⟨(R u98 Z1962 98),Z5432,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u49 Z2586 49),(R Z6830 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z580,Z3595,Z580,Z580⟩,⟨Z1359,Z4831,Z1359,Z1359⟩,⟨Z2136,Z5657,Z2136,Z2136⟩,⟨(R Z2808 u39 39),Z7504,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 Z2989 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z960 u20 20),Z3884,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1528 93),Z5016,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),Z6138,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3234,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1144,(R Z4270 u20 20),Z1144,Z1144⟩,⟨(R u103 Z1808 103),Z5302,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2484 u80 80),Z6578,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z512,Z3455,Z512,Z512⟩,⟨Z1239,Z4742,Z1239,Z1239⟩,⟨(R u103 Z2020 103),Z5466,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2626,(R Z6877 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3675,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1395,Z4859,Z1395,Z1395⟩,⟨(R u98 Z2180 98),Z5732,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u103 Z2833 103),Z7611,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R u124 Z3033 124),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1017,Z4015,Z1017,Z1017⟩,⟨(R u93 Z1580 93),(R Z5198 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),Z6238,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z366,(R u126 Z3293 126),Z366,Z366⟩,⟨Z1172,Z4378,Z1172,Z1172⟩,⟨(R u98 Z1845 98),(R Z5341 u20 20),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2507 113),Z6666,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z542,Z3505,Z542,Z542⟩,⟨(R u29 Z1255 29),Z4780,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2046,Z5527,Z2046,Z2046⟩,⟨(R u124 Z2674 124),Z7015,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z3724,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1416,Z4900,Z1416,Z1416⟩,⟨Z2220,Z5843,Z2220,Z2220⟩,⟨Z2858,Z7706,Z2858,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3797,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1455 124),(R Z4948 u20 20),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2247,(R Z6010 u68 68),Z2247,Z2247⟩⟩,⟨⟨Z285,(R u124 Z3092 124),Z285,Z285⟩,⟨(R u93 Z1083 93),Z4102,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1653 u80 80),Z5243,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2395 45),Z6402,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z415 1),Z3324,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1199,Z4530,Z1199,Z1199⟩,⟨Z1939,(R Z5398 u20 20),Z1939,Z1939⟩,⟨(R u113 Z2552 113),(R Z6756 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z567,Z3574,Z567,Z567⟩,⟨Z1336,Z4813,Z1336,Z1336⟩,⟨Z2071,Z5602,Z2071,Z2071⟩,⟨(R u126 Z2771 126),Z7277,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z2946,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z926,Z3854,Z926,Z926⟩,⟨(R u93 Z1491 93),Z4987,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2277,Z6082,Z2277,Z2277⟩⟩,⟨⟨(R Z325 u39 39),(R u126 Z3197 126),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1124,Z4227,Z1124,Z1124⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5271,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u16 Z2451 16),Z6474,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z488,Z3375,Z488,Z488⟩,⟨(R Z1227 u20 20),Z4694,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u98 Z1968 98),Z5442,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u49 Z2590 49),(R Z6855 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z585,Z3615,Z585,Z585⟩,⟨Z1369,Z4840,Z1369,Z1369⟩,⟨Z2159,Z5675,Z2159,Z2159⟩,⟨Z2815,Z7539,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3018,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,Z3982,Z969,Z969⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5025,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2306 45),Z6154,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z353,(R Z3258 u125 125),Z353,Z353⟩,⟨Z1148,(R Z4298 u20 20),Z1148,Z1148⟩,⟨Z1823,(R Z5313 u20 20),Z1823,Z1823⟩,⟨(R u49 Z2490 49),Z6602,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z519,Z3465,Z519,Z519⟩,⟨Z1243,Z4747,Z1243,Z1243⟩,⟨(R u103 Z2024 103),Z5476,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2651 u20 20),Z6909,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3694,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1402,Z4864,Z1402,Z1402⟩,⟨Z2197,Z5738,Z2197,Z2197⟩,⟨Z2844,Z7641,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3038,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1024,Z4033,Z1024,Z1024⟩,⟨(R u93 Z1590 93),(R Z5207 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z6262,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u16 Z370 16),Z3298,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1177,Z4403,Z1177,Z1177⟩,⟨Z1850,(R Z5351 u20 20),Z1850,Z1850⟩,⟨(R u113 Z2512 113),Z6682,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z546,Z3531,Z546,Z546⟩,⟨(R u93 Z1287 93),(R Z4786 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,Z5535,Z2050,Z2050⟩,⟨(R u113 Z2708 113),Z7030,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z783 16),Z3733,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z4924,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2229,Z5865,Z2229,Z2229⟩,⟨Z2864,Z7729,Z2864,Z2864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2889,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3813,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1459 124),Z4957,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2257,(R Z6026 u68 68),Z2257,Z2257⟩⟩,⟨⟨(R Z294 u78 78),(R u124 Z3096 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,(R Z4190 u20 20),Z1105,Z1105⟩,⟨(R Z1657 u80 80),Z5249,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2411 109),Z6426,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3335,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1204,Z4538,Z1204,Z1204⟩,⟨(R Z1947 u34 34),(R Z5408 u20 20),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6798 u68 68),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3581,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1349,Z4817,Z1349,Z1349⟩,⟨Z2082,Z5618,Z2082,Z2082⟩,⟨(R u126 Z2777 126),Z7312,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z2975 124),Z88,Z88⟩,⟨Z931,Z3861,Z931,Z931⟩,⟨(R (R u93 Z1499 93) u125 125),Z5003,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u124 Z2282 124),Z6098,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z331,(R u126 (R Z3206 u125 125) 126),Z331,Z331⟩,⟨Z1133,Z4239,Z1133,Z1133⟩,⟨(R Z1787 u39 39),Z5279,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u16 Z2455 16),Z6490,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z501,Z3417,Z501,Z501⟩,⟨Z1231,Z4718,Z1231,Z1231⟩,⟨(R u103 Z2007 103),Z5454,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2604 113),(R Z6862 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z607,Z3644,Z607,Z607⟩,⟨Z1382,Z4848,Z1382,Z1382⟩,⟨(R u98 Z2164 98),Z5701,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u103 Z2819 103),Z7543,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3023 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,Z3991,Z979,Z979⟩,⟨(R u29 Z1556 29),Z5047,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2314 109),Z6182,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z357,(R Z3263 u125 125),Z357,Z357⟩,⟨Z1155,Z4314,Z1155,Z1155⟩,⟨Z1827,(R Z5322 u20 20),Z1827,Z1827⟩,⟨(R u49 Z2494 49),Z6618,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z528,Z3489,Z528,Z528⟩,⟨Z1247,Z4770,Z1247,Z1247⟩,⟨(R u103 Z2028 103),Z5502,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z2659 124),Z6973,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z767,Z3710,Z767,Z767⟩,⟨Z1407,Z4875,Z1407,Z1407⟩,⟨Z2210,Z5746,Z2210,Z2210⟩,⟨Z2848,Z7666,Z2848,Z2848⟩⟩⟩,⟨⟨⟨Z247,(R u124 Z3080 124),Z247,Z247⟩,⟨Z1033,Z4055,Z1033,Z1033⟩,⟨(R u93 Z1594 93),Z5217,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6350,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z382,(R u126 (R u124 Z3302 124) 126),Z382,Z382⟩,⟨Z1182,Z4450,Z1182,Z1182⟩,⟨(R u98 Z1858 98),(R Z5359 u20 20),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2519 113),Z6698,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z551,Z3539,Z551,Z551⟩,⟨Z1307,(R Z4795 u20 20),Z1307,Z1307⟩,⟨(R u103 Z2057 103),Z5541,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2720 113),Z7165,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z787 16),Z3739,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u124 Z1443 124),Z4928,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2233,(R Z5954 u68 68),Z2233,Z2233⟩,⟨Z2868,Z7789,Z2868,Z2868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38604 ok38604)
