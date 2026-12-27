import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s24969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 117659421818926) (lf 15772000427) (lf 15772000427)) (node (lf 15638012101) (lf 747682759690207244) (lf 15638012101) (lf 15638012101)) (node (lf 132507057856689) (lf 6124994653782087483412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1006739467) (lf 1134992876326379548) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 136355548954736) (lf 11879702673) (lf 11879702673)) (node (lf 8117540287063797563540) (lf 792718756635082774) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8121131065)) (node (node (lf 117108525670547) (lf 105564056043584) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 9150593961442522431532) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804045) (lf 1130511270958104632) (lf 14832804045) (lf 14832804045)) (lf 3326211)) (node (node (lf 123158188490896) (lf 7822203192758487072784) (lf 123158188490896) (lf 123158188490896)) (node (lf 1564735) (lf 1080969472141819968) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 6789194529629104635916) (lf 16577781927) (lf 16577781927)) (lf 3211577))) (node (node (node (lf 1335443) (lf 1116982327450206224) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 12080627764) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758931085) (lf 1098963530625744908) (lf 13758931085) (lf 13758931085)) (node (lf 112434528969722038816768052) (lf 9076536757075279380502) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7527046280383705464964) (lf 783720896249823267) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 864776898818342940) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 1130494776941264932) (lf 1777753) (lf 1777753)) (lf 1121531563521933528)) (node (node (lf 118209782210711) (lf 1135030262339436640) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 8855301942174068244526) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 1062957274601717828) (lf 843877) (lf 843877)) (lf 3375377)) (node (node (lf 12148056197) (lf 9298275985030361579536) (lf 12148056197) (lf 12148056197)) (node (lf 12819226783) (lf 9150666042126304673878) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 747680004065902606) (lf 1925227) (lf 1925227)) (lf 3260741))) (node (node (node (lf 10000375941) (lf 13422362691) (lf 10000375941) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 136352327729216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1974417) (lf 127553751547918) (lf 1974417) (lf 1974417)) (node (lf 9298276040563618513076) (lf 8707691961886615994416) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9346855575561) (lf 900815593925050414) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 8265096195010743402526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762026697) (lf 828753601303609382) (lf 136903762026697) (lf 136903762026697)) (lf 1139548161054703804)) (node (node (lf 10478164980977407000588) (lf 98965710602256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548459) (lf 8264961099116549947444) (lf 1548459) (lf 1548459)) (node (lf 1089999768121016482) (lf 127553751597160) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3473695)) (node (node (lf 8486322024707295297670) (lf 138548935098396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042086981) (lf 698140414741495816) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507057873069) (lf 1107975676205760526) (lf 132507057873069) (lf 132507057873069)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 1335422) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 13691240524) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610181) (lf 1130500273425743892) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775308983) (lf 1108015258624966764) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1204243) (lf 1080962877555081268) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 9150368781461153497132) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 1130504673351368752) (lf 1810587) (lf 1810587)) (lf 8389599345)) (node (node (lf 104464276209814) (lf 7526974222785304559632) (lf 104464276209814) (lf 104464276209814)) (node (lf 4094074925) (lf 9298167919530025418806) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 8707493781512778776584) (lf 15906676933) (lf 15906676933)) (lf 3457325)) (node (node (lf 15637717129) (lf 105564659515436) (lf 15637717129) (lf 15637717129)) (node (lf 15503908999) (lf 1130533257969762312) (lf 15503908999) (lf 15503908999)) (node (lf 9298240007367613317292) (lf 1107982273275625486) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342697)))) (node (node (node (node (lf 286727) (lf 3359103) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 792710508485935116) (lf 15638143177) (lf 15638143177)) (node (lf 7986913395) (lf 6789149498030877360148) (lf 7986913395) (lf 7986913395))) (node (node (lf 24740957921293) (lf 810737553727979550) (lf 24740957921293) (lf 24740957921293)) (node (lf 132503030849681) (lf 16644030584) (lf 132503030849681) (lf 132503030849681)) (node (lf 9003002018649834291348) (lf 882790749182656534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8121032761)) (node (node (lf 810733704834072708) (lf 1117004868713644108) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 9298276000423524368428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 1130531062167699512) (lf 14832738461) (lf 14832738461)) (lf 3514795)) (node (node (lf 1368227) (lf 7822230214356251344912) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 7822338331533634011208) (lf 8523358271) (lf 8523358271)) (node (lf 13282160193960349040712) (lf 9076590794773249785868) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 10469531676) (lf 1409359877) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 117659958689846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 137998775795726) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664576213) (lf 9076770944255903072278) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 17043571204107) (lf 819749701120606252) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308920467) (lf 7822338307344378200092) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348809) (lf 1130504672546062372) (lf 53332287348809) (lf 53332287348809)) (lf 1121531562716496056)) (node (node (lf 963870385950048390) (lf 1135039058432458864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184565) (lf 8265042160611307880494) (lf 136902151184565) (lf 136902151184565)) (node (lf 843843) (lf 1130537660042870852) (lf 843843) (lf 843843)) (lf 3358995)) (node (node (lf 8412526040113556504708) (lf 94568469331996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 1080987064327864416) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1941613) (lf 972859988789870606) (lf 1941613) (lf 1941613)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 14227767363) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510375) (lf 116561655005256) (lf 97318524510375) (lf 97318524510375)) (node (lf 16175079625) (lf 10402775054) (lf 16175079625) (lf 16175079625)) (node (lf 69827109511255) (lf 8560262124484747264048) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10035244958226898321416) (lf 918829986596020270) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702591025317) (lf 9150593953745941037086) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867454554312) (lf 972868789379727398) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 8523800687)) (node (node (lf 10537312397) (lf 112159850332176) (lf 10537312397) (lf 10537312397)) (node (lf 1564843) (lf 8855446060660679245876) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 1130538761970434152) (lf 7047258181) (lf 7047258181)) (lf 3227941)) (node (node (lf 15637733541) (lf 109961766567966) (lf 15637733541) (lf 15637733541)) (node (lf 97926681115943859833552900) (lf 1130494775062216712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507057823917) (lf 972868784883023886) (lf 132507057823917) (lf 132507057823917)) (lf 3375457))) (node (node (node (lf 40133315338247) (lf 783715955829489692) (lf 40133315338247) (lf 40133315338247)) (node (lf 62126769446957) (lf 136353669906516) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 972862741596012564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9150697582724241866934)) (node (node (lf 12013707411) (lf 918834390481076278) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 8264952087519248678956) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1130522265537675312) (lf 1810525) (lf 1810525)) (lf 8389533761)) (node (node (lf 12953313425) (lf 9297861653864642740240) (lf 12953313425) (lf 12953313425)) (node (lf 8389107757) (lf 1116992771602710582) (lf 8389107757) (lf 8389107757)) (node (lf 15369543845) (lf 747674506507698188) (lf 15369543845) (lf 15369543845)) (lf 3408175)) (node (node (lf 828759099600830600) (lf 117659287601196) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 1130537656016338952) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 1107986671322202126) (lf 69826438291503) (lf 69826438291503)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 10939924496) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 109963242962996) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 882790748511567884) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 6789194534027151147028) (lf 16443662515) (lf 16443662515))) (node (node (lf 80999653353768227677749252) (lf 954852741804097566) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 8264916049926136627228) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 1044920335768289302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775554745)) (node (node (lf 7822230220957683957892) (lf 1008922875703066708) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 7084369475098456277038) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 1098979474550980664) (lf 6510338079) (lf 6510338079)) (lf 3227913)) (node (node (lf 29140078338053) (lf 8855301925681393827856) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228243487) (lf 9298113888429124780108) (lf 4228243487) (lf 4228243487)) (node (lf 136905372803303) (lf 675621309442588686) (lf 136905372803303) (lf 136905372803303)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 11678277678) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 138550679928886) (lf 1433647) (lf 1433647)) (node (lf 1843405) (lf 96767425511438) (lf 1843405) (lf 1843405)) (node (lf 139104933028021) (lf 6789194542823244169252) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 25840603750411) (lf 1080958479508570156) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579221) (lf 8855446047466539712540) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769417) (lf 1062939682415673380) (lf 66526963769417) (lf 66526963769417)) (lf 1007731)) (node (node (lf 253979) (lf 1135043453861691459) (lf 253979) (lf 253979)) (node (lf 499763) (lf 8265096203806836424750) (lf 499763) (lf 499763)) (node (lf 1990885) (lf 1062968269717995608) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 10847144912192639614982) (lf 105563585773596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559217) (lf 1117024657439916144) (lf 12953559217) (lf 12953559217)) (node (lf 68727060930605) (lf 1098960780235292686) (lf 68727060930605) (lf 68727060930605)) (lf 3539277))) (node (node (node (lf 1006706695) (lf 15033172035) (lf 1006706695) (lf 1006706695)) (node (lf 96768768688294) (lf 136352864600136) (lf 96768768688294) (lf 96768768688294)) (node (lf 1728595) (lf 138005219033102) (lf 1728595) (lf 1728595)) (node (lf 69826975162423) (lf 9076861030542101807152) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1225005488064790536) (lf 1008901980485607470) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 9002857885867424759972) (lf 1134993975972691998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761883) (lf 1062940781927301158) (lf 761883) (lf 761883)) (lf 8523849825)) (node (node (lf 14832345229) (lf 131951059927056) (lf 14832345229) (lf 14832345229)) (node (lf 1466523) (lf 1135006070600597556) (lf 1466523) (lf 1466523)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 12416508041) (lf 123155906297886) (lf 12416508041) (lf 12416508041)) (node (lf 1026932878649892996) (lf 1130504670667014152) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 139104127590605) (lf 1098969576328445966) (lf 139104127590605) (lf 139104127590605)) (lf 3162467))) (node (node (node (lf 1188989885118226438) (lf 918823944650850332) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11216124826914795126800) (lf 131955757547606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 1130533258775068692) (lf 117112149942421) (lf 117112149942421)) (lf 66528440393833)) (node (node (lf 29139004465171) (lf 1135007172595253302) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 9150449846254446313516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321693) (lf 1130533260654116912) (lf 6510321693) (lf 6510321693)) (lf 8120967233)) (node (node (lf 15100780689) (lf 7084324422609508073488) (lf 15100780689) (lf 15100780689)) (node (lf 12953559197) (lf 8855401031261475225664) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 6493920523659648335884) (lf 7047274535) (lf 7047274535)) (lf 3211569)) (node (node (lf 1044936280432230536) (lf 138550008840236) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14564270277) (lf 85221546508300) (lf 14564270277) (lf 14564270277)) (node (lf 62129856946225) (lf 1107993268392067086) (lf 62129856946225) (lf 62129856946225)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 900799095143424016) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 123157382692916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153036) (lf 1062934733606715404) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727597867093) (lf 9076770943156391444500) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112710479093893) (lf 1116979577060089886) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607889) (lf 7822230220953321111580) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384919) (lf 137998776516630) (lf 14564384919) (lf 14564384919)) (lf 136905641238745)) (node (node (lf 47832447049751) (lf 1117010366271782998) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405189058262908980) (lf 819750798149206062) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1843297) (lf 972885282054144068) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 10773348927598900822020) (lf 954842294296150032) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 1008918475173527628) (lf 12953575599) (lf 12953575599)) (node (lf 16712081641) (lf 882786895388639246) (lf 16712081641) (lf 16712081641)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 12885426211) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 116561118134336) (lf 61026184060967) (lf 61026184060967)) (node (lf 1974473) (lf 107762541953038) (lf 1974473) (lf 1974473)) (node (lf 139104664461525) (lf 9076861025044543668262) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961448981879765196810) (lf 94566456254508) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 64325255864357) (lf 8264925058224903012382) (lf 64325255864357) (lf 64325255864357)) (node (lf 136903762043093) (lf 1130537657895387172) (lf 136903762043093) (lf 136903762043093)) (lf 2072701)) (node (node (lf 1269907) (lf 85771570872336) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 9298167915131978907694) (lf 417835) (lf 417835)) (node (lf 1892515) (lf 1130537661385048152) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 15503646887) (lf 117658213859356) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 698134917183275016) (lf 614467) (lf 614467)) (node (lf 68726792233005) (lf 882795691481792526) (lf 68726792233005) (lf 68726792233005)) (lf 3359063))) (node (node (node (lf 2617434119) (lf 16644333688) (lf 2617434119) (lf 2617434119)) (node (lf 1450033) (lf 123158993305676) (lf 1450033) (lf 1450033)) (node (lf 16309215443) (lf 1130493676355878932) (lf 16309215443) (lf 16309215443)) (node (lf 136905775538391) (lf 972885279034245188) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11879456909) (lf 95668451393582) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 7527055302971760164908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 614427) (lf 1130537658029604902) (lf 614427) (lf 614427)) (lf 8523817025)) (node (node (lf 10551816850382935736334) (lf 6420169578360718196752) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056347) (lf 918834387998048310) (lf 2056347) (lf 2056347)) (node (lf 16443580645) (lf 135250333057134) (lf 16443580645) (lf 16443580645)) (lf 3309863)) (node (node (lf 11879620745) (lf 10604232734) (lf 11879620745) (lf 11879620745)) (node (lf 1892553) (lf 1130522262853320712) (lf 1892553) (lf 1892553)) (node (lf 9298240007368016167084) (lf 972874282441244686) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178857))) (node (node (node (lf 9731907717) (lf 1080953531236483100) (lf 9731907717) (lf 9731907717)) (node (lf 106114751783085) (lf 131956428636256) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704738771093) (lf 1130538756333289492) (lf 134704738771093) (lf 134704738771093)) (lf 66528440295513)) (node (node (lf 46732801122309) (lf 1080969474624847936) (lf 46732801122309) (lf 46732801122309)) (node (lf 93696104730988573316399126) (lf 8265060173910305767468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241755165) (lf 1130537658700693552) (lf 6241755165) (lf 6241755165)) (lf 3219847)) (node (node (lf 123155906789520) (lf 774698309201002512) (lf 123155906789520) (lf 123155906789520)) (node (lf 16980091061) (lf 9298167925027583557696) (lf 16980091061) (lf 16980091061)) (node (lf 16577798375) (lf 6493929530858903093260) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 3154468875) (lf 105564793733166) (lf 3154468875) (lf 3154468875)) (node (lf 1646729) (lf 698140415009931276) (lf 1646729) (lf 1646729)) (node (lf 62129722695729) (lf 1108013059601661966) (lf 62129722695729) (lf 62129722695729)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 1130494775330652172) (lf 13490495625) (lf 13490495625)) (node (lf 16175177905) (lf 9002686729286012026900) (lf 16175177905) (lf 16175177905))) (node (node (lf 5033287691) (lf 89620667678748) (lf 5033287691) (lf 5033287691)) (node (lf 16174686383) (lf 138554572243056) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406036) (lf 1130500273559961622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528306077785)) (node (node (lf 99516339626117) (lf 954875282128011340) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 1008900882987483180) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353237) (lf 972878684984377400) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 303139) (lf 8855220860888101011472) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 9298276011418640646208) (lf 4362592311) (lf 4362592311)) (node (lf 1892519) (lf 7969786150348663422988) (lf 1892519) (lf 1892519)) (lf 3277113))) (node (node (node (lf 729663413244969092) (lf 1134996725959720976) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 130303739076749) (lf 105565330604086) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611405) (lf 1130538755796418572) (lf 15906611405) (lf 15906611405)) (node (lf 139104933028083) (lf 9076545764274534137878) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7527046286980976582794) (lf 783720904101576748) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7717953587) (lf 7822320292945868685340) (lf 7717953587) (lf 7717953587)) (node (lf 53332287348821) (lf 792723704772952100) (lf 53332287348821) (lf 53332287348821)) (lf 1121531563521933496)) (node (node (lf 819742003734659206) (lf 123156242088032) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 9298023799943902789678) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 1130533261996294212) (lf 876645) (lf 876645)) (lf 3408145)) (node (node (lf 15369412773) (lf 1116971880881782800) (lf 15369412773) (lf 15369412773)) (node (lf 864796144030826654) (lf 1080981566769725526) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449976939) (lf 792716001010696206) (lf 7449976939) (lf 7449976939)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 13691543628) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169894) (lf 138551351017536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101173961) (lf 138004279394318) (lf 15101173961) (lf 15101173961)) (node (lf 9150688575524852891828) (lf 828759095841849392) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 26939175854093) (lf 900815587818102830) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025196665124454420) (lf 9150548917749667250206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008925627905638600) (lf 1130504672680280102) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 1139548161054572732)) (node (node (lf 10478164998020038606868) (lf 100065222246416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548443) (lf 8265060178308352278580) (lf 1548443) (lf 1548443)) (node (lf 1876069) (lf 138004279443560) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 11879637157) (lf 10470015004) (lf 11879637157) (lf 11879637157)) (node (lf 97926090784102505085681668) (lf 1130485978969063432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139104127639757) (lf 792724797103849486) (lf 139104127639757) (lf 139104127639757)) (lf 3473755))) (node (node (node (lf 1237127) (lf 1032259) (lf 1237127) (lf 1237127)) (node (lf 62126769446959) (lf 117661971955796) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 828747553519894548) (lf 48933972254741) (lf 48933972254741)) (node (lf 1117028513516142806) (lf 9076897092324469669996) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1543675923) (lf 1116991674574110772) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 783720901618548780) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 882802294390292528) (lf 2056403) (lf 2056403)) (lf 8389599329)) (node (node (lf 10671595665) (lf 7822122127965194256400) (lf 10671595665) (lf 10671595665)) (node (lf 4094074909) (lf 1008906380545622070) (lf 4094074909) (lf 4094074909)) (node (lf 15906676901) (lf 972852292208410632) (lf 15906676901) (lf 15906676901)) (lf 3506477)) (node (node (lf 12416589961) (lf 109962706092076) (lf 12416589961) (lf 12416589961)) (node (lf 126458200129670) (lf 85221278859272) (lf 126458200129670) (lf 126458200129670)) (node (lf 69826572574823) (lf 882806686598234126) (lf 69826572574823) (lf 69826572574823)) (lf 3244397)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 26941055131685) (lf 11677974574) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270217) (lf 1130500272888872972) (lf 14564270217) (lf 14564270217)) (node (lf 111830139851395719213236274) (lf 7969741118750436147220) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 42333143965709) (lf 819744752982736926) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953460909) (lf 16912466044) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 1130511268676403222) (lf 1761367) (lf 1761367)) (lf 66527500640313)) (node (node (lf 954848892909928580) (lf 1117004865827602499) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 1116987274044571692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353181) (lf 1062950677531951160) (lf 16980353181) (lf 16980353181)) (lf 3547567)) (node (node (lf 1400995) (lf 810727106220032016) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 8855355999663247949896) (lf 4228309039) (lf 4228309039)) (node (lf 13282196222757368004680) (lf 8707836057283482812428) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473723))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 123157516910646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 90170355646478) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664576181) (lf 9076861016248450646038) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25839664226315) (lf 864785697394393132) (lf 25839664226315) (lf 25839664226315)) (node (lf 8929043885775664726162) (lf 8265060165114212745244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769431) (lf 882795697320525860) (lf 66526963769431) (lf 66526963769431)) (lf 1121530463204868280)) (node (node (lf 963870386419851398) (lf 131952335110256) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622837) (lf 8855337970971087274030) (lf 16711622837) (lf 16711622837)) (node (lf 106994141370981130044981282) (lf 1130538759554515012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077)) (node (node (lf 1368103) (lf 95667980976156) (lf 1368103) (lf 1368103)) (node (lf 12953575609) (lf 9298276029010826690656) (lf 12953575609) (lf 12953575609)) (node (lf 68726792478765) (lf 1044917583901540366) (lf 68726792478765) (lf 68726792478765)) (lf 3440973))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (node (lf 105015240155303) (lf 117661166649416) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174882961) (lf 16845225998) (lf 16174882961) (lf 16174882961)) (node (lf 69827109511223) (lf 9076770958549554233392) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1224988445433233416) (lf 954858789453594670) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 1008893186406088734) (lf 134702591025301) (lf 134702591025301)) (node (lf 778333) (lf 1130522264866586662) (lf 778333) (lf 778333)) (lf 115457101795695841518534718)) (node (node (lf 12684861589) (lf 116557896908816) (lf 12684861589) (lf 12684861589)) (node (lf 1564827) (lf 9150593965840568942644) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 129752774852716) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 12416589991) (lf 112160789856286) (lf 12416589991) (lf 12416589991)) (node (lf 117111747289221) (lf 792718755695558664) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104396091597) (lf 1044926379994693646) (lf 139104396091597) (lf 139104396091597)) (lf 3408225))) (node (node (node (lf 1188959098322862084) (lf 810737553593761820) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62125695672337) (lf 138552693194836) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726246480931749908) (lf 1044920335634071572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1117028512710705334)) (node (node (lf 12013723795) (lf 954863187500105782) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 8264961094718503436332) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321749) (lf 1044931880975925296) (lf 6510321749) (lf 6510321749)) (lf 8389402689)) (node (node (lf 15100797073) (lf 702640715162943504) (lf 15100797073) (lf 15100797073)) (node (lf 8389107741) (lf 7822338327135587500096) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 972854491231666188) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 1044936280432230564) (lf 123156845821996) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259970569) (lf 1107970729612066824) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995246) (lf 972885277557686286) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 112162266251316) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153092) (lf 972862741059141644) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577880275) (lf 7969786154746709934100) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017446539126980612) (lf 954849988058832926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 7822203199355556839452) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384979) (lf 1130531059885998102) (lf 14564384979) (lf 14564384979)) (lf 136905775456473)) (node (node (lf 954862087519248516) (lf 1117009266760155220) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953558581) (lf 7379517380278345973806) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604055) (lf 1130537659237564472) (lf 8523604055) (lf 8523604055)) (lf 3260681)) (node (node (lf 55528894341157) (lf 7527172381168909221904) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 954875279644983372) (lf 8523341871) (lf 8523341871)) (node (lf 16712016103) (lf 747678904554258446) (lf 16712016103) (lf 16712016103)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349391) (lf 12214845494) (lf 26941189349391) (lf 26941189349391)) (node (lf 1974477) (lf 138000520839182) (lf 1974477) (lf 1974477)) (node (lf 136905641205973) (lf 9002803831672416895012) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 25840603750407) (lf 1116987276527599660) (lf 25840603750407) (lf 25840603750407)) (node (lf 29140480991253) (lf 9150593952646429409308) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900403601495457864) (lf 1130533259848810532) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2072827)) (node (node (lf 221203) (lf 136350381621368) (lf 221203) (lf 221203)) (node (lf 499755) (lf 9150548926545760272430) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 1130533263338471512) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 12282355879) (lf 109961632350236) (lf 12282355879) (lf 12282355879)) (node (lf 12953526449) (lf 1135039055949430896) (lf 12953526449) (lf 12953526449)) (node (lf 62129722466349) (lf 1107967979624251406) (lf 62129722466349) (lf 62129722466349)) (lf 3391829))) (node (node (node (lf 1543577607) (lf 16107044899) (lf 1543577607) (lf 1543577607)) (node (lf 104465417232554) (lf 138551887888456) (lf 104465417232554) (lf 104465417232554)) (node (lf 5839167571) (lf 698140415546802196) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 9076897059339120836656) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9731940489) (lf 1080959579020197934) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 6641611587432091074604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778315) (lf 1130533259983028262) (lf 778315) (lf 778315)) (lf 8523849793)) (node (node (lf 14832607389) (lf 136349106503696) (lf 14832607389) (lf 14832607389)) (node (lf 2056371) (lf 9150449851752004452406) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 1108015261108060268) (lf 7852564517) (lf 7852564517)) (lf 3211559)) (node (node (lf 15637880999) (lf 131951999451166) (lf 15637880999) (lf 15637880999)) (node (lf 1026937276696404100) (lf 882790748243132424) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139104127590573) (lf 1107976775717404686) (lf 139104127590573) (lf 139104127590573)) (lf 3195235))) (node (node (node (lf 1188989885118226436) (lf 918820090991370268) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11216124835161333678096) (lf 136353804124246) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510599237829) (lf 85222084165652) (lf 121510599237829) (lf 121510599237829)) (lf 66528440393785)) (node (node (lf 46731190509587) (lf 100066497904694) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 864785694911365164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 96767426019376) (lf 6241820749) (lf 6241820749)) (lf 7584096321)) (node (node (lf 15101075613) (lf 7379472327789397770256) (lf 15101075613) (lf 15101075613)) (node (lf 16980123837) (lf 963875881829974080) (lf 16980123837) (lf 16980123837)) (node (lf 7986864231) (lf 6789068428839538032652) (lf 7986864231) (lf 7986864231)) (lf 3244337)) (node (node (lf 1044936280432214152) (lf 11543756844) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13490495625) (lf 698139315498287116) (lf 13490495625) (lf 13490495625)) (node (lf 7584211049) (lf 1044953867785797646) (lf 7584211049) (lf 7584211049)) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 900809545336029200) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 131953475846196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285601103884) (lf 1130533258238197772) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727597867061) (lf 9076861015148939018260) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552966797) (lf 1134996726899245086) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855301943827497320592) (lf 8264952078723155656732) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134423) (lf 1130537656955863062) (lf 14430134423) (lf 14430134423)) (lf 136905641238713)) (node (node (lf 10256777044238822162438) (lf 1135024764781297750) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1405189058732695606) (lf 7379562416274619760686) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1585320401457348696) (lf 1130522266879852612) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244301)) (node (node (lf 12148121765) (lf 9150666003643397701648) (lf 12148121765) (lf 12148121765)) (node (lf 12953575583) (lf 8855446078252865290324) (lf 12953575583) (lf 12953575583)) (node (lf 16175145161) (lf 972858889278226446) (lf 16175145161) (lf 16175145161)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 12886237248) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 117660629778496) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646737) (lf 138001863180302) (lf 1646737) (lf 1646737)) (node (lf 139104664461493) (lf 9076897053841562697766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9961448981879765196806) (lf 819750800632234030) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325255864341) (lf 8264952079822667284510) (lf 64325255864341) (lf 64325255864341)) (node (lf 136904298930391) (lf 1130538757407031332) (lf 136904298930391) (lf 136904298930391)) (lf 8389566573)) (node (node (lf 1269899) (lf 86871082516496) (lf 1269899) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 1008901982499110958) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990891) (lf 1130538760896692312) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 15503515783) (lf 123155772080156) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 85221278072840) (lf 680003) (lf 680003)) (node (lf 110016824881924623630630956) (lf 972867685371379726) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 131955086458956) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 747682760227078164) (lf 14430134419) (lf 14430134419)) (node (lf 136905775538359) (lf 9076861041537218084932) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11879456905) (lf 819754099167117364) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 7822203208151649861676) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 1107976778201088038) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523751521)) (node (node (lf 10551960982613777399830) (lf 6641530507245635469328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 9150548930943806783542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241477) (lf 138005219033198) (lf 15638241477) (lf 15638241477)) (lf 3326247)) (node (node (lf 15637815461) (lf 95669054717996) (lf 15637815461) (lf 15637815461)) (node (lf 1646727) (lf 1044920334828765192) (lf 1646727) (lf 1646727)) (node (lf 8855504637150434525356) (lf 1044931877552914446) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211625))) (node (node (node (lf 13490004101) (lf 1080949679992627228) (lf 13490004101) (lf 13490004101)) (node (lf 97318524526737) (lf 136354475212896) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510330671253) (lf 738675561106538518) (lf 121510330671253) (lf 121510330671253)) (lf 66528440295481)) (node (node (lf 10182981046450943836164) (lf 1116998271643877440) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 9150503889449974857772) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 1107982275759226928) (lf 8389369885) (lf 8389369885)) (lf 3285391)) (node (node (lf 123158188507292) (lf 7084333429808762830864) (lf 123158188507292) (lf 123158188507292)) (node (lf 12684992669) (lf 1008911878103760960) (lf 12684992669) (lf 12684992669)) (node (lf 1908967) (lf 6789140486433576091660) (lf 1908967) (lf 1908967)) (lf 3408183)) (node (node (lf 7181033515) (lf 109962840309806) (lf 7181033515) (lf 7181033515)) (node (lf 15638143177) (lf 1130485979237498892) (lf 15638143177) (lf 15638143177)) (node (lf 7584161841) (lf 1108015258624950286) (lf 7584161841) (lf 7584161841)) (lf 3277175))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 15772016811) (lf 131953073193006) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 792710503452598284) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145137) (lf 9076473705580984451092) (lf 16175145137) (lf 16175145137))) (node (node (lf 93468824273035) (lf 85770363232284) (lf 93468824273035) (lf 93468824273035)) (node (lf 106114751783057) (lf 16107159664) (lf 106114751783057) (lf 106114751783057)) (node (lf 9002984002601856041108) (lf 828747553654112278) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306077753)) (node (node (lf 117108525670533) (lf 1008918477656555596) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 9150666019036560490540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 1130522266074546232) (lf 14832803997) (lf 14832803997)) (lf 3449251)) (node (node (lf 319523) (lf 7379508356586416799760) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 1116998269160849472) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 8707655913298387664908) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 1089541) (lf 89619862372368) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 109963377180726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832738445) (lf 85222083428366) (lf 14832738445) (lf 14832738445)) (node (lf 136905641320661) (lf 9002803823975835500566) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7527046286980775231620) (lf 783720897659125804) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 8855337961075482624028) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 1130500274499485732) (lf 48934106603593) (lf 48934106603593)) (lf 1121531563521802424)) (node (node (lf 963857191810515078) (lf 1117024659922944112) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16711622839) (lf 864786794422992942) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 107762542297156) (lf 942181) (lf 942181)) (lf 3457297)) (node (node (lf 15369281669) (lf 1134986279391297552) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 1117010363788755030) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 828744798566531086) (lf 15906726059) (lf 15906726059)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 13690830915) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 12885934144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16175079629) (lf 129752774836238) (lf 16175079629) (lf 16175079629)) (node (lf 9298262528114529304756) (lf 9076626843361478115376) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 26939175854089) (lf 918829986595848227) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573461) (lf 963857190132301854) (lf 134702322573461) (lf 134702322573461)) (node (lf 1117015867454570708) (lf 882796796832153638) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1139548160517701820)) (node (node (lf 10478164998020038606860) (lf 105562780467216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056381) (lf 954862085505450036) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 1099005862830047336) (lf 7315726437) (lf 7315726437)) (lf 3178789)) (node (node (lf 12416508069) (lf 98966650126366) (lf 12416508069) (lf 12416508069)) (node (lf 97926681079912863791333380) (lf 738675560167014408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127639725) (lf 828753594659684366) (lf 139104127639725) (lf 139104127639725)) (lf 3539291))) (node (node (node (lf 1368199) (lf 734173611149213724) (lf 1368199) (lf 1368199)) (node (lf 62125695688721) (lf 123159530176596) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135043605) (lf 1130504671472320532) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117028513516142774) (lf 1108019656671527022) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 82814444134824463330082835) (lf 1135006073083625524) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508503) (lf 7527082324569524437036) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 1130511270421233712) (lf 1728667) (lf 1728667)) (lf 8389599297)) (node (node (lf 12953313437) (lf 8855139796094808195088) (lf 12953313437) (lf 12953313437)) (node (lf 8389107765) (lf 9150666024534118629430) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 7969786148149640167432) (lf 16443547845) (lf 16443547845)) (lf 3522861)) (node (node (lf 15637881009) (lf 112161729380396) (lf 15637881009) (lf 15637881009)) (node (lf 1646665) (lf 137997836992520) (lf 1646665) (lf 1646665)) (node (lf 69826572574767) (lf 972878680487821326) (lf 69826572574767) (lf 69826572574767)) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 100067638165556) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012041) (lf 828739305504964620) (lf 15638012041) (lf 15638012041)) (node (lf 16577896691) (lf 9002758786880050085908) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217707533) (lf 864780749256523806) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 8264852999531353325596) (lf 11879686289) (lf 11879686289)) (node (lf 65426915254295) (lf 972862741730230294) (lf 65426915254295) (lf 65426915254295)) (lf 136905775554793)) (node (node (lf 954862087519248530) (lf 1135019264605519939) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 7527082325669036064814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 1130533261190987832) (lf 6510338135) (lf 6510338135)) (lf 3178761)) (node (node (lf 1466531) (lf 819734305474789392) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 8265096220299510841420) (lf 4228309023) (lf 4228309023)) (node (lf 13282196226605860044872) (lf 9003074034455920082956) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 10603749406) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 131953610063926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097415308) (lf 91269867290638) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104933028069) (lf 9002758795676143108132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 17043571204103) (lf 918828892922937388) (lf 17043571204103) (lf 17043571204103)) (node (lf 1482805) (lf 9298077833243826683932) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 972867689868099620) (lf 53332287332425) (lf 53332287332425)) (lf 1024123)) (node (node (lf 7896026205551422750854) (lf 131949851967555) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 8265060175009817395246) (lf 16711688377) (lf 16711688377)) (node (lf 1892581) (lf 1044953871208480856) (lf 1892581) (lf 1892581)) (lf 3162391)) (node (node (lf 10846928735012479320070) (lf 98966515908636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575601) (lf 1117015861346893920) (lf 12953575601) (lf 12953575601)) (node (lf 62129722662957) (lf 1062931982679457806) (lf 62129722662957) (lf 62129722662957)) (lf 3457357))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780697969082534) (lf 123158724870216) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16175079569) (lf 138005084798990) (lf 16175079569) (lf 16175079569)) (node (lf 66528440148023) (lf 9076843016143592292400) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1225005488064806924) (lf 1008901980485435427) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 134702322458773) (lf 9298275992726942973982) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 1044926383417786406) (lf 761939) (lf 761939)) (lf 8523849849)) (node (node (lf 14832345237) (lf 117657408552976) (lf 14832345237) (lf 14832345237)) (node (lf 2056383) (lf 1008905281033994292) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 138004547879020) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 11879637129) (lf 116558836432926) (lf 11879637129) (lf 11879637129)) (node (lf 1026937276964864197) (lf 1130500272620437512) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 139104396091565) (lf 1062940778772611086) (lf 139104396091565) (lf 139104396091565)) (lf 3473761))) (node (node (node (lf 9740205138888510980100) (lf 819744752848519196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446929) (lf 14228111444) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530437) (lf 1130531059751780372) (lf 119311307530437) (lf 119311307530437)) (lf 1112522164304265398)) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 9150404810258172526636) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 1130531061630828592) (lf 6510321741) (lf 6510321741)) (lf 8121098337)) (node (node (lf 15101075615) (lf 6420241635954756255760) (lf 15101075615) (lf 15101075615)) (node (lf 12953559221) (lf 8855355995265201438784) (lf 12953559221) (lf 12953559221)) (node (lf 7449944167) (lf 1107962482066046988) (lf 7449944167) (lf 7449944167)) (lf 3506479)) (node (node (lf 1044931881714614408) (lf 131952938975276) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333745161) (lf 1130538755527983112) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 1044942872669356046) (lf 1974385) (lf 1974385)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 783715955024183312) (lf 1335429) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 116560312827956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249052438445024641036) (lf 1044920335097200652) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9224480056519836713138) (lf 792714905660030996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049483) (lf 1080950779504255006) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953460881) (lf 8264925057125391384604) (lf 12953460881) (lf 12953460881)) (node (lf 119311441748119) (lf 1062934734277804054) (lf 119311441748119) (lf 119311441748119)) (lf 136905775456441)) (node (node (lf 1237015) (lf 1135023665269669972) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 7527091332868290822190) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376054815) (lf 1107986673805738040) (lf 6376054815) (lf 6376054815)) (lf 3293449)) (node (node (lf 10773132750418740527108) (lf 7822320286348798918672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341855) (lf 9150548943038434689100) (lf 8523341855) (lf 8523341855)) (node (lf 16175145189) (lf 792714901499052046) (lf 16175145189) (lf 16175145189)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060971) (lf 109964048269376) (lf 61026184060971) (lf 61026184060971)) (node (lf 1679505) (lf 101165472088078) (lf 1679505) (lf 1679505)) (node (lf 136905641205941) (lf 9076861023945032040484) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 81604190059559036492267526) (lf 1135001675037114412) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987412517) (lf 1008892086894460956) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691900407449987481672) (lf 90170356252708) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 2056435)) (node (node (lf 1286299) (lf 138549404876924) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 8855446057362144362542) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 118757658574936) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 11745419399) (lf 112160655638556) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 1135043453995942008) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 68726792429645) (lf 747687700647411726) (lf 68726792429645) (lf 68726792429645)) (lf 3424597))) (node (node (node (lf 2617319431) (lf 16107462768) (lf 2617319431) (lf 2617319431)) (node (lf 104465417232550) (lf 13422805064) (lf 104465417232550) (lf 104465417232550)) (node (lf 14430150867) (lf 1130485979774369812) (lf 14430150867) (lf 14430150867)) (node (lf 113039213253971786519593014) (lf 9076861034940148318264) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 9731940489) (lf 1116988376039227438) (lf 9731940489) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 6715398563727063498796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007711) (lf 91269867880486) (lf 1007711) (lf 1007711)) (lf 8523817073)) (node (node (lf 8117414155484147122316) (lf 138548129792016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 8265060179407863906358) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 1130538762238869612) (lf 6778560549) (lf 6778560549)) (lf 3227943)) (node (node (lf 15637733513) (lf 136350046027806) (lf 15637733513) (lf 15637733513)) (node (lf 1026937276964839556) (lf 1130511267736879112) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 139104127393965) (lf 828759092217905166) (lf 139104127393965) (lf 139104127393965)) (lf 3309923))) (node (node (node (lf 9731907719) (lf 954852741669879836) (lf 9731907719) (lf 9731907719)) (node (lf 11216124835161333661712) (lf 138552827412566) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 134704738771141) (lf 137998642298900) (lf 134704738771141) (lf 134704738771141)) (lf 8121147497)) (node (node (lf 46732801122323) (lf 918839888039215168) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104703966975552176150) (lf 7822320301741961707564) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820701) (lf 138000521347120) (lf 6241820701) (lf 6241820701)) (lf 3162371)) (node (node (lf 15101075601) (lf 8855211853688846254096) (lf 15101075601) (lf 15101075601)) (node (lf 12685058221) (lf 8855446067257749012544) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 7231790286609372577804) (lf 7449927719) (lf 7449927719)) (lf 3391797)) (node (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 1777865) (lf 666609718919331852) (lf 1777865) (lf 1777865)) (node (lf 62129856913457) (lf 1108004263508508686) (lf 62129856913457) (lf 62129856913457)) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 900799095143686160) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 136351522422836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832738501) (lf 85221547294732) (lf 14832738501) (lf 14832738501)) (node (lf 66528305913909) (lf 6125057705276382412822) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6346382602072256233604) (lf 1134993975838007326) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 8264961085922410414108) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 1130538756467507222) (lf 16577650839) (lf 16577650839)) (lf 136905641107641)) (node (node (lf 100615985488019) (lf 1080987066810892384) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 7527136368864564609070) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843421) (lf 1044942876092203076) (lf 1843421) (lf 1843421)) (lf 3162383)) (node (node (lf 11611185285) (lf 9298239956233342550032) (lf 11611185285) (lf 11611185285)) (node (lf 12819292335) (lf 9150593983432754987092) (lf 12819292335) (lf 12819292335)) (node (lf 16712016073) (lf 1044916484389896206) (lf 16712016073) (lf 16712016073)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 12885450816) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 123158187999296) (lf 61026049810471) (lf 61026049810471)) (node (lf 1974497) (lf 118757658394638) (lf 1974497) (lf 1974497)) (node (lf 139104664330421) (lf 7969822198936891752496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9961448981879698046982) (lf 864786796906020910) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 8264961087021922041886) (lf 64324987297813) (lf 64324987297813)) (node (lf 136903762043081) (lf 792724804284579878) (lf 136903762043081) (lf 136903762043081)) (lf 114852565098911132447113276)) (node (node (lf 1286173) (lf 94567664025616) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 9150666020136072118318) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 1062977065811017832) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 127005875364007) (lf 131951865233436) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 137997836206088) (lf 1613893) (lf 1613893)) (node (lf 110016382146554406048989228) (lf 1044925280483049486) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211609))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365777) (lf 136353133035596) (lf 26941189365777) (lf 26941189365777)) (node (lf 1089988771796639890) (lf 1130494775867523092) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905775440087) (lf 9076861052532334362712) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1187977) (lf 954862087988478004) (lf 1187977) (lf 1187977)) (node (lf 31339772796967) (lf 8264925065921484406828) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 1130538757541249062) (lf 1810643) (lf 1810643)) (lf 8523751489)) (node (node (lf 10551960982613777399822) (lf 7084252365015470014480) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 8855446061760190873654) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 1130538762775740532) (lf 15638241445) (lf 15638241445)) (lf 3375405)) (node (node (lf 12416491657) (lf 98967589650476) (lf 12416491657) (lf 12416491657)) (node (lf 1892567) (lf 1130531058946473992) (lf 1892567) (lf 1892567)) (node (lf 9298240007368015970476) (lf 1062946276330831886) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3260777))) (node (node (node (lf 13490069641) (lf 1116982328255512604) (lf 13490069641) (lf 13490069641)) (node (lf 132503030849709) (lf 138553498501216) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704470204565) (lf 747682760361295894) (lf 134704470204565) (lf 134704470204565)) (lf 66528440164409)) (node (node (lf 10182981059645083369476) (lf 1116998268757762112) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 9150548925446248644652) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 1130538758212337712) (lf 15101305045) (lf 15101305045)) (lf 3293443)) (node (node (lf 1008911880251736208) (lf 7379481334988652527632) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 16980091053) (lf 9150666030031676768320) (lf 16980091053) (lf 16980091053)) (node (lf 15638257831) (lf 9002749775282748817420) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 14564270217) (lf 738675560435449868) (lf 14564270217) (lf 14564270217)) (node (lf 13577312605488510992432) (lf 135247849963534) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 8633859947400709554314) (lf 136351119769646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 792718755963994124) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506990739632) (lf 6125057704176870785044) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1155085) (lf 783715955963707422) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 138555109113976) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002017000365523092) (lf 1130504671606538262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121032793)) (node (node (lf 117110136348821) (lf 1080976071694614604) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 1080958477025542188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353229) (lf 1044936279022436408) (lf 16980353229) (lf 16980353229)) (lf 3482023)) (node (node (lf 1351843) (lf 7527082309176361648144) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 1135012667670364224) (lf 4362592287) (lf 4362592287)) (node (lf 13282196226605860044900) (lf 9002803818478277361676) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391803))) (node (node (node (lf 872488965) (lf 10940022812) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 112162400469046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480269) (lf 85222217662478) (lf 15906480269) (lf 15906480269)) (node (lf 136905641320629) (lf 9076590800270807924758) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7527046286980976582788) (lf 810742501865848876) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308936883) (lf 900805695837372444) (lf 16308936883) (lf 16308936883)) (node (lf 66526426882133) (lf 828752501791981604) (lf 66526426882133) (lf 66526426882133)) (lf 9187586568371679461560)) (node (node (lf 963870386419851410) (lf 1117024657037197379) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953526453) (lf 7822320302841473335342) (lf 12953526453) (lf 12953526453)) (node (lf 942183) (lf 138001863524420) (lf 942183) (lf 942183)) (lf 3522833)) (node (node (lf 99517413499013) (lf 86871887822876) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 9150666047623862812768) (lf 4362543153) (lf 4362543153)) (node (lf 137454793089194) (lf 882787994900283406) (lf 137454793089194) (lf 137454793089194)) (lf 3375437))) (node (node (node (lf 11074183301) (lf 14228414548) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 112163608428616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174915729) (lf 138004547862542) (lf 16174915729) (lf 16174915729)) (node (lf 2023543) (lf 882802291370393648) (lf 2023543) (lf 2023543))) (node (node (lf 26939175837705) (lf 918829992434565166) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 8855446048566051340318) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454570696) (lf 1130511269750145062) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 9335178535360133824700)) (node (node (lf 85837127663780156267462668) (lf 109960827043856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 9150548929844295155764) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 1130537662458789992) (lf 7852597349) (lf 7852597349)) (lf 3195173)) (node (node (lf 11208532105) (lf 105563719991326) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115941660810297348) (lf 747682759421771784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091621) (lf 882796790993436686) (lf 139104396091621) (lf 139104396091621)) (lf 3318163))) (node (node (node (lf 1122313) (lf 774708756574732316) (lf 1122313) (lf 1122313)) (node (lf 35737416605713) (lf 131955623329876) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 882790749048438804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1117028513516011702)) (node (node (lf 10134659219) (lf 98966986276916) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 7822230229749414133804) (lf 30239992635415) (lf 30239992635415)) (node (lf 137453719142554) (lf 972874286937866288) (lf 137453719142554) (lf 137453719142554)) (lf 8389533793)) (node (node (lf 15100797085) (lf 9150287701274697891856) (lf 15100797085) (lf 15100797085)) (node (lf 4094009373) (lf 9298276005921082507318) (lf 4094009373) (lf 4094009373)) (node (lf 16443547813) (lf 9076861008551869251592) (lf 16443547813) (lf 16443547813)) (lf 3359023)) (node (node (lf 15637815433) (lf 116559775957036) (lf 15637815433) (lf 15637815433)) (node (lf 57730333745221) (lf 1098963530357309448) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324271) (lf 1044936275599491086) (lf 69826438324271) (lf 69826438324271)) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 105565196386356) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 1130504670935449612) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 9076545763175022510100) (lf 16443662547) (lf 16443662547))) (node (node (lf 42334217805837) (lf 918823944785068062) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 7527046286976412385308) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856315822162) (lf 1130522263792844822) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 136905775554777)) (node (node (lf 954862087049461892) (lf 112161125810252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 8264952088618760306734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 138001058218040) (lf 8523620447) (lf 8523620447)) (lf 3211529)) (node (node (lf 1351717) (lf 7379562399781945344016) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 9150539935839179931724) (lf 8523341879) (lf 8523341879)) (node (lf 13282196226605860028488) (lf 9076861010750892507148) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 11544059948) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 136351656640566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679561) (lf 137999849668622) (lf 1679561) (lf 1679561)) (node (lf 139104933028053) (lf 9076545771971115532324) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 25840603766799) (lf 1008900885470511148) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579237) (lf 8265096193911231774748) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769429) (lf 1044925283906158628) (lf 66526963769429) (lf 66526963769429)) (lf 1040507)) (node (node (lf 237595) (lf 1135043456478969976) (lf 237595) (lf 237595)) (node (lf 1116998273120780468) (lf 8855355985369596788782) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925349) (lf 1130531064315183192) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 10847144907794593103878) (lf 100066027552796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953559225) (lf 1135030259856408672) (lf 12953559225) (lf 12953559225)) (node (lf 68727060930637) (lf 82470754238478) (lf 68727060930637) (lf 68727060930637)) (lf 3490125))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (node (lf 855780697969082534) (lf 131954818023496) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1080987069563076752) (lf 135250333057038) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 69826975260727) (lf 1062946276465541168) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1225005488064806920) (lf 1008901984982138926) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 6936804533563976614036) (lf 1116979577463177246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 1130531060959739942) (lf 761931) (lf 761931)) (lf 8523849841)) (node (node (lf 12684861581) (lf 123154966773776) (lf 12684861581) (lf 12684861581)) (node (lf 1466539) (lf 9150666023434607001652) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 1099008061853302892) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 15637815463) (lf 117658348077086) (lf 15637815463) (lf 15637815463)) (node (lf 954875284611965060) (lf 828747552714588168) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 132507057627309) (lf 91266847391758) (lf 132507057627309) (lf 132507057627309)) (lf 3514795))) (node (node (node (lf 1188989884648439812) (lf 864780749122306076) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11216124835161333678124) (lf 123159664394326) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134704470319301) (lf 1062934734143586324) (lf 134704470319301) (lf 134704470319301)) (lf 2039929)) (node (node (lf 1220629) (lf 1116992774085738550) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 8855301941074556616748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 1062946279485440048) (lf 8389402717) (lf 8389402717)) (lf 8121098305)) (node (node (lf 12953297041) (lf 6641602564839673528336) (lf 12953297041) (lf 12953297041)) (node (lf 12953559213) (lf 918839885556187200) (lf 12953559213) (lf 12953559213)) (node (lf 7986815079) (lf 6051198665889813790732) (lf 7986815079) (lf 7986815079)) (lf 3178801)) (node (node (lf 1044936279761125512) (lf 136350985551916) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646789) (lf 76967625998348) (lf 1646789) (lf 1646789)) (node (lf 62129856946281) (lf 107759522054158) (lf 62129856946281) (lf 62129856946281)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 864780748316999696) (lf 1138823) (lf 1138823)) (node (lf 90673421184014633310388236) (lf 117659824472116) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124496039062568972) (lf 1130531059214909452) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007157) (lf 882786898207604756) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 1116982328389730334) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174817457) (lf 8855220867485170778140) (lf 16174817457) (lf 16174817457)) (node (lf 16577667287) (lf 85222218383382) (lf 16577667287) (lf 16577667287)) (lf 136905775325369)) (node (node (lf 30238650327059) (lf 116559172321364) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023607) (lf 8264961095818015064110) (lf 66524816023607) (lf 66524816023607)) (node (lf 8523603999) (lf 1130538758749208632) (lf 8523603999) (lf 8523603999)) (lf 3326217)) (node (node (lf 10773348923200854310916) (lf 9150503874056812068880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 963882478899740748) (lf 12953575607) (lf 12953575607)) (node (lf 16712016101) (lf 828743699054886926) (lf 16712016101) (lf 16712016101)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 12215148598) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 112163071557696) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843401) (lf 138001057775630) (lf 1843401) (lf 1843401)) (node (lf 136905641074869) (lf 9002803832771928522790) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9961448974183116652550) (lf 94568939765804) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 8264916051025648255006) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509781) (lf 1098968479434702884) (lf 123709622509781) (lf 123709622509781)) (lf 2056427)) (node (node (lf 1302683) (lf 138546921832515) (lf 1302683) (lf 1302683)) (node (lf 516139) (lf 9150593962542034059310) (lf 516139) (lf 516139)) (node (lf 1990887) (lf 138003205701720) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 15503581351) (lf 116558702215196) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 630578716434595848) (lf 565315) (lf 565315)) (node (lf 59930162339885) (lf 792723697592205326) (lf 59930162339885) (lf 59930162339885)) (lf 3539285))) (node (node (node (lf 2617368583) (lf 16107044931) (lf 2617368583) (lf 2617368583)) (node (lf 104465350082726) (lf 116561923440716) (lf 104465350082726) (lf 104465350082726)) (node (lf 16309199059) (lf 738675560972320788) (lf 16309199059) (lf 16309199059)) (node (lf 113038991888536552793096246) (lf 8560262135479863541828) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1187981) (lf 1135002774548742190) (lf 1187981) (lf 1187981)) (node (lf 9002857884217955877012) (lf 7084333445201925619756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680011) (lf 137999850258470) (lf 680011) (lf 680011)) (lf 8523817057)) (node (node (lf 1302559) (lf 9664708624) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 8855355989767643299894) (lf 2056363) (lf 2056363)) (node (lf 15906709733) (lf 138005084799086) (lf 15906709733) (lf 15906709733)) (lf 3260711)) (node (node (lf 12416589989) (lf 138549069316126) (lf 12416589989) (lf 12416589989)) (node (lf 1761481) (lf 972862740790706184) (lf 1761481) (lf 1761481)) (node (lf 9298240007368016167116) (lf 882802288551657486) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342691))) (node (node (node (lf 13490004103) (lf 1008895937198424092) (lf 13490004103) (lf 13490004103)) (node (lf 11879702701) (lf 14362329174) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 1130537656821645332) (lf 119311307415701) (lf 119311307415701)) (lf 8121147449)) (node (node (lf 46732801187861) (lf 1008911880586788928) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 8855337969871575646252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369933) (lf 1098975076504469552) (lf 8389369933) (lf 8389369933)) (lf 3195139)) (node (node (lf 105563720745104) (lf 9150359758868735950864) (lf 105563720745104) (lf 105563720745104)) (node (lf 12685058205) (lf 9150593972437638709312) (lf 12685058205) (lf 12685058205)) (node (lf 7986798631) (lf 666609718046916620) (lf 7986798631) (lf 7986798631)) (lf 3424565)) (node (node (lf 3154485291) (lf 100067235512366) (lf 3154485291) (lf 3154485291)) (node (lf 1908937) (lf 1130484879725854732) (lf 1908937) (lf 1908937)) (node (lf 7584210993) (lf 127550731649038) (lf 7584210993) (lf 7584210993)) (lf 3162487)))) (node (node (node (node (lf 1335435) (lf 1008895936393117712) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 138550545711156) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480325) (lf 137998105427980) (lf 15906480325) (lf 15906480325)) (node (lf 68727329169461) (lf 9002749780780306956310) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7526974222789667537028) (lf 89620801896478) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 8855301932278463594524) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068054) (lf 747687708499165220) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 136904835801273)) (node (node (lf 100615985488007) (lf 1117015863829921888) (lf 100615985488007) (lf 100615985488007)) (node (lf 136901614297269) (lf 7822284274044454305838) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843417) (lf 1130531062973005892) (lf 1843417) (lf 1843417)) (lf 3244303)) (node (node (lf 15369347237) (lf 1080943083862753296) (lf 15369347237) (lf 15369347237)) (node (lf 12819292319) (lf 1008922873220038740) (lf 12819292319) (lf 12819292319)) (node (lf 9150666052579048063176) (lf 738672804676943886) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 13423108168) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 131954281152576) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843345) (lf 138003205521422) (lf 1843345) (lf 1843345)) (node (lf 9298276040563618513108) (lf 8560118009296671146032) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1187857) (lf 900815587817930787) (lf 1187857) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 8265060166213724373022) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 136904298930389) (lf 1130500274633703462) (lf 136904298930389) (lf 136904298930389)) (lf 1139548161054703836)) (node (node (lf 10478020865789331144716) (lf 95667175669776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 1080959576537169966) (lf 1548467) (lf 1548467)) (node (lf 1990819) (lf 1130533264412213352) (lf 1990819) (lf 1990819)) (lf 3440927)) (node (node (lf 127005338427527) (lf 136349911810076) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412161093) (lf 698139315229851656) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104396091627) (lf 90167335747598) (lf 139104396091627) (lf 139104396091627)) (lf 3277145))) (node (node (node (lf 1122439) (lf 16912449603) (lf 1122439) (lf 1122439)) (node (lf 62125695688749) (lf 138552156323916) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 792718756500865044) (lf 1744981) (lf 1744981)) (node (lf 136905775440055) (lf 9076861061328427384936) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1450129) (lf 1008905283517022260) (lf 1450129) (lf 1450129)) (node (lf 31339772796951) (lf 8855220876281263800364) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056413) (lf 828759098861748272) (lf 2056413) (lf 2056413)) (lf 8523620417)) (node (node (lf 86441664369572064459407374) (lf 7379400270195359711248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 9150593966940080570422) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 7969624018563054534664) (lf 16443613413) (lf 16443613413)) (lf 3391789)) (node (node (lf 15637880997) (lf 100067101294636) (lf 15637880997) (lf 15637880997)) (node (lf 1761415) (lf 1062934733338279944) (lf 1761415) (lf 1761415)) (node (lf 9298226494919463764140) (lf 1098975073886666766) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309929))) (node (node (node (lf 900799099506311300) (lf 1134996726765027356) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460911) (lf 15033417824) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406084) (lf 1130494776001740822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121131113)) (node (node (lf 99516339626131) (lf 1135012670153392192) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 8855446056262632734764) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 882806692436803640) (lf 16980386013) (lf 16980386013)) (lf 3318163)) (node (node (lf 123158188507280) (lf 7527055287578597376016) (lf 123158188507280) (lf 123158188507280)) (node (lf 16980091037) (lf 9298239982621621616704) (lf 16980091037) (lf 16980091037)) (node (lf 2023655) (lf 6494001588452941152268) (lf 2023655) (lf 2023655)) (lf 3178809)) (node (node (lf 11611234443) (lf 116559910174766) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 1130493675819008012) (lf 14564270277) (lf 14564270277)) (node (lf 16175177961) (lf 6051207677487115059220) (lf 16175177961) (lf 16175177961)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p24969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f9e3ff87e68dff1bfc3fa4ddf8936139a625cc4b1892139a6ddc51d083a113a6cec58b03321e843ed424b8ad2012c1e8400785b6092c003805300aa01440278ea71b41364e3e387a28e5705342734007809e0b6c1258ea700d20154028800709320fd452583e30afe374c3298a54800f013c0288055018e1c14753872b076637240f28dcb000e364c75b80e7025212746e986791b391cae027805100aa031c3828ea700d21cac75b80e7025237246e2849d1ba619f46ce8dcb0c0a0fdc4fd8a4f1b9e179452a4d9d80d202fc02a80510016002400085490ade3afc2c58411011a1f6c6e686f90c061d1c3cf8197078e36d422f80470442042c0b2829a8f4320043a3472b80d202fc02a8051009e3a9c6e48c2f185a364c6e28dcf08c636ec6e5860507ee3a22382cea71b85092e16d8069017e014c02a80510e0a36543958da1184e36bc125816102fe073c0e181cb0a3e36ac6cf8da501f636a2395c70505b602fc043804f0e56147c24c83f5030204a426181350a0a03b40738ea88e570b6c3828d95017e0154028804f0e5637246178c2d0f42364c07381290936139c28e814d03011e86034805500a2001c6e583f704ee076c0f289e31b6a37140468e8c8e570b6c3828d9500d2021c028804f0312092413b81cb096a3adc0738137025202141eb849b004628d44f180891366053408184e714220c4c61b44b59b2a013c03481cb039e09dc2c18051096a0f8c4f1849d011a367225acd95009e072c124824b017e021c21b8ead07ae060409b812901d603b475484df02a60d6a07dc68b1d41001e2318069017e002c00380010a920f1c3d086fb0e5603ec09e808b0302146434384b49b2b031c03480bf00a60154028804f1b46370c2c18d951bb2376e24c83f507c536566188c331bb60f8c24d84e70a3a06040a685051b2a37762318a489bb730c4619842f086e10e41eb818102fe04a41d080ed01ce094c2738d95040a07f4285850508c6177452b84111bb936de005800900020fd41fb8dd91bb615242b78ebf0cf202342c587db0df21d1c3cf8197078e36dc22f846308c236546ef80e7008e0b340874db18cf61a143458db31b6236a43068eb5892e19a2750c56d0a9200240008ea10e9f162c04687e1032e1c0e381874e9d1315ec1f1848b093a126c6e984e70cfa1474744840f089d3abe09d80849d5b10dc05f808702fa04d4034805500a2013c1eb83f7025a03ac0768ea909be054c6ea8dc51b2637246e58dcf08c636ea6eac24b04920d6a6ddc00b000215242b6868b1b751ef60638069017e0154028804f186630c46e18dd51bb236542c1846307c6122c24e849b1bc2139c33e851d1d12103c208808b089e37743de85ff1bb536f62a48dbb8b1639fc1e34d9d838636747568de51b363a346dd4d9d9b7a379c7468d9c9d5b3afc6fe8ec11bd11efe3f487be8f7b1524005800700020f1c3cf87a10df21bec3de872b096603ec3458e109d53139c1a281549b7b070c0e78dbc8e0b01a405f8ead0e0a04f40458179086210dc5234e8d856e3a3239dceb50e751c167618ead07323aa416d80c700d2021c029805500a2013c13f8ec50e0a0dc40b981351d5e07f46d18eb71d72055426f835a9d5f27ac4f184390db627b2382c27f0732269c4d4813102b20dbc0fe873f1cea1c1475789ac9d8b09fc1cc89c306e227cc0fe8ea50262056473a873f14421c14757c29f0efa3abc1774ec39d5a0b6c0638069017e021c0298051009e0224046827f1d863b1c4d98a47026a0dc47624ec79d8e05cc217843914b23b2636d8a5a9d8f26d422181789d873b0c1b88135009e014402982db04fe2984762c50902aa3adc6d14ec3936a05e422189b29d831a2c7504ead80d2021c0b68ead04fe3b0c762808b1d82278c5238a4d06de39e42e786db149d3b1613f816507323ac44d44ec39d5a09fc0b68069010e3a3c0458ec113c6291c526836f1cf2173c2ea8a4f0dce294a760c27f073210bc75889e49d7f19e42b78e809d5b05940348089011a3ab275ec18903813aee1b683b49d7303ac0914eb781ce048a754cea907060e3c5224eb590161f22759c1050202008a754c069071a0e3c752808b1d513ac60fe82529d5f0c441da4ead936a10bc4d94eab82da05cc4d34ea994aa10bc5304ea78312160c0e04ea59d1e2762751c36f07691c6e3fc871a9d4315b47404e9f865a2a2274ec7e90e551f8e3fc87e29d37183431f4e878d661b1225ac00b000212d474383c29d3320043cf47b990161ee274bc7310f953a563e5875f900a1d7a3ddc7050f753a4674889d89d2709fc1da4e91948a3a3e0b289c29d1b002c00480010aaa0f140cc8e8b8f461f1c3a64e89801600041e184b31d0f1e7c40087bc9d0b1ddc3fe87329d070cb42ce86a89d03002c0008549078a162c73fc79f10021f6a73ec46f08b91fbe0fe824e8e0f1c1c3f74e7b831606341ad4e7983fa08aa73bc7950e6320143984e7583360dd41124775900a1dd240dc81b004539ce22984909ce316c410c4e6f853e0bca736c7450f331ffc3a8470b8e161e623b5c7f10ed51d9e40587669cd711542414803900a200a734c80b0e75399e40787438f9e1d0a404c80b10112bee1ba82268fa314ac3ec87ff0fa11c263848736932f04bc0448145019a1cc4402872292ef265c57d808b12ed265e044808f132d) (q (ReplayFast.packedGroup 6 0x15142c54495892a139a6e0c239035d36fe1db855108c20f1a6dec463078d101e2b28475080d36ee17682d88fc31e443f085869b730ecc0bb4db780de1c563e38714861b15fc02f83e286170c2c1a3830c8067060c01942d9830a0b626dac18505c606c43fa858c8ff31d5438fc7f90e3d36ce24c83e28bc3004c00781228bbb06140d78c7700dd0b662b8805903610b5616c833f05a904ae200855b0b3d049e0958019024d14be2f0852f0bb91d863f887608ecb1e6c3b24db18ad206a2238c47109cd36be1ce83049b5b1b6c4ec4dab811a2aaa6d4c7910fc1065e0c1802f0426065a6d3c0e7021d368608382d28cd7183432146678cce14dc3354d9f831207062c081c08f1f0cec3cd878e8efb1ff43be46498c9a192451946fb827604d404f445788ae1852334c6690df507fe0c581ff0045366617181b09b2b0d0c1aa822498ef1e643864c4f80da1d1e3a38a2590021c3a3b9c7f90ee525de2c481af0feb1e643ec476f8ffe1dba3decd13056e31da3dac7fd0f69101e203803f07a5184e2a086b50c26139a1e2c3b707891e0e0c181968c1f1ad430784e680670adc2a5803303311dfe2a483e70b1518e618c87510ffe1dfa267c63d0d85029e073810a8147028c00880a6883718e43148540882f105c267841a892312443dd873e8e9f29e453e86cf14fd1b1653c8a7d0dd228f2089c5070d890436086801302251be602483ce8def003437c86f68e57147c24c872a8df7392471f867d1c9919a63348e3d0cf6392a334c68b0cf2391218dc55b079902162fa856d0b19002e2a58196801311e426240078016014c02a80511b42001c005805300a236ba003c5830016014c028804f0cd2073c0e580071b561ef46d240078cd202140e581c3039e002c0038069017e014c0288009000236ac6cf8da50ada152c2c587db0fba1be437d87470f06065c18d820904260e9414d86031b590216334800b00a6014404281b30e9d1ef6345867b1b5236cc1fa8781892e0f8a3a7c66f0b06073c0e58dab1b623692042c1b30cd2002c0638069017e021c0298051010a073c0e18dab1d42367a334c00b018e014c0288da28a3b15b42f9858c81f70dc40bc400b81f6031c02a8051009e370c005866f0a3a1c146e586691b92147c395c3f5098d19a633786790d161a0c6e98dc51ba215fc30683010cd1147624c849d1b92374c33e86791b8a07946e5400b80a2015407d8c2d185e01a4027851d0e0a372c6e7856d0e56372428f83f50986117c0058dc708da11cc273400b801600046de472b80a203ec02a8dcf009e14743828dcb185a30bc0638dc3000e01a4250872b1b8e0fbc1f18a2514a214dc2bf87f5064a1a9c27380ed1cf91cae2b680c700aa01446e18069001600042a48e811d42162c208808d1b6a1f6c6e682210df2278c4f4879f086e0f1c25189ea8a3b014402a80fb185a30bc0638dc3000e01a405f849b07ae139c512851d024205fc0bc82970a12113a382c3f7096b15ec1f14153854a0c1a0a6c7a10f0103ee2c18069017e0144027814d01f6054c75382fd0606073c0e184b507c6126424d86a914a21c146f88c51189e1fd427344b5809e002400083f507de0f5c21784391bc637b46f58df11b7237bc345856f0a961cac2c582b70fb6366437c80e70e8e04940cb897704120a6a0a9c1b3029a03ec0348051009e054a07dc14d0b0601a4028804f001200043de83e307ea0fdc25a8ea705fa0c0c0e180fb0e0a36546fb8dbf0a9215bc3a78e809b2b1c1435486c9151125de0b2828b0d5225dc4df40fb9bf237d46f48dfd01f6370225ac1b30b06013c3de83e307ea053413f84b51b23039c09447bd829a001c0348051009e126424e83d70f7a3a9c17e81cf0d5229443828df91bea1a2c6f447bd87ae06cc0348a248e0b1c146f9867b1bc91c1633e86791bcd05362c18007018e01a405f805100ce013c6198c31029a375c1f783e30936139c28e841d0496289417e812103e605e42ad85050799053602880c7186230cc2c18069009e1c1475382fd060637840a68db707c5053605f849909360f5c09084e70f7a14740a681788e0b014403480c70b06013c38283e3085e36dc6f08303000e013c0958a271b2a022c0b289ae8e0b01a400383d703662892124c7e90f05001e0638087000e1c1416d8069017e014c02a80511b4202160298051009e06242c18ea71b4e0fbc1f18da31852309c6d78249039e070c0e58283010a36ac6cf8da51b76139c22d8493004636a4024872b056e36426eac1870096008a6cec6030bb51cae00480010ada1a2c2a58d9c8e0b001c063806900aa0144027872b05b63a9c3828dc7185e30b41f787f509ce126c07681288feb02fc20e8dbb148e0a3c04689e28e57001c063806900aa014439580bf010e370c6e38c2f185a0fbc41f828304ee36ec52789e3011202344d98a47083e37342d8821314a636d41bf8569009606a40aa82cd0d8d1cae16d804f0b06001c063806900a21fd40a9c18904ee092404381531d6e039c09b8129010a126c1eb802313c601240448c3b0e5626ca0a9c58304ee09fc05f80871d1204ac09483e3026e03ac076843707de060461d8ea902a63752744c08709360f5c4f18089011a26cc52381350a123aa23fac0871bae30cc61883ef07c6126c273841d148e092c045808d1366278c0a981fd0449) (ReplayFast.packedGroup 6 0x3140288e3e896b036c6b3802b03be38d2001c0db1ace109472880c51cc21ffc6c784b5004a000c015802d1c6a396c2ae8df30e1a00041f28ec09be7036c6b380c5047601446f94dcd8aea1eba3a5c2b90e9512d62128e511cc208ec06d8d67018a014425a87110ee617dc6e647ff81b6359c2128e51018a398411d8051004e020477c84b581b601ac6b344259cc2036c6b384b5084a363c0e78e390aea37ec04080c10ffd3bee6fd8e8b8aea009c0608efa8e97154c0cc414d829a0c6225ac0db1ace01540e78e3881fb1d2c07e44259cc2073c71c857501b6359c02a81db1c6a079472a860501b210940d7823f1bf5109606d8d6700561d4c3ac87a10e2a01bc1f284251cba0fa472d80451d15109606d8d67005635546a9851f089e109421084e71cb6124c2aa84b50f063bcc00b800f0412386c0a4809c9df708fc0368c77035d3be66f9870c9def14640c04ef5805e08343c14ef3806a0adc0cc4ef180b20b847564eef81ba01fa776c7a10fb61622775c45509cd036e06e80da9dd300dc2aa8e9d056e1e9438181989d3b118c1e34229829205e206dc3f900be036c1148d8e9d17156c7604229807201fa06dc0db1bf507362aa87831d160f1a06dc3f901b63944061808700be01fc01e8e350452083449e40db839a37ec02b80db1c36079c72f857103c6076472a8e3500661d143cc81af047e398206dc03b01b6017c1fc807e8e973a743a54ee78d12162a0e6c1cd1c713b9602a8ea0878700d41e14ee388be3b86156810c9dbf188c2a04729872e0ed2291c7610e5102ee29185ea817339fc2c640058176001405c45eb847617aa76ec5711d850f0e23183c29db714640bc4ed9827a06026f2c0591bc93b5e165847e9dab0b942468a289da7152434581b09da3151c342858a8aa315441e34ecd88ee0f4a765c5490fad3b161cf81609d8708dc3fe4e8d891206b2738c4631ce1163e29083c48b1b163c290858c8fe719ec3f94e2185c20b8c7104e81801a1e72738c9970a9200d43ed8e99078d292e2558a4a9beb015c7464db58ae206ba4cbc5490b111fe602b8237035e1fe405d4273874e09ca4bbc6ab0c1a1aa2405c5470d0a163a402c56107a120062cb86930d3218542a047ff847e1ff605b87f9035d1fee2c183e28fe715c46da45dd80aa17723f8c367132d1fa60208eca8faf15c44bb47d58ae23a023e7c5711d8518e602a86388f8f0da473847c580a23a323e1c0551be916f62f885bc8f5f01546e5400b8306002a267c6b3099d050e097814282b304c40ac415d8262057235ec6ad0d7906560c181948333060c0cc4145825e05120a3c12f028d04fe097813e828304bc0a043c3876e0f0a1e4c3b70791057e098815e82b704c40ad41ad830a06b20d7c185035d1b2e35786ca8f370f9c76647398f361ce2393c79b0e4d1e463e787ae8e031e4438047178f221c5a37ec7c70df91eb63f887ac8e4b1fc4392460b8ffa182a3bbc7fd0eed1bd640286f48f5320143d4478990161e22072c80b01c91de640587788f831fa43fd471990021c62006c7ff0019182e3f9860a8a571f5c295478d8faa14aa26dc7c509b51e2e3e184da8f131f0426d433b8f1a0cea3c3c78906751ca63c5833a8deb1e1c19d40e58e520392006c6f500191bf637e800c8e031c040064db1830e36c222bc6b508ad065e2a7819682271acc0894ddb80c6376a30ac6b50c29081e0c5820682ab04d40aa41a9830e06a22d3c6b70b4d1b0e35986c28d831acc36046bf8d661afa155c18d0555058609b81608d8f1acc3634e3d8afe38f2753c0651d4d3b0621083d0845f0f9c76241b18ae2061476081b0845308a41a0822e9b7b0f9c6de4ecf810202da766c0351b793b2e0a48109003a0272186c3fd092e0c323c0c5610f011cde39b833b0f9e1e323adc7910eb53b1e2fd858692ef061411c85f512ed1fd63fa85889d8b00d43bf8e7f1b793b0e33d80711d831fd42c547b3900a1eca6dec3b70a9236f275fc02d00dd11ee0c481ee88bb39dc1d440ed8c1e139c076845c88e311ec23843c7876e0f1a75cc5f30b113ab60c281b09bcb06142b88de48607030403641c180c2062418181c09d53000c0364ea1805201ba6e0c1851b813a362b88dca9d1315242b685f50b113a062fd858c9cfb031c0364da99b521c5a726c5450bf21622724ca2500dd391636d8a3e87f7018c1fd47518ea21ffc71fc70d00d538f6031849d07c537f6062806a9bf312b45344df7874a05da6fac2bb0ce618e2310c55108ca188231cc2e30c7201c26f9c0b70e3b1ffc38e45bd8422153420885bc9be31dbc1384273830a09ca3f5c5eb0eb61e443f5478590161e1419d4dcb830a372a04dc09b021537be1bc82ce9bdb00ec03f44898ff202da242c48509ba12226f5c36f044909ce0d782730edf1dbc3a84de98072379e069807e8e5b1ffc3964de585c206c23c0c0450f0101c60c280708b7b168c2de4db381c6046a1fdc57b07f636ca6f1c5390045366602a806e8f0310ac1e845798af20fec3c0479f90021e7c6df47d38c220d6a3d1c8010fa614aa37fc6ff0f451fde3ff87f680e7061402a80718aee3662000c071000201ca6ebc3b7005a0f1a6e9c7310e793746102835a944b28943cf4dcf805a36fa6e6c3a704e5372e11b81ae9b931a1c2c547e18fc21d6a16cc2e10d0a0aec31c82d89b8f))) (q (ReplayFast.packedGroup 6 0x1dcc5f8823b04e209bc05f8df68b7b13847a3803f085a0d0c1aa822b07922b942f88f4515b2065c3a487e30ee616f461c8f438476030c1384ad9807e32ac2088ad9047630aa572cf45196a307401281970e9a1c54572803f17c6300627084e51bfa312a572cc1d09c210b469287eb882227921e4c34306aa08ac09c84e10276375421683c91a4a3074208821113c90f26270813b027237542168f4706860d5411585f1008e00f409d81391baa00940d087eb04220f245e980c715ca33143b7c2390aea0154138876f035d2b9609d81391baa07140e48d1d0ada1f947268a8f9b52001a3f2c34b06a20f941f68d191d4e1fec2c18ddb092e0c221e4c211026a10442a685bd15b22a3c57287e50472364c1e283c901ee316c5df81c907d631aa3f5c5f10b4600f409d81391baa30445dc854d0fd630040e48c150ada3d0a3f5c2390aea01543f581ae9e8f3d2c7a34f459ea63d1460c4f479e9e0d0c1aa822b02720d2c09d80230312093c7a88f471ea63d2460c4f53841a08446584f519ea208ec11b8cd49ea313842728c2d0472312a7a7c34306aa08ac09c834b027633bc6038cf31946084c0118189049e32f47a38f4d847e30c27a5c1390276061c0114f4998022fc45fe8237041e3d1e09c813b1146008a7a2c20f17f93d0e09d81391baa3044012803d17720fac2c48f418fbe3cfe38a8f3d9bfa2fc2174c1f70d5e086437c875d10121d9c36582e90485133e2818379099d3cee04781449e731984090849e9e6f0dfc2858f251d0e188c7984f35859a3c8a799c20304a53cc62e385bf0a813cbe315863b0a813cb6286850f16e53cae29b852d0c8508762788f28813302640aa4217843a0ccc10b4f2986ce02240a24f278a0a18bc792c37f0d85393e12f85e51c9d3c562858f149e430d7c12d8f209e47159c0d4425184aa0d241284f2183ee08620e5c2530396095a78fc4ff1d0d3c7630f82c09d6f0dcc743415f8a2e0e54329815e9acf1b0c743855f1ace176a15fc20b057d399e17e80611d6d057e08c86cb1cce057a122c76d04891e1e3be87868edb1d0c3b64f1b8ace158c3634f1983ee097c10c4f1789ee1af278ac37f1d0d3c4e2cc81f29e2318c436145c9831e07b22e0c5c90b821502784c37d1e110a36146819b03d13c3e1be8f0d89fe1b0a785c77d0e7d3c2627f8f008f6f1ce43db4f0583360b42780c5cd1d0d3bee30786429ddb0d241134ee389a61062730c08f1cc10ad615a87849d9b0a7c3c24e63856a086a730c3bf1cba396e72d84169cbf396c20a4e5d86c213cc04780f7028d396e3d68734900b01244024e5583660932728c08d015e09740ae8e49819a38e639287409c6b155477a414d8e960ae40a64dfd80a237f23a3cef30e8e0002715c02b018e313c05d4007800e01ba70dc02d1c9236fa512c0291d4228946de455188ca15426fdc56907fe1ffa6c7c5710d161dfa6b3c53b0c8535561e38ee303311c4e04081ad016a045c37b46f98f0a154e3ae8218892700a41f48e9c832b0adc0ca446d8ad211b21e7c553057a0f3a244c35b0557184415544738e26092418c43d38bf616321e7c19901fb1d3438a806a81b70fc476640bb8a963bd2001c0031cbe39841e783d31c6a152c2b68eb901b6359c05d8d8f079e1f7c38a80fc88df152c2b685f51dda3bd2181c02700a20c0a1e9ce610006397c2f983d31cba11bc38a87df08e50f4e06d8d671cc20f4c71c8055079e02ec77d8d8e87a711bc38a87df079e000c72f81c51caa1a2c1e9858c88df0f3c05d8d8f01b6359c07ec0fd000f001c000441d89320fc43fd40fd879e036c6b380bb1b1e009c07e806c87a7000c72f8e610bea394420e8e5b07de0f4a20ec7150fbe39840018e5f0ada12243bf43d38006397c73085f51ca21c543ef83cf0ada15a4125804b083a0f4c237858b09131a2c0eb8e5488df000c72f8d551aa6151c731846f09cd11ce1e78e610006397c2b68589132e150c2a38e5b1cc60ffc23a846d80960f4a1e7c0031cbe0f3c715846d1c6a152c239446d81b6359c1f280031cbe0fb472e83eb1cb635546a985690496012c20e83d308da139a1e7c0bb1b1e000c72f80db1ace0fb472e83cf1cc2376c2c18e391bf6015411f808109123c0a239c0bb1b1e036c6b383cf004e014c03580db1ace000c72f83eb1cb60fb472e83e50176363c0138d551aa61c3c38687a10f3206647808f050926107423983cd0df2159470d82bd1cc53c060018e5f1cc201947804f058006397c1f28e610ff63c0671c8f031bf5124e24984e6879f036c6b380fd818237ea05dc0031cbe036c6b380bb07ca0fb41f58e5d1cb601142108efd04960f3c2a1852d0aca38d422f84771bb6398c0158e1b1c560af407180fd033102ee06d8d67017601446fd40bb8006397c05d8e350a963c04730856d01b6359c782806e9e0f103c1e24f058e2a1f7c75c40bb9e02036c6b38dfb00a201bc6fd8e610006397c2b6870d0e2a3c143f387df1ca217d405d85889e0b036c6b380510006397c730870d0f32070c71c8f03847e36d2780c0db1ace00ac0168e351cb63bfe2b48efd87de1ffa6f9c7df0e2a00026e0c2c70211156e2ad84010fff0114760478b883212d63d6878a884b15d46e04003884a394473080db1ace37ec0018e55096a1e646e681d31c7112d60018e55096a036c6b384251ca2) (q (ReplayFast.packedGroup 6 0x19ae1f283e719c60bfe2b0869884df07340ca8ceb180e024c1378cbd05fe15ce1f683e7179600fc67142ff8ae22a4c6038dc9004a1f6c3ef8e990e2a10240038bca84df07442c18ceb1526009464084a109ca2f2c1f682ff19c615cc67d849f091a1fec21d826f129915ce0e2800719461c3c74c87a11b7e0f1c0cc8cf708be0ab42af86910cd50bfe02983ed1526009402580491946317c750870f0e2a1e843ef8199057a33dc2328cfb0d22183417f866488cb15bc33c858a881300fc01d8ce30f36317a0e6c19519d620045498409004a339c603809306aa0d0c270846507ca17845e583eb19c6012c20f822519460f3423a857303321d3438a81cd0a6a1b0c2ef474b827204dc24c812488cb339c2f0819519d620045498409004a339c5e5846513121d2c4c08cde931326240364a938a92152c671804b1945260638787a11d3200945498cfb0d2e2a645538ce31302011c62f855119ee183416486429303009409a8ca313020132553c025009601246518c5f03320ab415e866b19ed2a663d08e99004a117c1e38ce30096328c2b9819895271c543ef856f0cea162a3a5c7150fbe1c3c3d0848719c6152477387038ada33ca243c04b0092328c0198c5e88cb01540298cbd1902160c6ed440990020094673819519d6301c0498355068604dc2a185610ac6157c6718225194633dc2328bcb009a0fac243845f078e1e9438b87030e96337c4c4806d00aa014c2044989826a04dc05f8558890f33ac5e583eb090d26067708198890f2f2c6518135026e07cc0f68e67021a3204156832700a606643a6871500da02fc0bb446599ee328c6718343026a13841a884e50076317c24382d708ca0af454c8ae700f202244c4480199ce04e409d8023032a061c0c485e103d91fae28f84c88e3715841ff8699883e0f422b9c47708ea317c15e8cf6832b04ec09c8195004606542b9809307ee062465e818719460d0c1aa82250a7a155c09c8135069613841a885ff0bb2167c361869b0d1a18bc3188cdf060e33ec08882e318be0adc46d45dd8c5e1b0a2b9c1390276378a204cc811cce32f20cac19519c61024673857317960fa467980250126155c6038355068604d42ff85dd008e08946518555000e1c3c74c87a11b9e0f141e38783033233dc207808f08be0ab42ed853b0c861a3467d86c90b3a2a9a2eec19519c61024673857317960fa46798025180e317c02680070e1e3a642498521039232f47a685dc8ae71024673819519c6301c1aa834309c2139401e803b044a317c240846303aa33cc1aa8135069632f41278c31047e2b6c549807901122602204c57b032a338c1db8025002a024c1a884e50d32011c65181830aaa33cc20485ff080a065c349869f100233dc67d8cdf0b4218242b9874b0e0614aa34cc19501260f0e1e184058aae17fc204859e878733cc62f8ce3068613841a884e50d321a4c34f8cf7090e33ec66f82d308ca1b2415d8b44832b024c1aa8343009608940ca857b063710141a184e10bfe107c0cb86c30a5d09be0608c30832b10042bd804909c213942ff841f02560c6c29780fd8c5e120a049cf47012633bc603819501fa338a0e6cddb190230c406087e281fb00fc5e5804b194600946188051018203f20cac093180e33bc7a3802509c20ef42a68411085a06541098ca3007a011c5e58c5f039a339c1f484930f4a1c5c00341cd807a2f2c01281cd078a1e9438b803d1796009400341cd86aa0d2c1a883eb19d615e41fd81df0392094c6798cfb061e30c466f8cbd047e0b8c58a419589c20ef42168093180e33bc1a1835504561faa049c26f1e8e0f0c5ef803d19620d0c1aa822b032a348460c8e350e921c6c0128f45007631bc6a581cd069613842728253188a178411d809309020efc56d41cd839a118c3b7c5e11a610f0e137834306aa08ac7a381951a42009460c8ad91962011c1e18d3d07d6311418187150fbe3a246a543c39a42031c1e183e91a6215ec6ed8d4b188a3254040823b00a23be43f143c39a422b64658876f0e1e1c3474c879915ca0f0c2bc80030392077c66880711a150f0e6378d21026a13842728d3109020f0c23183f715ea023c5514ae580aa07246684ad99c6a25e63a687150edd0656012804b007e01247a28cb117be31bc0ca876e8fc7014c035476f9bfa31120cacc190e1e1c343d087990f0602ec0ca85211a7a342c0e98cd100aa372c62240938102030c04945e1826a04dc06e85598a3e05e20cbc5590d32167a07ec0fd032d16f620883eb078916ee1d38aee8a9f1e843b8426f86aa0d2c129826e8793322467f827585fa1782137cf4706860d5411583c91e8a2b942f8826f0b7a153c5e280c704ea1dbc64f4275879209bc2a785bd178a031c1a1835504563d1c57285f11e8a160c75e85bb03a6329c3f187110ee60e9c13a47e3804a37f461545bb804a2f1406381f305fa31ec029806b0be21c443b98f431855153e2de826f06860d541158f4707922b942f88f45032e1d243b98f43177616f41a1835504563d1c1e48ae50b463d142f8854f032e1d243f187730b76031c13a80c71e8a0d0c1aa822b15b20d0c1aa822b08821b4c4bc4ad992ea10fc3758afe8b7b09bc7a383c91e8a2ee45fe854f004a1e0c79f874c84df0d0c1aa822b1e8e0f245728f450b7a2ff42a785f1004a04d409b87830e92) (ReplayFast.packedGroup 6 0x1e42058093080601f403d8355068604d41a584e109ca04dc0bb81790892110c1da81dd10020cb4193822509021c4206ec03d1ddd01e6026807901ba09ca03cc09306860d540268699007a08942018079007604d41a584e109ca04dc2f0817702f212041da832d064e10f4388cd670a5d1a66777804c8807158401f84030d311a466208237199916ee64f8237185515ce4c9895f011e25ca237c187007a008a1e7c34309c2167c1e781e887ff1c3c74c87a11aa90c6e15b8a1086030d2c1a8857907f60c220cac0550ea21092048c6230d8501360ca8091009a2f6c60a8c410102350411d8051018e009c05b871f0e2237f213ac275192102ee1ff8690809b0d541a1804d044a061c09c813b017504ae013802d18210136026812b04e704d409b843102f104ae21a804c81fb10d407e812b12e2097c4c8412b84b6098c4ba40fd92da03f44c1404d812617fc1a184e10a5e013436140fd84d225ea026c3f7012617fc297813b0272155c2ed853d0046009429a80fd026a167c0cb868d0c6218bc34d812b03920434026412b812603f423785ff032a0d541a5824f06023d441398d5919aa31242bb812a84e70c0418d85750256015461a85f704e504ae02887af02561d640408715182630441f4806c8637332466283e90bee2caa095c0511d8503f62ff855709c2139420f8401100a0f342ed852f0a6a0c6c07e812a88df2ee4049846f0329153e02b8ec288df2f8c1aa834b08de072412781df0bfe07245e38239074f2f3c1a1834b076a17dc1d38b20890f0c7c169446f97c617fc23785ff178a08340e98bcf06860d2c1da85f70b7511be5e2820d17c60d541a58bc7049e08e42fb8ade87a739b40d743cf8d361b0a138c02b004e2ff2137c0471e69073628f817a817706740114091839a0f940ca809306aa0d0c1e9822508de0fb41f5809118262ff4608802b0ac2107c40283cd17e611d41808bf1184201441e74091804e024465a80bb0e9a1c5460040918bea09c40488cad04de30f2138c5f5195609bc61c40918bea0d0c1a885610e36107c02483cd08ea0b5c0488c57184a09be10680bb0a9e3d0a048c5f506aa0d2c12980c7004e04d4048820d18560204028823b083a023c586827104dd10764ac8441152d09c604780f1118a232437b40918bea031c01382710e321e8405d8c2b0102014411d80911142229456980f10ded09c606380270e1e1dc43f18f4304e2309c20e8f5088df0f4c0ca8bb917c62f142fa820d01761d243b98f4317750f4e0e6819506aa0d2c1e98bb917c617d45dd8253018608ec09d8139030e008c09a846f13062a5c0ce8adf011e10d4597446f827604e40c38023026a1104219895912fe0674047896c87a704ec09c8dd5032a0d541a583eb18223494063856d04a630e404080511d8633140e287e484df1c3c03541cd84de06540e683d308de04ec09c8dd5030e121c0118047018e0d541a582530ae61c3438a87990e5a1f7c38183f50e96312402887c519aa160c3fd8ddb0916038a3a5c5f51d122cac11d8c3881c731246398c970f8a038c66a811b05b63af2381cd351d123462335c05100a630f46ed8c268ae7009c181806d187a014c3a58c2688df304c60e813b02723754608802d0a9206542fa857287a706541e985f5183a06541e985f504de065427084e5196a38ac0288c4a87a7121c0ca826f039a19ac1e9846f19590f4e1a18355044a04d41fa83d3154a2bdc047843517151a4623a83cc8cd7304c5fe854b005615ce60e83d30ada02fc2c48da90ae511be2378d348ae701b4029874b17f1121e2f6819504de073409c813b090e304c69a856d08de32b46ea8d19132e1f7c38a83031879121e22083d387ea06541aa834306960d44129830112fa3d442c18ebd0ff6376c24b8309038a0c84112898f04b625ca180c0c5018e2fc2137c1cd032a0d541a58bb917ae2f8c13783f51776094c061823b088225f2137cbe3032a17d40e68bd707ea2f8c1aa834b1776094c11d8b2a839b065409c813b039a09bc5dc8bd31baa2f142378be284df0654343826f18220f4c0138a8e84df065409c813b1baa09bc5fe802b1e82021460e426f84de04ec09c8dd5000e1c543ef80851969001e013800684df02ec237874d0e2a09ba0e6c1950d0e0732137cc1d060631220e6c549027204d40e6858b045e1f6c3ef8e990f421c541378bb9177e00c471a83c71b7e2f1422f8be7008e0b361668110839b15b4180870f03990c062b8813902763a643d0879b0bf616343ef871504de2ee45e38bbf1c6a06245e28047004509be01680071e7907365f18c1d005a001a0cacc07032a33ac0e6826f19be0c045e5802707da001c38787150f421f7c345848719c61c0c3bf4487827204ec6ea84871946008c2a581890b1615c465e4409830e06240f5430184de0d0c09a834b026e03741da817684df07340ca8ceb012604e409b826f02460b6c17e8301197a33ec3358573152619e40d8846500aa1f6c5e58e99081119ae67d8679027204ec3358023030e328c2a581b100ae30c2137c1cd027204ec13789810d22008c0c48cbc9303128409c84e109ca04ec671880118be120423188470045200609c813509c213940858ed702111a460ca8ceb0356024c0e6826f0cd6301c1aa8139068604d409d8dd50046089441f882f104e02240f6807d1021)))) (q (q (ReplayFast.packedGroup 6 0xf9405a806f01b231bc03a8cb1005e00c46908555006e0f9409a83fe81b300bc1fb8d3d07ea34c40188d2107ca289405ac051188901d60188d21005e0f9403a803d008e2f7c63783f507ee34c469e879b016a02ee3d28717000102d603a803d17be010c60c80c1188901d6017807507ee34f203ac02f00ea024e1fc8bde80eb00c46908549030e00bc1f28139026a04ec01683f5004634c40278a2518de01bc3878e99078e373c22f82cd1a9d00c61f7802f988a00bc0a680931a4200bc007807500622f7c0158027196230642b48ec080eb024c690802f00ea02fc2108c19018203ca03ac02f00be024c69080750842306404080bb19a200bc0278bdf01b21c340be80b481b300bc027806a80eb02ec66880931a4200bc027800f00ea2f7c06c8c190102037c6778237030702d471f40d98ab63b0406c856903d905f611f8d4a817701940174093805e019405d8cef19a200c45ef802d012600bc02783550696018c622824d192a08dc062806d12fa1c3406b80b50102306205dc02f017603ce02f8bde817700bc05d806519a102ee01780f3017605360318c9481e704dc06f81351b7102ee04980f31a62037c05d802f009e342c1708ed303b634f2079c13701be04d42ac40bb812600bc6588555005a013c0078139026a09cc698806f0e1e3a643d083c71d3a066422f8c6f055a0442049c02f001e0d2c1a8803117be0fac01683e91a7a34c42bd87e500c6334464a80931962155405d860503ca065c68583051a9e0b840a6866f0ce6167c6a985311d6902ee017800f0fca33446588063192a31140278355068633bc11380c5046e02ec60c80811dea02d43a240bb805e003c2944093805e018c64a800f0fca3344622804f03b633bc3b8803f846e0b846fe8c77035900c602f802f839e34f40178d2100620fac1f3876f17bd00c60be8c19039e34f4049802f1a4200fc62280810a9200c41db84e1085a0d541a1813501762f7c060857312be20641168047034e31bc4c280f701e20f1c0288e80817700fc0178d2109c205f42168c1906aa0d0c09a84e50bc200ec01e8d31090231bc116846315462e240478af4807f00bc690809302fa30640e78d3d06aa04e41a1813b188a02ec1f58bdf004611bc116803e8177024c0be8c19027204ec40d80c100fe2f7a01fcc45031233441aa81350696352c12b823f102a21a404488a2805f00fc5ef8093005e01fa01fcc45027604e4017802303123344049817d18320d541a580c11a96095c11f8814805f05f460c813b027237546588093039e34f409a803f00922f7c63780bb0796311401783ed04e634c2017c051018202040178183060620744af89950e1e03cc37b40bb809231bc01f8bdf06aa05f41a1813b027237541168cb1012630640e78d3d026a0d446a5856d188a03042b983ed1a6202ec2b28d4f05ae0af44ad896f011e261a05dc13b0272375465881cf1a7a0124637854b02fa306401780930176353c15e81990f421f6c28f844f0bda0f4e33f85868127024c0bec0d7039e34f409a8137084234842a48d4b07a6009401c804117be31bc1f58493078a36f42078d310146079c28f844f052605f2249c56d084234842a48e990fb63ae21e9c1cf1a7a352c2b684211a42152409c8135027602743f28023041233440c38c451962015c11f803707a5108602284210df5079e1aa8343026a04ec04f80a30086089a049c0df0125073e3fe81e70ab6348401681cf19de15e46378805196215542498cd103a6342c4bc8ef28927079c0e7857918de20146588cef00aa229424988a10f39124e2ad8d210aaa00b42498d3107f6311464a80c50fc5229602a870d11431e642128d4a900b04e409d8801830e010c0114579839e0d5409c8343026a0104294822703360422294c1350276027421a80a4839f156c690802d026a04dc06c81cf03b607946688cb11a1601542aa85290e8a1d343cc8d9300e2354c400828b0af231bc02086fb086205f2400c55b1a42155409a813b013a01046378579892615e469845298aaa04d409d87831de6082463780410139079e60c8093188a352c04081e717be030402881cf0a5233423fecbdf03cf0d541a18135027607840f3804d044e035401c809c8fcb04e409d818900ca008a3b9c555006e313c3c143d387a61e0a3b8c1df1a151d4602a806c88df04e409d846e8a5308fc2ba87fc816b061438e8799035e06b405a8529022e00323a5c51702b91d262a285888e330fac1f68d188e231d843cb4699826a04dc0be43db87b62eea2f8c2391be210921edcbcb009a01945e3823706960d541268bb900f20d0c34c83db04562f7c108896d0e222b7c2f88be28e2316642268ae115ba1b5c57143db8d3217fc02683db0e221a642ab857b179601340328bc7046e018c5e0834b06aa09345dc808100f2013c1a1859f0e322f3c0ef8695064a08945f582ed15a91c6611b8bc105c23a32388c6990aae15ec5e5804d00ca2f1c11b806317822ee4027800f041208345e281df03522f3c15682e1035a1d5c1fb85ff0492167c33783188d3301345e58065178e2ee40408079009e3b745ed407d826a04dc0bc407980f201ec03e80c3018a2ee203ec07d17e109ce09a81370ab109c609c8135005209c46e08bf280fb01ec03c80c7177501ee02f804c80f301346038c310182017c5e5404d809a) (q (ReplayFast.packedGroup 6 0xc24753404f801617841ed80d704e501160078039009900fe06a80748067173c04f400b80661f94095804d008a00bc005834b06aa09347a880630af6046c1f2855706a217fc071859f007e331463e8cd507d23324349869f061e336c66082e50d922c6201fc00b008a046c01987e5025601e40268063005e0d2c1aa824d01c603cc2ab857b07ca17fc2cf8183009e019c0d3803f03be0cb46ca83cf01fa14ba01fc03f07d20654692403f991a00fc68141a786860d2c34f83b5026a04dc0e64183985a0654624412b805e00cc0bb411b808a00cc017800b06aa04e41a5813b0bfe03cc3f283f7049a3d444608b2b0046013c031817706960d541268f51117e230c03c806d0e1e1c343cc871d0bee13842728c1d19aa312c3898c9681e700ac01681350276038c09581a71955038e20082fe808b00cc017804501c6339c1f4819719c5038e61880330fca32f402a800b005e33cc079823f0eaa1c7c07180791d9e301a071c7e50af6019c09a813b084e1014052869f044607a2022cc3100661f9465e8055008a301c7458cf2808b00cc3f28cbd00aa00bc0d6806f0e1a1e640798cf28067002c017800f009a0114020803319c6038c1f48ce70af60f0a071c00f009a01040198c5f0086328c0228ce3004a002c07181d319be3ba408d8ce700a60fec640411b823636dc3a640338016019c017803303560362019c00b001e01340218041008a0d541a1834b09c20d44272803301c60fdc1298ea703a60b3c1808481039e060c655831b19fd073e007804d0082309417e8c730476035c4be41839bba060c0628c3c830734646568d030aaa1d1a08dc5551de503c64a080f71271038e0058067005e03662bd800f009a010c2ab813909ca04dc2ff83f70e0a167c0f48695064a1a7c091849e8067002c2bd800f009a010c033802f00660fa406c8cc9080a1a7c0f440d987d2002c007804d008601041aa834306960d441298ea703a60b3c1808c3d195a31a469a8d0304760adc4fa4033801e01340228cc5001e0134021804519560104633800b07ca15ec012802f0aae0d541a581d30bfe094c67f859f18723a9c15b866f1bfa0b6c239400b805e0d5409a834b01b200cc1f287810306038c1f58719084e002c00780250082010c6338cab1a4a094c2a585f518720144062823b083a01ac0ca870f0e1a33143d0872d0b061fec75381991bb6122c16d80f102363222005c02f026a04ec3f280a5198a08241118571187232ac3d7802b1cda002a071c03301b200bc1f2878103063474071817781ae01d2071c3e91a5a00b41f283550696003c02082cd18d63504620825300a201ac0ca870d199a1cb42c187fb1d4e376c24582db1b663242019c03303ca333402a80d919d6038c68e802d005e04d409d8271001e073c0bb8c4100da32bc387870d04463a643cc80a51b96103c2c742718066036409c813b04e22004657427184e2079601980d919d6038c68e81370fca01040218c6b195e1554166874703ca341c0298274859b031462041e58066036467580e31a3a1f940218caf0aaa0104635802d005e04d403687730e8e1c3c1048d071d321e841e283c70aa23a740cc840f08be351469682ad0146157c34e86430a7611042ed417781c634742aa802d005e04d409d81cf00da1dcc38782091d323c1c05240e3805e04d409d80450856029437d8209044632bc07187e51999038e01580bf00aa01b4387870d0f421e643c185210f5e3102019c0d900ce00bc0198025005a00ac01487e502fa0792019c0d901c605dc3f280450082010c6718d250bea00cc0628c3882ef0364071802f02fa331402a8ce3187203140bb806c82fb158477e417799c63d440be40e381b200bc09a813b077a038c0bb800f009e109c03a80a5017e0824111806d0ee6328c2dd817c82ef038c2a483bd01b2019c0bb8cbd00aa0b3402181ec859b00bc2138139026a04ec03a8023014a02fc0c382090ee6328a0bbcf5102ee01440be80c500d905f638687150f321f7c6da817c82ef30b416680550fad038e06c87e50086038c05f806706aa04d41a5813704a63a9c0f9832102ed0bf662f80c51849038e06c87e5008237cc0718c5f1d1231ca071c0d90a9237cc000870f0e1a3a643d087990e5a0f1c3cd87e500861524020806706aa04d41a582531d4e07cc17e80e31946339c0cc83f501ee26ca071c5830cd601941de8e890e06038c1fa848b0ff50b3627084e5189500ce09b8cab18ce152c692856d0b121f6c3ef87a10e2a00cc3f183c884e3019c2e441e59956319c2b1822303520b1c0f841cf817e01d20d6c135027606b20d3c223034d06b6012802d0056338c651842b044602920d3c42701490366026806700ca03640f6419787de0bfa0c1cceb07d6338a079c575084a3d340d740d9809a0194031804f001e01e4033802f03e2053406c8cf319c632f46188ceb180e0fac74540d981e603646248c41185a3b2c61c40d981b21c3438a87990fbe05f43e28dcd1a8105f66668cd51d1233120a6c3ef016903ce01783e5016a04ac0a680f307d6331464487c50eb21c543f140f3829a04ac60a8c91199a1a44079414d98820fac61c40f38102060a06cc06d060609c205ac41f0495024e37f862080eb109c37d40378c02155c2ed4031827204ec29e8022805f00bc04980311a4201d46588037005e) (ReplayFast.packedGroup 6 0xde40e084cf0d8215542d48a0305bf10741b3808904ba07dc16f858188e60862290c1ab060d04fe4dd80bf0302280c1b681c10e320e6c1da82590a420a9416882d3031e03bc20e8367011207dc460813e8a430db4501871907360ed412c81c114fa04bc356836b083a02240fb83fb0e5e1cd43b08215031e0b4414e84050f0907062f08521038218c41b687fd0ab70e6c3b945218e9e0a5c38c839b1d75107611489ea880b0e2c1c98b628383230c2c0863d0c620db411488bf03821ebc16e80af04ba10145cf84f50fe11016214873d0e62088c2ad86d517390b7655a8ab10daa2aca0e0c5550ee622fc12e81c1156a2a342908aab0852023472441c1872e02fc05188bf03ee09740978367011223140e082df0e5e1d9c120815915962af435782dd0f090566734815908522d8a16fc367044610720e0c12f117e02bc2028acb157a16ec357864b0e5e1e1414b82dd05be35fc6c481c11af11606461863b0c5618f43188b31166e2cec3cd8a9504461cbc7348ab916760e5428b815b0e6a1eb4044836d045202fc2aa80a30b021dce14b83b48b032cec59b8349072e2c5c3258773118a0b8414b8d7f0b023622462c3ad1b011dce2aa8b2d119e096446285a90ee5231620b83bf08722ca2461c63104522c044618aff0daa2c0a461c22915220db405f8555014608a41b6855515f2022c56e8ab7072202bc3188b010c562c0c28b84290e821d0c392880f052e0ed41cb8aeb0c961b2c46182390199230e5818b0115d6192c0458d6d1ad216062c08664918311cc10a47038e721c0a45fc39107262b2a40cc76d04811a7e09787368aaf07dc39b42298d3e22fc17a869f045218c446088190af2155a40cc579175908a611488c116ea1a7c318881916ed230634f815d117f08a42f048a58c9a228622981cd8a2a073240ec1fd04ee089a40dc2f50301206636a8b7a902b0e641da422986ea0a2c19380bf076a066c193828b06ea0d1c1a4839b0451201e2e688059dda0ed2400c39904f20ed23feca7f0ff729e43fac6d514f51f9631882f502f11f8e1cd83b48faf2d8c5ae86d516bd1f1636a8b368f5f2b2c56387a58daa2b223d0c5cd0c0d1e6e36a8b348f07022c0a047738c0e169c3b8c57b0a811dbe1d0866a8e8f0dac095469f8d621a7c1d587468e932cec3668b368e8f1a7c3a3839b06920d1c1ba80bf0e9111662be81f2854f116432c8627054d1d362e085a70a811d260cd82288e8f0eb434f472d8b021aa238cc0bf02f1018603081e48d3f181451e869f0e2f29f4389c3290e2329ec382c6cd14fd1c0e40386bc806700cc112469f8c0a28f434f837507691bfe08c8a6e8df71b345bb46b18c0a28f234fc28b051e1b1234ac3070c8e1b2a123c0af08521794123874084530b3c1148e748d27360c6b280c11bb11a460f981eb00ba367a335c0bf02fd197e13e81fd0c41196e0bf86218742094a305c0970449181653e86018da629fa2f0c0bf030117563b08740848b179412245c986f215522ddcab704462b022c7c5cd032915e636c86dd174d15ce36c8baa8acb18c417a417d89e605f226ac2710e223c820aec5cd1e29056673480af02b213540ae455b95fe088c5cd45578dde2ea22aac5cb022515462ce86aa8a970efc20b45318b32181a294c347059d05660988e690ece05643c244298a2e10a2123c76b048d026e04d8b348a432a340578a9488df11bc57544e58b320a3c0cd81ea89270a743c244918722057204cc1030131121e79084738ec21cd2237c3fb153910ae215873c88c70ddc6d0409b815e2b1a020c04101351176537811913a10a9e15386148127024c16242e7923a15020acc24105ce0562215c73107f503ce08a81ab01e510a6057815c884304640ac441d955e04ac5c64405966e02bc56443db8b720f6a200c6e517590ffe08c851502b50fee27d8f2887ef196c32f854087b7023410c43cf80ce03421e5c3911ca10f262b88748820f18dc08343c384fa073a0d6c50d035901ee2a3807a874f00a43f1435186ea3c1218dc3ed1dc90c0e02a8f02826712c452540e582660392180c6b10c150bfe1b382aa832b0de40ca418386d6060a17ec3e91b9d0b1601a855081b7012406d411b8ac6046a074c2c501d10bde1b98f1e85eb142c792406580ca1fea166c04b1b610aae27c8f3a84eb13e422e8f3a820b04140aa4107854a041c2434273836636ba138c35f04ce0ea2111c4f51e5104ae27c812a83cb0e840b041cf836e1fba090c1211d890736248815a819f057471c80ce835f09ac3f841ad894639ca0d3c39d1ca9065631886c0830713ec0a2417d819a1c843918e690f523b8c0ae41778baa044a09dc51902fd04ae04581448237010c11181a881fb10a427340f385ee0cd417a40e981d20aaa071c0551b6903662808eea81ab125c333407b8ade19c42c5404f83ae0b4a022c7f5035d00fe17081b08063107c2eb400b86aa0d2c129800b007e00bc01880450bfe074c5dd8bcb17c608ec1d340458062002c01f804f17ae2f2c1ed802f17b62f8c2fa856d0fca05f40208bd3177e0f9c7384031808a002c01f8bbb009e2f5c0178bc700ae2f1c1ed8427179605f45e98be300f62f6c1fb803080f715241f387d6806304e409d85570af617fc06c80310046175c0c383ce808b00fc00583db005e003c0bb403f80f6011401f802e80eb))) (q (q (ReplayFast.packedGroup 6 0x4bc1cc827f0c7614241da83110fae079414f811505de1cbc35fc12b14b10bbe3bc878505de07d40d5824c8d2b09ac53c460f84fe142451545d186e6044c2e885c30a0e1b0c1cc86b3026e39ec09b860f0a8206dc13f82508c770e6413f860d865a0ed22adc3730d85148e28381130d86170c2e88ede8a130e5c190c321076906be1c881ae8447088c38c42b18c5e1afa111c2230bc1085615b82b10a46085219cc361067111ce07b8a64855f3c6423982aa844727ac06483730736003405f82230aaa142405182af15362a5455a829706c209740fb86af07260ed4602832d06422a74300829f1b121be42d48eb70d82140c1e7c60d1e561992157c0bf01920dcc111855501460abc1e78a03001a2864284825d03ee30241b3812f06420ba45158a5909970a7c39b82aa879f0ecc157c0c906e6156c111c9bb01920abc1748223079e0cb43fe446f969210165a686d516950f3e1b987e285d3101458b838f1675088e17483b304450ba612c8373001a2d245a68b0f168217941e781f701120d9c097821905d21d8c26587091e51088e5018259044629fa157c0c906e60e6c19083b5055e29fc1c98a02855f0964190808906ce04bc1b9839b001a0abc5a48b4d161e179435781f7079e086437c875d0ec60a7440487670e12090c79481ab09961a521e7c5a90b66044c5a142af94fe0c8450182238d5e02241b3812f06e6003405f81f7055e088c79484e90d8629e453286d50c5e29ea157c3730e5e1cd43c28761055e086410a85a90566044c75b80a30a0604346b94273834e0d3c13940c98e3217840648a7c857f1cbc39987850eee0afa105c20b0f090ce639787350f0a1d8415740c9822e032437d83cf067226ea1e7c39b08dd0ce64f583fb0e6a1d84392808906d21bec3a782970b320f3c50142af86720abc10a43cf84ba07dc1e7821488df09fc1da8341034d03264f587af001a0da40648b0f153609740fb808907f61cd43b087c707b62d242198b42819303243d7863b06d22c5c54e846f04ba07dc04487350ec21f1c10c8b5d0b521c0e2cc82970c0d18ee4dd829f0f5e1c0c50140c994560a7c3d780c9080a07dc31d83690d5a04bc39b83fa902b1de43c281f503ca045412681ab05dd0f3e0c783cf03e51ebe13f86fb07360ed41a086208f3729ec18a8a2a8df70034196879b0df60cb419089eb019210140fb863b06d21ab409783fb0e5e1e1414f8a7f0d9a2d7a37dc27f065a0c844f5800d0df61e6e5a686cd16951bee31d8a7f07f61cbc09783690d5a1b345af86fb053e1dbe3c281f50c411d2e07b8f1c8a2b0d8c27a80f702850ffe1c683fe85e7046428a82f31e16056a3a2c00d14311c5e14388148e0707dc1b483fb07161ab434f465b83ee27aa319ce850581126e319854086d713ec1b5870303050b5e00f8015013d072e6e982fe80c31b7453f404f809e0b5a006c00d00c2072c32d80bf02fe04d435982f50a16133c24d471387ae113a362c35f0431196e2f081cb8396196c19487fc8cb700341cc806106f23a4a31ac2d3008e0b42313c017001e028224dc1e509ce126c07644238a2e0e540ad4229872a1d2a0e5c00d073201841bc8287037f0c9c1da409983ea072a030c09900c2003414186c48207021c0814099801a0184143874e80c302640e0832b00c1040e077815481ff06ac12840998e2e018603087130d890186030834f0e26003405f865a80c31c4c0e0876f0e261d14335809906ee0b440c382d301fe040c0068f3304a20184011411f91ee1b4c49140998e8a00341bb876f026a047c114879b0c4e18d41bb85410b22181c2ef8427084602640aa80ff1e6609440df80228edf1c4c3b7800c8f37062c0c4824e8ee7390471882131b011dae2b185d88e9306dc1284745817e1c4c0c0471d8ca61b2a08fc6b71ba1047608f811d00451c4e006871186da205237dcbad071e2d7a31dcab30d9a2ad2300cab3153a192c55a457386f23c4222dc5091522022c57c41c1838215ca006c45b001a118e51e8a7b0db229fa22dc4630aca116a006c327001914260448daa813314241bb80988b77059451e4573975e15cc5bc41c183821b4c37d446394fa116c23181650c0228f2231ca7d001a02fc389817e88b7003405f83270301107622d84e682fb16cc0be44018b3a01fa0bec08d02f90f0631b846281931d2459c400d94fe00341e080c905ea18c436c8a7a878329fc06482df8da629f2064c0c9147909160318128838310045bd40e5833210a2064c0c901ca003417a86310ff90326006837702ca280c0728f15045215544e8816513d622fc2d480af03ee097453f8a590852023439e87410ebe1c943b58217019209040c7806703560a5c0f441af815e091421440e581ca1d3a0ccc7430675039620e800d02ca066453e8a0314fe27441b481f7117e10a439e875f07b603920ccc25d140504fe0f581f300ba3af208bc71114f903962198a58801b00344dd40bd84321be43b184d901071e4420c402b876a0e6c0bc400d801a04fc1bc81c1099e1b0436185a90a0e0b7a006c22915ba16ec59a826b01120d9c46888cd027e0de40e082ad099e1b043618b310b5213a42838223165a1cbc39a87250ec21eb40d7841901a2105c10c821709ae020c028802b07820ce40c782d505a203bc1528b1703321d1438e800d017a045c07245bb827e) (ReplayFast.packedGroup 6 0xccc3a78a1914fe05a40b78373076a0e6453c89d1067205dc50182150daa28ac14f85170d5e0dcc1da83810bca26ec53d8a5906c603cc27c810d039e050c3978e6910121e14114815b0d9608cc1728e10867328ac50189eb0193179428b8131053e0e3c357825f019e07dc406873d0191090e198850906e61d3a064c7690d9603241214333801e253a198c00f052a253a190c29f019d0bee1ad82fb04990bce1b8832085df117451542e98ace190216ec5670c8906760ce860a8553174c31686c084ab0e341794215825e04c45464147825e0ce410a8146820b14141bd80970209091e1c782dc83a70e4c21441cf88e626ea0acc661024904fe1b98117872e074a07fc29f055503ae1b980f2801f003c53f40d987422052064c2ed02b5026e09a80d8801f003c36e8a788107141477540778afe184a007c077147a003450c80c906e20a5c284800f02ca026c2aa82f51e2a157c2d485cd01061c5c18886b3026a0e6473d85bf13a204c40818a2b053e29fc53d89eb0d5e192c1b080eb0dea07d41ad86110a8206dc12a40eb8ef603fc1784083801a2864041813f022e0a7c357813105d203ac50189eb019e1cf208bc2e916062cec08b8b98827f0ba45758b1716aa045e0fb825d06c202340ac855281070ba45658ab9157a2afc55b86af053e02340fb825d06c2086437c876309b213440414103871a0e545b1409b81360322067c1f706c21bd204dc117001f0dc414b8509001a02fc31d832d0b32003c2aa850b05ea3c542e680cf02aa09bc0f981eb0d2200ec02e809a819f166408d862703e61a4401c809b8d520066205807e801f29fc0078297065a166420483710c1a0d24284863b001a026c35186ab0d22067c303811b0032055428284390986197432c874c8033003c05f8371052e142431d8599065a026c35186ab0d22067432386af02ca0ba400689d10a2e03ac39e873f0e861df440786cb0206006408780cf1431040e6cf81f1081637b2067c4b9019e019c0f881ab14560a7c37f82f8819f28ac0e7829f02621bd450180af046a033a04dc00f052e0cb42cc837102ca142431d800d0c2e181c2d485cf13a203ac39e87751006026c29b813f0236040c0aa84e9143229f40bec3650d79040e0c7861702f9026e05f800d06e20a5c284863b065a166430683490c2e16a42e7809b0c8a1414081818f023605540bec0ef143205f416181cf86ca29f20bec331053e2d8478b8b54820708940f981eb0d22025c02e82a90d51003e14b832d06e2142431d8599001a040c351860702fa1a440d4800f007a367c0f8417d8a5a158c09f410386e20a5c284863b065a1664006809b0e0610cc2ef853b0a6a191409f8505023609bc0aa40eb85d210a4501409b8a5a159c09f40778e9e16ec33580c91e2a0bd430b837f0a161acc03b828b0b8a142404d80eb0516157c09a839903fa39ec1ad8611039e1502075c00d08de29fc3cd87d7053e0ba453c87c50f4a02bc0d7842906661cf43a087750e4a0b0408182ee813703241bf80770516142431d8a7914fe0ba44e88517140609942f28429048e026c3a1880f0d960b8c515409b865a280c2f28e4280ef1ff41bf863b00ee29fc04d8a030a46274204dc00d16922d7414f809a80ef0dfc079832d0c763c5417a855f0a1604d4006839703a609640758b0317522cec5658b9f117e02bc0be8077173103ae1bf839703a60964359813505ea03cc196863b1e2a16a42af850b01d6176c2d2835b053a026c24a800d15d22aec2e88b0e89bb12f4741449594061abc45f84dd092a148e32d81ae892b2adc24a8ac089bb2be42e88abe892b0d840fb84f3011a02f204dc6af001a2bfc59a809b16922b1c1b081f7117e08a4098819881d7157c00680778b861acc73d80f307ee148c2c981b90d520c2c26e80eb092a0494261800f00ee3c8c0f745bb8b7603222e8c1f7035d02461be80908a270df41ad44dd864a0c1a260c19f03d50aae1b182ab0a29116e1c58ecc88030d8c28a8e850e950cd620081e88553130403f409f8d6a0aa41ad401d803a004c04f42ef84ca03320d7c265035d0b76289871c8193032438c417786fa05da111ce770a29032606485e083cb047c49041d386460ed2079c5030bb903263a289bb01920dbc14581d3073603cc306879b14fe0a2c1b781e504460cb43fd85cd1d6e1b04281861706c628ac52c8a65053e04ac155c0f70c65088e1b7817683cb0e6c75141d381920dbc145850881e70324145836f07360ed41968116819327ac2f08223073203241b9800d017e074c54d827f0c7614240bc8361076a2a74188829f05ba155455a860108b6028c357838f03ca0c4412880f317de07440628bb683cb2a7455a838f0d5e180454d829f180a03ce31080f303ea1e1a0e9c0bf02f20d9c06483730446003417782870e2e155418882ab06e61c5c2aa828707321acc09b8e7b06ce1afc39987770ba20cd418881e50c4209441a781b703a6181c798843909ba185c31484730581137636184dd1c7a18522e8c5d10d5e29fa2e8c37306ce155435f872f050e04bc31081f50f0a0a7c30742ab96862d3431d850905562d2c5a0872f0c961de4079c1e501e60942202c5030d850bbe34a80c904460dcc00682ef169218ec20242ef817e032411185d101460dcc13f80891812142431d83670fae0bbc1c78a7e85df)) (q (ReplayFast.packedGroup 6 0x92416c83e318fe334c17285ef14590f8e12482d90cf615bc02c805500e61d643cc87150fb20c3431c82ad07c60ff469143e385b20b3410f8c1b004e01ac0608c46849319ec2b780590bda0a3c124858d0b0e0fac292854506320b8c03987570f821b2432a4319998e053466942498cf61f643ee87df0f32092438a807318fe014c172831907fa0ab41668cc6804b00fc0ee805919ae009464c42d98d6e1acc1f1402580aa01c43cc87d90eb21c5433d856f0c720ab416c87cf00de001c6e38543004a06a4110821f18350b6602a80710eb21c541fe83e507da34dc693846d01b611d463a82d91aad01660ed803517ba2f245e180590807100c5f240599b761e643ec87570f820164171867b0ae200d43f9858707ca14942a485470cae2f545f4848d08da11d45ec44038d6e1acc2f685ef17c20f8e110876a807f07740ed8353069a0c1401a86b5007e2f745e48bc317da15c46f2857f0f321d2c33686650fb22f5424b81c78cde1dfc5ec403f8d6e1ad41ac84df030e00fc6678c7f19ba014c2bf80770e9619b42b38cc7092e33641fe8ccb08061c3a01fc055007e15ac2bf8d49193a37943ac87990e2a1f641fe8d2b07c60f941f6846d1a7611dc23a81c687fb0fac75f403f80aa1adc35a81870e9615042a1856707fa101c01f866d092e118201fcc9d1aba1a1401f44618ae2015435a84e3093e1994337803f0b16322c64d8c8f08061f6a203c3fd0d6a352468f8d470cda00b403784970e1e34bc201ce9905f90ff635a83fd1a92347c33683e9092e34ba1fec6b507da0fac6958d1b092e19b21f1c00700de3b4461180291aba087c1378c78861b15142f7858683bb00d40f8857b03b9078617186b30cee2d4c5b386d316d107760c3803503e2157435b86b50a8107663378ec6838f31e416c8d5c81b715a406d40dd8d1219d468b40858bf6017e5828b3d04b62df201ac03500be0f9406e403583c2071c0ec80350dfe33b202dc4251a8500d601a879903ba07640e3840300b602142b88df518523bc461b408580b6071c63f81dd19860d4c1a6830503b200d420180850fba1efc3fb835709c60c342bf8cdd049e335c17283e31996127c76a43e387fa2c4c11d8c2e861b118402f86b70d6a061c3a58541198e159c66c8685061a337417286090cae122c24683e307fa332a186c6b50cda0c34245840688c31adc35a81870ad615bc3a5854119ba331c2b3866d0cca0c3466c848b0cde101e665846109650fe62bf849d0cd9016e01e83f900b5100e3cc8cbf19c2100c67e807100ae30ca201c79919c2379464183f91c7900d60ee81d9038e0784359879d0fb21d146768cbf19c215c47688cf90ace1d3467e840319d2101c3478ce51d36152422f83c708f200d463044038ae2363c3458ce51b8e100c678474d8ae219ec2c58dc70a9233c42018ce48e8b071c0ee87d9010a1d123a5c6b70d6a061c2b485408e8b07840e386ff999e07740ec86b706ae0d641a684df09c6061c37f8d1f0e8a352403b830d0ace34bc23f8d4708c20fe41268c43046e2c9a3a2c1e1038e07640ee8d09069a0d4c3238307199e0b8c1ab834d049e350c38cc23913ed1bfe6678d090d6e0d5c1ac834d09be0d4c0c3856907e601dc6a4830705c6093c6a182391625021601e86b70d6a0d6426f81870e3215a403b85410ad61bfc7268ed1010a1a2c33d8d3b080e3572042c085032e353237fcd170dfe01ec68284071a251c6638c8d010e3b3a2468747198d6e1ad41ac84df030e1c6403b85410ad61c746938d2b0cf6021238ec5491d12162c33d8d5a8e33158c2b387190ae2334c66c85f910151c667268ed11aa11bfe68b84650a8a100c68646fb8a92151c69446bf8f621ce417f46bd86521c5a34ac5710b15024e15d8092808b15c4022469386f213fc788454d805a15341e3405b80b63bba330c0271cf9088e11183a88cb70a141da45bb86da16ec1da463394b627b404789bc8c53299c53c84ad149d189e1b788048c4b0d241da46159d2e146a309c3730d81184627e84b71cd5174631885d08ac30dcc2aa455389e2154c2b0861112ce184c2e586ed12c9184e2b084f10c2625741b981130aa5184e27886110de2259a308c4f109d6258c2b080eb12ba1b7c4b5414386c6050a2bcc2930f41139627c878288430cac27243778dbe15e2154c37d05510d561c68420820f0ddc083434386aa002c2d48343045509d61b382748c1f0e3c588409f8272027a2efc4990bbd182e1c4838507062c62258c4b11bf105161b381448c0311d41694491815e12422efc06307c517762c1854081871a4c0618d63018e35aa100c54104021d32061c0c3018a357a2e8c3790d8d173e12e8af28b770d1c19e82d08a77061c29d456189de13c44b4455389e213b44b0453b8316089a29bc4ed09d62daa29ac5a90015148e51c84a3147513a653584a314e9136627884ed09d62aa223dc18708f512560c3849489a314cc29e85de893713bc27884ed155912560c481e888e715841e6446f8e76056a22ec45d095612bc531445d94e6128c53444298a6e14b431f441b89de13b42758b90867327bc25589e8826704cc53984a914a10cce28a83319ba60ffa15fc62509350ac628182b0855f023c2d982ae848704bc07b82bf0a2908ce2af85da842b140c20d86c2839f29fc0e78a79065a1fd20e7c3310486) (ReplayFast.packedGroup 6 0x19bc5ee805507d234bc34b869d1a92351c17685770c123ab43ab87c10caa1b246a1404f8656077c01a8bdd00aa075c6768045007e347c016805700d9004e01283250656077c667803517ba075c676803f1a3e00b4027801300b201143a84059806a2f7402a80578e1a1e6402d401387d234bc24c8ddb048a14b400981a8809f00d401281d703be2f74667805519da08246a180450bee17c2022c0c5188500fe16680278ad2009c77e8c16804f0d5c1a28087029a08aa012c035069a0d4c012803f008a015c02781f1199e01643378071060e3524031804b004e03040498c6c804f352403987590e2a087c60b802700de11b435484750d4501be1f28d9880c701c46a482e309be347c031828f0442087c13b8d3f085a305c2088b151a862d642f28b5680c700b40318d4900e61d6438a866f00aa1ad435980c118da1f0c049806f1a8e004c0d081a507d2191469784b902510306073826f0d4e126412240938f8618e46a382ad1e4501c6038818709be1adc1ac807680e314b42b18567034a15a40d18d3f1a3e351c02a86b51c7a12741f2866d05b601c475685751a8501c63a98e99058a1534636845f1b4d01660278057008a00fc01286b70d6a061c02c874b1a3e0edc2a085430ac6159c0cf8d3f1a8e01c424e866280e3333c0c2834d0d660d4c1838d490aee0b8c03986730c121d6c5b38aed0b5614aa02cc57f008a013c667803503e200fc1a68353060e35241718059052e078202cc6770d662d945b486cf16cd013e0c3804e80af011401a818717ba013e2ae86b70d6a1dc2022c03f004a00d42c281f1008a013c5e48bd500b2015c5de4059806a15c435a80590fb21e640388ead17da0b6c1fc4059806a15242b88d8f17b2126402c8bed0cf6100c2c340598d6a15fc71e866307ca19bc2c5404f83b6011401a858503e200fc012818700b2331c02a8571012601cc3cc87d91a4e0c340278d2281271ad469580c1093a15fc71e85430cda0f9416d81b080b3076c2a483eb00b23a643ed858b0d2a15b466b4059804a00fc0ed80dd03ba0fac2a48dd708be016438a87df0b161a542938cd90492024c62e4059807e076c06e83eb00b2036c66c82c518b901662a4802d07d6375c22f8025007e076c06e81dd030e011c073824900aa01640d882db021e068c35b835909be091403b84991a75092607380470d6e0d6426f818719ba01dc0d1810e83bb0fac2a4834d06a6191c2b783070b161f6c3ec8e990f3201cc66c806305fa0b146658c5d0932364206ec3eb0a9200b406e856f0b161f643ef87990e2a01cc0378051185d03762b383eb0a921adc35a835909be061c2a080770ad6162c3ef871501b9076e344803e81bb337406dc05507f9030635b835909be01dc695406b8d161a1469c40458ad200d42c2803f0d6e0d641a684df06a6061c0228bc900ee0c1c5f6867b05c62f942b4818709be1adc1ac807717da1b245b486a30d5211d41f8846c809f180c16c4045808a00fc01a858503e203042b486b706b2137c0c38077009e053466980031a6601541f687f2809f15a40c384df0d6e0d6403b834506a6036c1f8846d08ea013c166822119a601ac0014045807e00d42c281f1018215a435b8359068a0d3426f8353030e01dc183804501b60fc42368475009e0b34147828b01ba1a8c5a78b7d06262d92022c74b0ad2061c26f86b706b201dc2a2856b008a19ec0ed858719961f7c1f68715000e3bf460140458a8a33746ad8d3b00aa0fb4022823f18a1076e33d87e100e503062f682d90ad21adc1ac84df030e01dc0608d5b0bde000a060c0c11a9a335c2a280550f9e0f941f6846d1a6e036c23a8c750f86355a060c569077a17bc18c80731dfa0fbc3ac8c1b08da1c5401380591a66036c23a806b98e21f0c6a8405987da366201fc025006a061c5e88cc300aa076c680874b007e15ec68b81f11a12343c035874b1a1e15ec68480590e96343c2bd8d090ad607741f283ed08da34140a684751a1a030468941dd8e9615ac35985890b1a151c3378d13085211d43438d0483b71adc35a818703b634242ae877083b7330c0c38025006a2f4402a803f1a2e15dc2c283eb03e2343c02c899700d717b42f782d91a1901663ec8799060630da01fc6b70d6a0d6426f8e3d093a15fc03b83e50cda198c2a1859705b619bc0d88d08804b00d40ee81db004a2f446618d0900aa15c401f8d17049201ac68083e3132e17b416c80591a19101e02a83e38fbe1c541fe424987d63404035c57f0e9500fe01a802517a2330c02a8c8703ba076c684834506a636ec3ac87990e2a1f6401f806b07ca0fb41f58d051a02036c166860108d901ae03d8d1304de3a84632403f83ba076c0128d091986321c6dd87990fb21d4c74c8571006a2f44110821f1a1a303c01f8d0100d60f941f6846d1a0a11d46898d0f018319c4186406b8a8a330c6438dbb0f321f642b8858900b317bc687403f804e15142de402583ba076c01f8059004a333c02a80730ea61d6438a83e31a3e0edc016806b080e0ab406082490aee061479181a91a8e150c2b186091a7e1e8c2d18d428183010c0608c16880f19dc31c43e383b6333c03987590e2a1ad4359856904920b3415686390cde19cc33e8d471a5e11d431f424983b6333c02a821f182e009c03580c18182310a012c1dd007e0d4c1a68305004a))))) (q (q (q (ReplayFast.packedGroup 6 0x1942c18357069a0d4c5ea8d1f07da346c003c2530bbe125c03a4001807e004c00281c5038607240c38583004e158c2b3819f03460004012802d017e011402580c7018a313400386850b1a1f6c3ef8e990e2a0b140278c550fd22fea027c05307f9012e6708cf919061a1402983e30b1900960168025008b01140258cf0808b03142fc8c46805b01146764025805a00940628ddb189a30dc342858d0fb63a6417e8c3e804b338467c86851bb61634674879f0fb500060c38005004e159c2b18013038a070c0e4800119da338467c8cf1004a012e2f78cf48003061c00280270ace158c2c1803f002607140e4804b009e0154000404f800a07240e28013030e009c2b18567007e160c025819f0a8600b43598d471a7e324c029806d0e1e3a641e282fd081e34bc1fa803080030004003cc8700a6001c38e4001804a000438a87df1d12355a025cddb009e012c02ac5f90bea3532027c02d1a8e34bc05d8dbe809700b40258d131a0a1a0c05c8dbe8097000438a87df00d6163201fc03f002600140e281c30392061c6808d1f19ca009c2b185671a4634a42fc86850b1a1f7c38a8001018a30ea01fc005030e15a4013403194a6291c2dc89e2804f1adc35a85dc804b1a146f9858c802700140e281c3039200d435b86b5030e2f745e88bcd0b0615042b1856717c22fa42fc86850b1a1f643f38be5179a2f745f085f90ada168c2f58bbc800f00b43ef871500da031461b4005806a00940eb8005000e32fc5e48013198e0fac01f8ccb00ae33640138cdd00f61f6c3ef8e990e2a013c22f8030804f1ad434b8026807f0fac35b835909be061c01f8cdd00ee158c2b38cd319b217e417e8683017100fe1f58549005a1ad4359856f0cf2119411787db18ba3a64163804f1b7e117c16e8cd8806300b41628c5d008e0b1c086810f01ce31fc029814900da031c6014013800e00940eb8cbf000a077c35b835706b20d141a684df030e15a403b8cdd049e335c2fa814d1dfa08ac16682c906560c9c66c86070ce2017a003c035000a001c01281d7179a004c3ec87991bea2ef2009c035004a001c00280130cde00c433f8be880631ad4359803e8027001c01a801317aa15a400285710d6e1acc0258dc70b1a2f842f680308097001c01a801317aa00940eb8bcd000a15c41f280550b0e151402540558bf2012e05a8be0802700d401281d7000e2f3400285710a92004c5f4867f0b0e17d45f240278afe125c3314013800e00142b88025006a1ad435982c905d2015c0e34007800e1e643ec87590e2a1d4c74c8005004a075c0138013009601546728ce905fa33e202ac6fb00aa01641fe8d290d06346a02cc5710d2a161c1f685f51a6d012e35a86b30592159c32282e908be19bc027804b19c9013e2a483eb1bad012e68d83ed0fa9004e35a86b30026151402d82c905d2013c33785fb0b1a0f941f680b51a65004e2b886b50d66004c16482e903b2013a009c14d07de15a41ab834509be138c23687ff090608ac0094027800e1e643ec80050ae200940ef81d7030e015c013804b0ad2016c03780590e360cac193807300c617e42c385f906ae0d341278607010208e459f86d91641018e35b835706b20d3426f8d5100ee093c6a68607000617d411c86711679009e0128057000e1e643ec87531d3200142b881d707ea1bec01383eb1bae162c22f866f0fd5009e37d8ce51a52349c2fa83d2800f0154002802503be075c00383ed07d6009c02b80710342068c195819b064e02140318ce4810b016c02a80e30462061c38d8073084a020635b835909be355c3038077010a19c46ad40738ae2061435b835909be33e4678807719fa33d430386090ce217bc18685a3124e1f42038c07100de3392038c4251a4e01be166805980960d5c1a2805880b715142a3814d1aa1015e35a86b305921a74174402799d2109469b4007800a0094003806f005a009a003c02503ae0014003805700b6101c037c055004a075c002800700ae018e2128d2680b71bec02a84250ae216242c58d571a4e00b4071826504c61d443878e991bae1acc30e86190daa2e1c1938b5080af15c402a8ead05b6038c0c28ce5005a15240138cf900ae162c03d866f0d0633f406a8ce880af152401683b70fb61f7c74c87151bae0b14036845f18c2011c163810f01c21bdc0558c32804f152435a86b30592159c32282e908be19bc1e38e7f0d29001e002802503ae1adc35a835909be1acc0c38569004e001c03b8cf519fa01ec67c82c905d219bc28e404f8ad21ad435982c90c8a11f423a8c61063633a2003c7df0e2a3bfc0038c0a807f0b24174402780aa109401387df0e2a19842b48efd183d009e002802700aa10940a68d4c804f17e41e44013858e0b32002c005004a077c01a8bdd199e075c67680551a86310c2ba8425018a1d642a787151d510016009802503be00d45ee8ccf00aa075c67680271a3e0fa46978d43047210943aa87590e3e1c5462180c5016e020460b80050e56324a002c00502ae0e9c63680d702921562013c3e5007e092c2368013004a077c0eb84df09c6009c16682c9058e120c24c8431098d00fe2b4802503be333c0eb8ced0d6e0d5c1ac834d09be0d4c0c38c9300ee0c3c6a4824f1a860bb438c4013804a077c667803503ae0cac0098c93009e015c01f8d1e80b337ec38d822a80af) (q (ReplayFast.packedGroup 6 0x16a40c382550ee508460c38213042238c412ac6bb0d0224ba0e4c1c90426084471941ed802a007c069809c839335f41078d86800f095413185330312062c29f818d030e0d6c1da832d03da0c9c00381c9030e33dc65b820f105d0ae615c892f11ca187448a42b9857a237430c88e284c7002c73d826305710af630d861f12250ae61b683af0572217415e82c58576213a15ec17510210aee37186d112650ae642e84090b320abe000884f054b1b9c42a4263801639ec12a8015017e006c1d7824f081109561d78494849f103403f424b831606341b7853b0a6a0d6a124c8e1124a186c4944231923e237c30d892084470e6c1b98e7a83bb14f4299818b030e0b5c2eb822c80670dbc00a818b030e007c14980330a7505660ee824b1269049643f88790d9e220a031c8ff11f21b3c48040018002018c084c6e9087a2152031c06310b90006000832d107500060008249006b00540108173021100061118239049205b40b9883300c614cc00d80210a7e0ec41d681591cf600043228231024a00d407388368493018c124885c84971b744944249821e20ea122c65304a908e60c480150036061c19a8408806b06240c68034846312fc27e845504621202119c43111e908c6299801507de10c41e8422f853e1002111c17500c6217441d844d03bb1ba442a410f8da62182031c51f00c63c9c1bf84ff002a0084087817102e605540ee883b043f215436e886083bb005400f8f090aaa0282031c833002a008408481dd104e211c0ee843f03c203dc4088533002a10c421b83d5108620fc04580628413219c046887083bb082429980150c5e0774242844907a10826158862f083e12120f0c015003e02740bb82d683bf166420441dd8a7a14cc07982b106fa176a073c1db106605640ee883b01ce39ec35988610da62172073c86103ba20ec413829f01ce077c41883a10da6217407988470556185c786817a83bf077411883a303ba20ec1c1882706c6039c369885d01e6077c423881104c2088a0efc1dd10761b7c0b5884e83bb209c1b1829f01ce008400a81db0212062400d81dd07020e6c1cc8123106221840ef81e110ba03ac42380f71c120a5470882371b2d07863688175109d077e41585171062062440880b7092202bc3a18dc51b4a203c11e82ed0d9507760ac8e7b0d6621744308015104e007c36783b510aa0a4c14c809d105e20440448c0e81cf008400a81db0212056400d81dd024608341cd8e7b0d66078410f80010412218442e82e303be039a10fc6b3043e08320f0c6b3041a008400a810903c2087e47388e502da1b4446f41e1831231741718c790d66078400041df8d1a077a106c833062620ea0eec021002a076c08481590312062c0c681dd041a0d6c4198021002a04240c48187062620ec1178e011bfe0b8c15c8e05043e380a117c313107606240c382e105ca381c70782b91c1a087e34683ad0811083662e82e118a908260c4818b031a061c18982b7107632841cd835a83bb076c0c4818703ba0b841728827106603dc18982bb056e211c41d8e2d1c5e03ac0f0c68d10c221740efc4090d9e0a5c42a41dd83b606240c381dd1c3a0adc41941dd830e077418982bb056e209c41d8e1f1c4203dc3468847081203ac14b886110ba1b3c42a41dd83b620ca0acc015004204d40ed810903ba20cc010801b026e056409181350cde062400a818703be33046538c8518c60bb415e8d151a221a34347840908f6341c6818571045e209c67f80f7108e18bc43083f310ba01fc36982951075077e0c4818703be0adc63d82e1193d077e62d82e118a5077641b8159869604dc0c4801b004206340ac41db802a00840c6818705a20b3c31b810a83b304d4359837f1cf5075e45988a70c3622d20e4c8591066186c42e41c78dbe1b4c4904159860a056418341c390aa16c442e41b1834a23fc37188fa834b1bac378892e83470c4c07f41a182320c54326838d1cdd065e25388a4830b144424841538112160410e414d8a163c5417a80910465012627f82b10c5e184406e8049032d016627a80f700b102461be809105523a1c2e2854082531444237851a80db0db403640e781ce345a000c001025232a465c82bb18b104a63de82b9057a3192070c00101c23294605821319e1039e0008cbb056e31e2072c2bd17ed038600080e501c232ca072c20f041a306a071c00106ae0d141128781010103861088bfe81bb115425b847e81b70c740a940d5873209e43f740c79cca38ec11c8e5281830a5c28440bb852e0cb478940b986e6183205bc1310d5e0e5407240b589260d6a055c3991d2502061ab808081270a5c196802a810b142c317810f02a9013e1b6804e81030004113407b86ce0aba037c36d00dd01de30a851480eb046445040738f5a1f32038c73b0a3501be19483b480db14a41da406b8c96000a032c5cb1e29018e1df8d7480bf0df42e686c080b70df478040598a2a1edc23440578a0601562e68eb680a70dfc0aa404f863a1ca2025c5070ae50116318837905a500fe152831d006b0e5c182402d8c8a1aaa013c5070d85004e0098746804b0db435e40138116397a003c69b0c81001627f855a80030d5c1a68353006a00140e481c3038a00041f2858300ca1d2c009802517ba0fa40038d2e804b0f94032858306ae0d341a983eb07ce001c5ec401387ca) (ReplayFast.packedGroup 6 0x2fc276814b01a21c8c39287310f2e050401a81810386219a01ac085017e142c0ec8381075a05fc1cf8209107609c40cb85730069052e0a5808d03b20eb4104c8ab0dbe22da0efc0fd010a2414104814b03b20eb40ef4209810a241407e806704b214f4299820b0bb6241c06887230e620824376850b06fe242436385d1000d082e0428905052e077e47a86df121d029607e81e300ce09640528053029603440a580850e461cc410481df11be229c10e886a8413241443888ad09e205120efc7230e62021407088670bc221dc0e1c373038e02ac4328869025714441e540e186c604aa052c18d030e37ba042c085014a3c2478a81d70c060382052c1c3010a05cc41d4085810a075c0ef88fb087a029447c41df887a02fc0f081c90412075c29c8533002a006c0ef84430b3e01fc23d4209876607220a5c14b041107b649988d503a6225a042c1d70109070e0eb81c283bf14f429982f70516176a0ebc693000107260c5818706e6089400141c7826e1acc11141c383861b6436e8924838724ac3778932834b06140578e48834306340c38375059d065e42c8317106d052e044808b11590426084885c80b3114c02c412d84b60ea2067c119032d01ae0678085000620ec035832b0002213c36f886081fb000c07e883a82171b4447f40fd817e01ac0708003065600040c08015003e03f4085837f0a1605540508555001e048e37986df1255044637586df126903f605f806b01c2000c19580010302052c3f480fd000e042a07ec06b01c20cac00080fd0217071c49186eb126903f605f806b01c2000c19580011035039e0d2891f0dca2482070c085019f000c41d4085810a2162052c6d5120101ae03584950812103441f40538a16014a035c06b0929021636c886080d7005400d83e51ddd00d61068836800f005401080848007001c19e8397000600d4035832901c205bc073406b90c2000c1938003002a006c0e4849500d602942cd807f02ea031c36b86cd1241031e49782bb123d02960018533092a072429c840d0b3d01ae24a80030392061c003833d031a0b3c16880150036008431e810b02de093a01ac007072e20da001c0350d72001c1cc83970a7a14cc00188a911e622ec03580cf11da083c2ec8e4e80d7001c1cb800311e600d436688ee8007218401a8003019e1b3442c4003814a00d435c8003000e0e641cb85390a6614fc07e86650c8201ac45b88d904be24aa035c53d0a661ae42ec80c71146234c46a85b100d5031e0c480c70c9622cc12f892481fb0abc01a40a5806a1ae40018007072e0e6c0528001019e03f449186e7125503f6000853d0a7214cc29f86d10d9e0b9a052c5390a6614fc3328641014a394a067c32d03bd02960c48e370036008417681231c4900d6003839b1056218400380a5006a033c070c32d0471033e0108007072e006c1cd81230a7214fc33288370312204405780cf04ba20ba067cdc31bc20bb46d14035800e00d4052c399106100d60038397106e029400383811066217441780eb108e05bc01a40a582ea216436b884e8007029442e88610da2000c000884e81931cdc72e40a58c2e000c17a8015003e001c19e86c30a0e029401080eb02220e641cb839b070220bc06488e711e6227c46c890f1106245c1b0829f026207dc72e808f01ee1cbc5fa87848193008400a811110661abc1b080c9111e2244445888710ca397414f81f70d3d03261b086af0262032443a88cb11d6240c0fb84ca819304c41b086af030e032445d88e910da07dc72e808f01ee1cbc15a8d6e819304c41b086af030e0a7c01a8869118e145407b808f0e5e35bc1058d70806b0a7c09883610d5e07dc3c2872f0a2a209a001c6170006001401a88b711661b5c45740358006001c1cb839907360e0401a88e31266225c47788d506c21abc098829f03ee033c3c2873d0e5e074c410816f10fa0bfc06489090ac2249201ac617000a0cf401a86c30a061b5c473861d122d00d630b88df0c3a101448840038c2e001c1cc839707360e040eb82b9000613440708935125e239444d88f111ae1abc14f8131019e1dec36b81a1046200d448d40e180060e5c1cc839b01c2186c10940e1838604c40f686ad057214fc29c86650c2e0e040c4801b0042238c49988d5053e033c39e82bb046200d409689190232194c1aa8e23046e389a01ac501069a0d2c22a80fd01b9000e29f83970a7219940708249042216c400180350d9e24ca108c9350daa24ba0f6c8ef0c36236a0e1c8970c362222070c0e1087a08c2070c2bb01c100d630d88e70c96236a003c03503da0b1400341bf8d9a248a003c00703da00d435980e5926a24bc36b892081c324d436b892e806b070c0df800703da005400f803502ea05cc04e80e10b52084407288250d9a2082072c0e511c6084e36688e681cb061c109808906d603945ff421390fa1b3444142118d6621720e1c0070d66070c0f6c32d000e0d141da41bf800e0d140df41c9864e10220e1c8b511661b3445b404d916a22bc37388b0800f00540c5801b031a007c003837303b20d6c005804d0b52044c05240078386001c0c5801b031a0ebc0e441c3905e001c0e1818b003606340e4c35b026a07b402641c386e20db4003826303da072420485990385083e47885b111d90726299853f030e19040e482110426083c12a8d7a8427))) (q (ReplayFast.packedGroup 6 0x66c73a814900d9049653786d114e9048e3018f14823f142c02a404d8b52013204dc6170b520b0404d8f20823b0dcc0ca86310b520b440c7821a82230ca4388410f83fe3aba085c293022d004e009810b10c61b5c42d404186e60102009c0130216218c368885e8027043c39c88630026042c278812f07760ee4357850f09b5043e08780eb1092218c08586db10ae004c08584f107720eec287812f0d5e1e243d38515021e0edc2b08845082616a40ca883480030ac425c80010b8e16fc084c65d0cb2005201ac203006903f62e986c68137021c07780528027004c42888290222026c42484ad10820f5c08e88488137026c07e8f2710bd026e07e886301361b5c498409b8222047c43181230a1e1abc1db83bb0772026c48584ed0dbe3c5447e85a902ca104c44c81090f4d048e36b8862823f216c255884a823b128c425411190c6042c3688863021620a4087885f02ca044408e889301d61b5c44c411d8a1e0edc1dd84eb05ea185c23387b30f96146a088c1110ac21b6c42b4111908a04c428786af07760ee427687890f92146a087c86302161b7c41e410b80262142084c1310f1103f6368886281cf37a46f680528027043c41e8173002605d44094013822205b407e840f0212039c0858885002624da085c40f01ce0edc1dd83b90d5e20a4097808b082a1e9c3d887890e72145c0c1889c82130bdc2d481090d5e0474085843d10f5047628b843d112904261db83b9110a24b427c8f0908261afc45c40fd90c6042417b85a910521abc09780fd0a2e20b2084c40f076e0eec1dc80e7023a220449b889d025e022c357851702110476367888500270edc1dc801281cf039c44084f9121904462188844821f043c21e8856821f1b74431410b825e03f2084c4b5082903f61dd83b909f2022c3c540e789f613dc43940898c9a0e3408c81cc80a309ac04484f90b660bfc3f88d8d0e6a1c943d680d1082e01440ec8d8a81cb0a3c0cf859503e5037e0e080df0dd61bc436f8bb481bf070406f8b830dae2e1a06fc6d10dc62e12063c08b092202bc1328e48814309f4298409d86de0502048c32901d60432000c00103c501ae000809080cf00040a6406380020802020c001042900de00082be806b000408e403380021702017c00107ed008e0008f3680430004798401f80023cba00dc0011d6500560008540800f000401140038fa61b0a000c01f00d614f42998189031600840c68187000e000c0eb800101fa0d442108afb034239d431b80410bad000e0018007003e01ac017801f006e018a001c007003e062400a801b030e000c19681eb03d216746f34007803e01ac033800306de14ec04e800702ea0784019842703b9001e00f806b06de14ec2d4800b000606240c5818d030e001c01a80d302460eac0f4409d803e01ac0b78173000f001c01ac0c701c9001e00f8007006e207c01a882080cf007c035809d006e087c033409d81ce042441d4003803e062c0c38deb0005019e05088f880c7019c0eb806280cf14f429c85330a7e019c47b89230dba0b9a00fc0df003d0136047848705fd007e026801f050e044421e802e809b0444031827f003f007c026811100c5007e145801e809b0a3c00f402f8216079200fc11103e2043c00f8173052e003c15289350db624a200fc111021e0ecc1d881db075a07c400a801f013a06fc092802f1cf6013445a8935125202242f28c1e809b06fc0f881b1054a003a017c1110a6614f40df85d9002a007c04e81f1026e00bc08f81b1009a003c2d886d1125506fe14b810e818f031c15d81be8363043c1d983b103e205b40d88209116607b4215887c84131b3443041db91ae236436886cd119e076c46a411f91ae22d443f889b011202bc5f8410f82220a6c087810b087a2482087c29b03e2044412c810b023e082408788ab120207dc105816710de0fec39a84450ec2053c47a420b83ee22340e9873d0ebe053c1194209917a1b4c46c41f18222208c0f8829b102e1bac21e881e83e3044441183b30762209436886cd103e20840edc1730363076c0004111800e2042073c1b101ce23da085c1110216240201ec599050607c401e81ea83df13d407b846883c7140c31782b10b8e16fc36186a1067e164422b854083bf09f473c41d987d2386a0e4c6df0da2290a067c38d019d05661ce8158838f0dbc40040db872e036a06ec4fd01b902061a2808083870d9c121414786ce051a0cbc39d05f505661408e54829f0da41ed414b872e0bca0a0c2970c19026e359809a806f0df401b41238d66144a031c15900c503f61958000814b15dc3fc40a192021b5447d40858c2e068a01bc5cd0a75001e04280bf0d66001c1be80371cf61a64145824a806f001c1be8085030e00dc0e383ab075a201c0e4800f010e028442a86db04ca069444f40a18732236436d88d2806f001c1be8085017e062c0c380a50b9a08b478a81e0800f02fc00a801f000e028404e814f084e044a003c085000e00dc21980a580ce003a01bc085017e071c0e483ad03b205e201ac6ed0dae24aa003c6b30a7a14cc07e800706e60eb473d84e11b3a3ada003c007010a19aa003c03501fa14f40c48187014a07641bf8053073e00dc0f782f50596001c19740a5810a1782033c12312021b6c47c4037806e3c5201ac0fd010a019c0f180a501de077c4278259010a) (q (ReplayFast.packedGroup 6 0x2db436d8b6e808f2b5c0468b1c8087173c592403b8352011c0218052807300e401d4033840e3bea003c033014e018c28c865f02f2047c00380948017002c0f3834280c701b4053803300c6015c00381e280db00cc05382930a32018c01b80a502f100de21c83dd0972115409a850500da00dc23f848301c611c2052c0a70066001c031805703c60a4c1b7839b0c19018e052806281bf255c36b8952814b029c04fc519002d018e28c806302f2001c01980a7023e02564aa86d112ad018e053803305260dbc28480070a32029c019829302ca0434031820301e2078c02f84390992384c0ab83cf1c323a9c70580a51b35018e053836f00660a4c08b839b076a0c440b2800700c602543688954812b26944c68999131608bc4b5408181021bb436d89a28103267c36b899a80670f5c019406d8d6e3baa00bc28b06de01b400b4033812a001c0bb81da805b254436d8956800f029c1b7801b038e0e6428c823101be05e406a83c303fa07140da81ed103a001c04f8032803700b400d8177015901b6193862500d9006e00d843900ff1464389401b81be029c016851902f2025408f81dd00360f7c03f810503e1006e01680a70a32037c0bc8095023e0dbc11b83df07ba006c0a8800702721ad40198080803703fc2828105003503fe28c8148815b02b407f40df8462029c016823702ca0dbc21c8519002e08cc06f850f0dae26fc5348a1d00ee2942119c231014e00b411b836f07360ed402b823281bf0dbc1cd83b502420c440ab83a50466017c30b80df1d2108e636d86d7150108de0538293046108ce11986e30dae2a2a119ca870da23a7a0a4c1490992030a0f8c41b029208b410d414983e602b636881f0815302b40548148846300b40aac1550dda1b5c5424225844a1bb43718a82844b2a1c3738a8080f3002c03c81e78b52079a103c6b30a063baa0cec4ed09d62e3a0aaca890db62a0207fca8b0dc62a2200dc01b02a903961b7832d051600aa06fca33144203fc536402d814e0dbc06f82250a3200ac053802d040e1374016817702ba025206fc28b014d020e27784ed14bd00b605381c1052610e40168329029a0d24036402d8382029c149816506de089438b83b506920d34016805d826a020a016c433083616640ce80e500fe017406f802c81cb1664072802d805a128410d81e5045b14440388184805b25dc0164225865a029a111ca310da228ca10dca0b0da228220e6ca550da2294a084c4bd065a13742a8859d0d22159c08440df8b2a0732053c0df014e173478a8ef681bf086c28c80de8437029c031821a80ef13c425680768437086c10fc1c91489086e0538063042b1bac109c6df1515083610686f304231b7c3758bb2841b083436886db16fd08365c086e7170d029e0538ef7041a083e10786d70db62df2107cb810dda2e12106ce4517021b9c5c3850b07ba01aa053c6df0de62a12022c631008a18d4053420b802a0652104c5cd0561018e2e682a900be188c0318591051e181a09cc139083903f61be862d01f903c6078894a840f142c32e806a8407252c257895284030e4c30741ff94660c4c510419d851e067201dc03b00a506761bd819c812b14642274007812a001a0efc5cd03bd07ce54484af14d907a627581e883e31b5c54341ed83fa09f411241e989da2e4a0f2c9d90da2275a0f1c1e113461b8c4d241e18da21b5c4d041dd83ba2b3c3718ad083bb1b4436b8acc83b7076c4d286e7133d076e36886db133907060d28a850dce2a2a0d2c6d10db62a0a08dc011024a076428c800902f20e6c0ee401785160c9c015400983b200240b9801680130784092800904b207642b2850b1d6e05cc0e08053023606920e0c1e1024a002412c81d905ea142c02a817304de06961b9863b03c9002609281d906e600240b9863b002f29bc008c01114e500260ed81d90012021c0b98017129903a61d583270911005e53789cf034a2802004c12500a607640f082f502e6005c1b980090e2e0b2c14383990a16015475b81db026a1acc28480e906b607d4537812503b20dcc14385090b5215844a681c1002204c45a38ba515fa2d6c5ca829f06c21abc1ca808d0df1070656286d71585005e09281d903c20dcc00483990281004636b8a76801307640b98a6f024a07641b981e100a6078c284817305ea142c02a826f03ca076c75b80090cce03a42df8561026a1acc4a681c10bfe19a41d5835b040e004400b8439026601fc06141e586e61424075832d0b3202ec34886a90816130a0f1c1d9052e07860ec894d02e6003c087ca710db629da080c10117421b6c5d241018dda1b5c5d1401b8202043c00d41dd851602e20edc16503b3076c21e81d883b729c451d86dd14ed02862e680a083b329bc04bca3b0dbe29da039c4ed095a0efc28d8073082d001e04b8006832716b40c98216802b174c2e28014830f061c37986df1745075e0a481b0839b0a3c26041c196662bf4561812b172904960928a74837f1664351401380261c020d8c0130f190686009852a8293004c37e4125824a10f40a48a76833f022c0c4410b86de042a028c51f00a1053e12e81f7029d032e1148e3901950636724822883170c941394189815e033439087231cd21ea47718490830f2dcc36d8b70822309e4088418394ea1b4453b414d852601ba092c12514ed05263678a7080db) (ReplayFast.packedGroup 6 0x24e44a586af0dae023c4a9813f004a02444a1894101e20e3c14f81c31ae100ce01980790403271c36f89d880f300cc000839903ca27641b986d70db627540a089d28067000401980790382055454286f303e6291203cc2030a3205fc10180010a320e6407d82030066255c00389f3011a144428c80ad02f23c542d4807914da032603980c880f302b478a85bf038a0002019c0010dbe1b6c10082030a3205fc10180010a320e6407d8001050e1b5c1018519015a254c03c817905ea3c54285855f0b7e00ca101c001040611040e08155150a1bcc5228399050a02e2101c0010dbe1b6c22082018382055451f81f386e618ea0f8c9ef05fe26fa0f3c9ed05fe26f207dc0fb028102ae19380aa83c70a0c3a440a583c6029457941e38dbe1b5c57841dd83c61b5c36d8b04838b0a1c0208250837b03ec08b4041836e01020abc289004606f412840d78a32083c1bb86f10de62ec2021c0d7023500ce01983dd0085006e74b807e8003006c4fe801b000201de50586db1409000600d8a0b0002055c0e280eb003614642878077000e24fc4ed89ff011a077478a80230b52197403984dd13f507761b9809280ef143c0008157038a0084075801b087205bc4fd89ab13ea01dc4ff41c58036086a0abc01b00bb281c36b8a0a8037006c27584ed000201740ab80eb14ad055e00d84ed02ae1b5c530415789da297202ec0830037006c530805d003600040ab81dd038a04ac542807b1d49078e58386ed1615055e0ab805d003600040e281dd02563a940e2825d03ee0dcc28c813d014e16a475b850301260bfc39887cb0e6a1eb404681f30a36134c20a843902a1077600d805d12ad071600389f282af006c530805d000e006c000815703ca2a2c4f989570b720da40fb825d02123a3a0abc05d000e006c4f9812b12ad017602e801b14c1017600d800100ba055a0d4c329054e18c4105865d0af61a8a0abc16913b1017600081210352110400d805d0aca270c2b2851101d607140ab851a838b0a9c2508a85038a01ec32e820b13e501760d481210036000402e851101d629b45108077087629520d4c44102a9048622081c082130bfc047858081cf0da42dc86ad05fe023c397873506d61e143b08e6280bb05bc4e1401b8db6006c52d81210036000402e80e7004206a408481dd02ca272a0eec0010036048402e80e7004206a40ee81f707261abc4a48a27142626d414f836102a5077600389e48213001c4f281311292289c509810903a506a6000805d01ce0dcc1cb8140834b1b4452f4153825e1cdc794412180361b6c2208a5a821307b439e40e7803601b636b8a5c80bb1b4452f801b87261b6c35780010036017400381a500da0e6c0b2823901d602e412c895114ce27b44de81f7014e16a40908195145a011c50d406d8036017400386db12a2274c09589ec80bb10ec000805d00da03ac00d850f0db606a40b78a67149e26f428d80770f96286c39882a705fe054c4f6406d8036069202ec2390037000400d805d00da001c0ee8f150aca16fc2e3803b052e052c08480e683c31b444f841dd80da000402e81650da2001c4f8895502560792036c00102de017600d80010a3201741b984410125008631882a7032a0ca401085990cba1a8a02ec01b0726143c36886af000201740b4800700da10e44e089f114d6073417f84ad0c2901b60b480070736115425c8f3903ba287c4e089f112aa28c403680e083bb0db40a0405d8da20794220800712aa04ac4f8401b8002006c0b2801b0dae000424581e1023e05bc02e895313aa04ac0ee822c80bb1acc02e41e18da21b5c0f181e702de07820f6c3930d5e0c820f1c16f01fd006e36b850f0da2078c00d89bf150e27bc17f812b0e6227543e581ed0a3610e405f41ed826e081a0f3cacd02562c220f1c6d70882254a0efc49b01d613620eec9ef095e279a0edc5af0b6627c20e2c63106521a92073c02301760f8407341b594aa12b453641a98a3218a20abc7cb0e6229b44e182ff0a2a27cc51082a702a70f74105415194aa0efc536414984ba099458340bf896229442578a48803702fc00d411b86fa077a07fc007023501e605f807880cf008c03340a786ce054a03fc4f10a3501b6097807e80870de400f86c2800301b436f8a0b008601b436f86eb15161b7c4ec86df01c61bcc542800103d229b405384ad019310e452a40a7845a11044ab406d8086146452286db147e014e220817e8087014c10a804280a7010c28c805300da06041eb8f1505ea188c22783dd004101b637986df08822a12029c0e3008727e4029812100862512029c06d02c6110402980ff019201ec51f406380c62912036c0a700da291209cc9db05fe26aa091c219020b3a5428d40ff953e1b6c55040c995de1b6c579407f86c60a7c2ab406d8db6110451f404786ce04bc14f80c8808701b4021804700c71b5c520404780da2912021c06d00fe001c28c80630086143c36880ff04ba2c740238b2303023c9c78a8b1f0b5210e40398b1a81ff001c03689e080c701b407f8a450d5e1b44100851914863b6403140ff800e2782031ca37144627e44d884ed011a07dc2b28f15141e16a4031406d80da038e37886df151102f60918180814b1bc4585406d800e1b7c3758a8b0a3229844f9808d0c16282c0c085651e2a07fc2d484d480c70a7c1b080bc80a7)))) (q (q (ReplayFast.packedGroup 6 0x34436a89d481a3145c36a89bf018e281a05ac6d512a5002e17b837309fe1acc0ba839904f207f40058003002a06dc06a406b85ee16a405a8a5b13da01ac50281f702e626f41b3810904ba05d44a840b585ee00142af85db0b4a0dcc35980d10d2603ac06e8173021a03b44f289fd14c226d45098a5704be07dc2f283930d5e04bc1b3851501ee38543978c73075a02d2076c69301d604340ba80a3043203b44ed89f3135227744f385e501ee35da076c21901d61a4c17b85a9086e03b403d89f513fe39844fd40ed81d60bdc2d489ab136e3aac49c825f03a903760f980d1815201ac0b980d10daa282c4e1807b13e503464f7822f140d02a653086d514b901ae17b80050abe176c2d2839904fe094a024c05100d602a44f68a3f14b62a14357838901a21a4c50d80dd137a079c31984f90e5e1cc43ca8049140a07dc12d81470259012673484f90d26286c1c486af009225441338271028e0c4c0fa81a3145901263498a1b07121abc0b589d30846045407682590092062c51640498d26286c1ff8313053e29c40e1804914cd03b627c8275028e0c4c0fa8159145903763498a1b13da296c27f86b3026a3c9c17a8f1514ce185c2d480dd02e2254206ec4f307120d7c0468267086e139c5278451077e105c3d587b10f6a1c2c3b2846b01e60ea2068c231015302a406889e1146e27e403d89b103ee29140b389c7035e05c44a240d18466034436e89f281a3034405486dd141601ec4e140d183b602a40b38f2702e209a42d986dd041e082c505895709e602340c440a981da28dc4f085b3087e2514046826b015226c427c82ff0e5e1cd43dc87250f5a1c1c068841708320ef426984d7148a076c3498437141e28d473083eb07d228e42fe862f0d92037424781d8815303b44f0843f128a09ac51b808d0b6620e427f86b3026a059c4e38a45031a076c3498f2705ea10dc5078f151472185c3168a3509e60efc2ed84170b42139c3d587b10f5211443da87270eca1fb4233846b01a2085c0c980f901ea0acc1f680a90bfa178c3648301036103b611981db01fa054436e89f306be16cc36e80ed0d26270c08481f5066e09d40ff81a3873a06cc12b415181fa076c36e815104d227ca0a8c6dd13e605ac10586dd0d260e1c0a8835f075216cc36e89c303fe04240fa815882a31e5439882ff138503f60ed869309fe1acc09a81671e4e0bd478a86170b5205c407686dd0416083c4f9895714420e1c279808d086e139c0a88451082e1eac3d887b50e161d94235827101e70adc10b40ed84d209b449e406b840a01441be84ff0d6603cc51f8a05070a08c434980fd1e1e18bc50d8e8700d6185c533835d0b8a164c0d189bd026a05c40b3895113a6098454281d31cd21e4c1d48311062628b401781b90d520c2c25d80ec834714540d18733145a1ed401783250d52128425d81ef08a629c2102c05101e628fc11b8a8104ee081211bc6d9150908c61188a8481e703cc51b82338dba2982118ca3f0db22a02105c9c70dba2762102c4ff0e9201aa079c05106fa13fc74386c30abe076c079820b03b6014421b84ff0a3e01ac2c9837d01e6081410783bf07ba07642528e570be63962107ca390dba29b20e8c59303a21cb2105c4370799081651a86dd14a9076e0ed8a410daa29120edc6dd0dde2a220cfc4f9033d0756279818880a301443a7411180de073a062c16f1375014610281db041e0814088852f03b601440ba89ed0b722544046816d13a605cc05189bd03ce0dac39787350c2e39a43b0814f140a0e6454286cd04522a041058259018a358428f863b065a1aac1a081d50499082e4a8814f140a02342dc820a80a316bc367817502e6028c10c895713e6270c1b5861700a1086610c808d011626a2117c07b137d086649c808f127904460ed8111041d08560b689ca841f296c3678a60822305cc088820f02ea04444a881db137a1d1c3978e6906de2a1436681d3150218ec502420f82da274a088c1db02ea1b3c3708173022205b44ec41118b5e13dc088820712ae022c4e141118b5e0dbc13c89571512270c3a38111022e022c3978735144228cc1b58e690f5a187c1ff8617082e29b453b83bd01b9081e505895704ca06220edca8b1506297c0ba895502da275c1078a0902e605d44aa8a83040e27c41358a5f011a076c29780a3041709fc6c2420782ea25545458a8314be082c5048207041f145c06381731381082e5418a8b038e1b541968a86840f05b44eb4205840a291454286e91515081610286cf0dba290a102ca3f0da62a0a05cc2950171069e0d387e4825b0d7c1c2812c806b0dbc01a811684070a6402741bf8c62065418f85c70b7e00bc0df41a781d618c419485990d56112c26140c38e86203c123403d852a142201ac29102f100ce1928283036600f40d3803504e500060198001146e1b7c5304001800200cc52d86db14c100060008287073200cc53086d10dae297c05c8a5c806700cc06181e383c61bcc36d8a4483c72a1436f8a3e818700cc00081c106e618ec0aa40bf93da1b6c4f9403380021464220803301220604020807983c6008a020c06304061bc454440338066000421c80070742146414381650c4209440518341040a0ed404980ad008201e426480bf0185080e36b86df1481030e0e880c28123072410a8a4480f30c44143893d12ae) (q (ReplayFast.packedGroup 6 0x1bc4f8814504b20d9c0fb81530e62008c14e87cb031e01fc168863709d101e65308a4515160e6c02a806f13e609642dc804880d701ac36b86db00f20de42838177022615542b98b050b52020403ec25d009101e621981c080d701ac1bc850702ee044c2aa85730b5202040ee8149009101ae09e8519148a0704056836d012501a625180618db6299a02ac39b0299014e2518a6c80a327fc2518a00808f011c071404983ee029a023c6eb074a078c36f82131442010e2b2858f0096065450589f313860134530403b8a2e1abc1c881f706c20bfc3978e6910121e142118229053a0a8c15081150612191c36585e90bce08ec01d401585220df40cd8327076a16ec31383490c5639d400a80d308b20a3200fc27b03fa173402f85a70c0e007c2be8250807707dc1b08109004608a42db8191016602c40eb4037872e02e201ac435000500ce1bf850b1e3600ea014c34f04a5007619882fe8027269c08c89ae801b194c517400b9462194c53a4005853e0912001c003087a0012001c0050016000c006801314fa0dbc53f86cd0c7629ea009c1fd05260dbc359811f00aa046c021805f0e2e138400e819701d100360058003006629f400681690e0a29ec0b280e4801b29640198a7d09ee1ab4501800b000a000c149836f109a27440988391006a253c00680af14320d9453f851703a61cf43a0873f0e861cc43ba88030e4a1df4407874713761b3453d81bd14560a7c37a81f503f207ec023803708722994526861f02fa16a42da822b044e021c0c780cd01960b0c11a8069005203d436580130ca2193c0d04047945627441c88a6f05de194c0af823d05f100d622080048067002c002800305260dbc08f80571376017c532861700660e6c0b483b5129e0c440068a1905560a7c0608a2a8067047c22081788007002c0028035000628641b683270e2d000e002800b006a0a1c4f58a59000629f40198169129e011c53d81650c420d040494047811a16e430d836b008d00ce53e839908821c1407d8a7a800727ac1b08005001600d41438a5906e61c5c188800302ca29fc4dd86af025e0bfc39780c114560a7c1c780d8800700d4005800506e60e640a089d1026200d4005800506e61acc4f58361055a0e6452c8033129e01f40bc808d0a163c5417a85a90b8e16fc0248a2b071a0a7c0e28a7f14ca190c357800303ea1e3c3d8854b08722932019c13106e61c5c1b0839902de26ec17f8709006628ac081829f14fe1abc04c833a806b002c01a89d100a22864006805280a300d44e889eb140607dc0058a5906c2014453e85b902ca26ec084825d00a705a44a74051801600d44e8839b000a0dcc0a089eb140607dc01a89d1001605a44a7825d009228ac14f838b14b202341b08a7b02ca0c544dd80a309f2054c60483b31819012600580330009011e0b289ba806b27ac50181f7001629640028131072200d40238a19065200344a7829902de080c03789bb14560d1c53f808f05fe0d9c35785170e5e1cd473488090f0a1d842118229023a0bac53e86cb0b7208ec084404782620e440fb804714fa039c4dd816f14fe253c0e985d5029d011e1b0839103ee03ac0198a6514560a7c53f86af016e011c062894e806b27ac53d80350e0a29f201aca7b0016001401a8a03072204c40198a2b062a0a7c53f864b0a2e07b4406873d0ef61b2c114823f05e100ce1b980c08047023c46082fe8017001451e84630046002c0508604801700cc515802308c628f452c800513d6002c01a8a7f05be0c4c1c18049129e099c13a80791375012614f8a7f0d5e0d7c1c1828902c626ec09782ff0ede1cba019c02308c60014019800508c6008c53f8a3d0092028416f404994fe28f43698a7d13d62744011846314b200140bf8a7f02ae0a244dd82ff0e5e39a421181150315008e50180230d6100d650c800d0882253a011c463147a2964002800b004628ac0248a7f0d5e00d412d81f706be0e14189829f00a204b44dd87951e2a0bd43af87750135008e51e802302ba11040c0402394fe1abc1c281bf13d628640fb825b00a226ec0118f151e4e058c2d48a65129e023436287630f22152c1ec8a4c80a313e4047814704e901264f5858f02ba082402f8a19137602145324035943215940ca804d1375002e029800580a2001452c800b0092003c4a7803514060e641428110806b003c4a7816914f227440e78565137601ec4f58035035228ac5378a7f07fe17940614049800a1ff2005c00514f2018451e400580a20124035800b02e6001452d89bd0152281205ac33313a502a654282f70b5205b40ba89d312a2074c045873d0e621ea40708a1b099e299c2a58437149d00160b9806b001605d4054869301d600144fe8a61136a25245098a570a2a1cbc73481d30429001605480eb02e61a4c0ba806b0016001430b82f70b5205b405a843701a2031c13289c3033e2762063c2f70b52001430b806b001605cc0ba80a90d2603ac0b680b508e603442f280eb0d2604340638eab138a27344e480f7077e385a063c2650bca145c06389b713660efc1458e4681a326ac4fd89f513fe022c1df8e5b01c102d649c894101e2252c27c84370286251c39a8733077e1eb43da841309ae11aa054c0a902ea05cc035800b05ee16a40b680b51386255c4ec84f90116081a05ac06b001605cc0ba816d016a) (ReplayFast.packedGroup 6 0x11040aa800b00460a141cc806f004e1b6c51080270016008c0b4828507321104022803b0db6270c0e08373027e0ed41888015000a2762013c00b00460e64142806f0882286c02284410016008c0b48285004e00ee07581c0804f26f4013813f0381009e53389d306660052005c44102aa002c220806b004604841b9803d008a008c09080270db6270c0758441002a29b40b4833313b1009e011812101d60dcc220804500aa0e5c191813f02d20a444de800b140a2a140258a6713a6016401d8617004d0156011812101d6011422089bd0046005453381690169014e2518058809f122c22e804f0dae270c02c8a6c809f26fc02c8a68800b0ccc0028a6c809b07844f94049834a2982023c9c10da2270a022c16f004500fe6d689d280773b2409886db10a6286c01d89ec805301b453040178016005c4e2402586e61c5a010c0830005002e156800a803f0a7c0cc83fe80370ab4005801b003a00840f1801f012100861cc827b1d61007600d8021013e04ea00dc029007e000401082ad0016006c01280910aca06fc100809700f61b7c53089f3146600744e1401b805200fc0008021055a002c05680e3099e004402280628023004428c84c508ba021c33381270112003400d8a2e808b0a1c027404380a629da01fc02900860ab400580250042146401f404380521724056403f888e05fa014c1c102aa0084156800b0a32078c1bc83290732196c3f240218052133c01082ad001600fc0128090807f133c0e04037808e01fa014c021055a002c1d0803f02d2010c144809106f200a41958036808705a40f1403f80420ab40058043007e15940b28090807f146401f404380420ab400583a100de010c2b2809080870084156800b074201bc77b403f84fe060201bc565008a0582010c021099e02b2010c2ad001605540718063050e013c0b48037055a002c0aa800d0916199c056845d0a3213140108e4b050e02f2010c2ad0016055406f80210cbe0594031826701490086156800b0a3200840c0400d8c92003454440378022020401b8001020100de0808225055a002c1d0813702c2141c3598dde80430db40554013937e1b5c4e1400b8092143402880170a32010c1b6805500e20e4400980210016042c08b820304b205e40838037035600fc06d81150c8e056c39f87bb035a29ac3688a6c806f0e4402686d112ae00dc4f9404d872225544f88037815e06140fb88188017146402a8013004201c4005816f006e12a422581cc806f088c1ff8e690f920214286851a80170a5c28c802106520db4245806f00560d1c1e0800b09d21b44029400b86520db428c802b00de0d1c1e080710042088c08c804d1cd21f241c8850d001613bc28d400b89162a2c535800b1141004e02a851903821f9401b8055038203ac009804b89460184029401380aa0704038804b0025005651686db1465004e2b285190fca077c1c88015002604a2038c51903ca276401086db13a5015624580ad02aa133c22e8087072201c4101808914d228bc02a8a8881131b5c53680cf146501c60438155015a133c2b0836d0182122c22e850d009a01c4245845d099a13b40ce8089144d021e4ea86d713b1021627784f1138101361ff81851285010e02680850de21bac36f8a8900862a2a042c04d0092005c0428a41043e01ee2e4858f0aca06fc51b89e11362072c03d40858dae2912026c20d002e1464026817a80f7271c1ff8a22809b142c2b980d6802704640098a2713be01ec5164049810a01340248017030614640108010810b0134087404b80960702026c04d010310cc000404d83820004025c04b02a901260288049010a021c51d8081011e26e404583790c62163c360804d13d1023e2b2808b8dd629d2040c081010a28ec36f8b96810f021404386f114e5021e51d808580020206219804981ae012453880010096084451f4049830e000402586f3009101d621a800080ab194c03a405193ea005c28c805d00a20154502821b004300840d340558db6282a028c05d13f21bcc36f86eb140a010c504401b823238a200bc01b002e01da023ce970439006e00b801b13ea011c00089fd141613b428781650da2282426786d700a2281c28d80550f961cc409c40478ac2086a00dc017008e27e200bc01b02d2005c0238a0e8037006c00b8079943a1b5c510401b802e006c035ca210db6286a00dc047002e283c1cd801b06de0a4c1da806b00be1a6c2bc401b808e005c507806b01d61584000816509b2285c4a089dd135a28542868f290946006a035c01700d3287c3688a2080931b9c5214017802e01241cd836d02ca270c36b86db137e05044de4049808e005c4d88a45039215940314017802e05a4011c44103c5005e023806b00460de400b8957128a1b5c36d839b12a605044a8401780460de402480690a1e1b5c00b858f032a16a403c807d13c101e609e85190125005e267800109e204f428c8a4108ba297428d87cb0e62005c0f84069899e0004278851914c229dc522850d00a6146c3e5873105fe005c4f94049899e0004278815503c618c40ca839b065216a403782590092020428786db14b629c44f6806900f1020600084f114c229dc4f9850d00a601e6110851b05aa1f2c077873109c9008e00081250a1a025405681c1000213c403c86af07261b440e48a5f07360db402a83290116))) (q (q (ReplayFast.packedGroup 5 0x170c00686db13b208b421781b4801b2a144e981d30eda003200fc01100260dcc31d8519000a039400c8009003e002c010802500fa16a430981130c2e0004029810e804b002403b4021801202fa005c011002603ac004800a803f00244de86db1385006600480050059004e00481c0802300240aa400d815e0e4c1b0825d03ee02dc14e829f145a09041cb802f0a410026004800d0022004c02080a10031004e008800d0026019478a80010b52007c02080271e4e008436f8a6114da02340644021946e28e40468073087228d2009c021002300340048025065a003400981651e2a16fc2b0800100120a1c0a581c50021004e0068561005213b401e8001004e004c07087310f96146c21c8132804f14342878a76801b024400480050a320a1c056863b06820dc431081788013001400480ff001a1b7c013805f0b9a016c30b8f150a06270c0298a6c801b001400480ff001a009c02f85cd00b6185c78a85031362014c51c4023894608b2004c0230dbe00245054023801200344fc4009801a002400cc9e10dbe27ca004c02300320034004825d03ee00ac36f80271e4e019478a81e9000229842d481d90086023428681050d8900ae0fb800904ba0d840118019001a009c79380651e2a14dc0008a370b523cb4291808d0245009e006809080470034010c0051ded0066020800d800a0084006801900ae047c02f80ff0c2e26ac02989fe8033003401084330012008c78a85a9003203ac4ed8a0b13fa27fc046850f00e610e44fd4023801a00842198009003203ac00089ab13b6282c4ff8a010a1e008a00cc05d001b00840068057023e017c2e686170e06001402780fe801b008414b843300120ab4002800d02ca3c5401985bf004e019c1968599017607ac01c81bb00320742013c001004d00361b980c1052e001428c80a3000200ac1968013005204bc1b1821901c21cbc00689ef0dae27ca006c66704ba07dc6048d8908b6003451440278052021c276812b067208b2010c21b08660024002802702ca00c407f802103ca08b42548439039900c60b2804903ca04ac02640278866002424d8027073601240008047015a0384092809d0e6201343e5807d007610e4018403b8a1a12a428d400980760024022801f000a00f4075800112ae252c4a6850f094605941568553127203c430a8142808b00ec002851900ca15840c040098012007e00289450dbe255a004c433007600141b98027023e24fc49d800112ae24f41c880090d5e0d840fb801f0182250a01ec00501bd00ee0028094803f04c400f4027800a3b6a011c4a3006d001603a80048017299c36d8a6c800b0014220810e800b) (ReplayFast.packedGroup 3 0x60038a0f000a0074000800700d5000600d800d00161584003801101d600244e28001002e28540138a170142059425189dd006e26b2008c00700f1003600d800b0ac2001c00480011442284c50b86d7072a13b450e80eb142a128c116812900a20464143813f1419002e00d800700d1002600380051281001e00481e3001a007c00980110012001400c800b004213ac003817702ca043c013803f0046128c012851b038e1f241918e6907fe0052006c019003e004c1b980110016059431d8025001a008e2758009000200fc011810e801b0064008801306e618ec012801f02ca0cb400584eb1e2a0bd42af80eb0012)) (q (ReplayFast.packedGroup 1 0x2c0038005000610cc00440058bda0012005c4310005000600080348013000453c40078002253a001c0010005001600780018036000436f80071441) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24969 : (runProg 6 (evenMask 217) (s24969,get4 s24969 0) p24969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [12] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h99 h103 h104 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u99 Z2004 99) 103) 104)
  have u111 := (R u104 (R u103 (R u99 Z2008 99) 103) 104)
  have u119 := (R u104 (R u103 (R u99 Z2009 99) 103) 104)
  have u71 := (R u104 (R u103 (R u99 Z2010 99) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s24969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1856 104),Z6050,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2879,Z7175,Z2879,Z2879⟩⟩,⟨⟨(R u1 Z195 1),Z4183,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1233 84),(R (R Z5051 u12 12) u76 76),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2184,Z6246,Z2184,Z2184⟩,(R u64 Z3065 64)⟩,⟨⟨Z492,(R Z4550 u127 127),Z492,Z492⟩,⟨Z1396,Z5500,Z1396,Z1396⟩,⟨(R u109 Z2360 109),Z6496,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3327⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z4819,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1553,(R Z5749 u127 127),Z1553,Z1553⟩,⟨(R u113 Z2616 113),Z6971,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R (R (R Z4990 u12 12) u76 76) u127 127),Z1134,Z1134⟩,⟨(R u104 Z1963 104),Z6090,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2970,Z7318,Z2970,Z2970⟩⟩,⟨⟨Z296,Z4313,Z296,Z296⟩,⟨(R u29 Z1260 29),(R Z5147 u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,(R Z3099 u128 128)⟩,⟨⟨Z557,Z4702,Z557,Z557⟩,⟨(R u84 Z1444 84),Z5538,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2490 49),Z6550,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3392⟩,⟨⟨(R u84 Z923 84),Z4901,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1593 93),Z5857,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2681,(R Z7055 u71 71),Z2681,Z2681⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4083 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1169,(R (R Z5009 u12 12) u76 76),Z1169,Z1169⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z6146 u71 71),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2994,Z7638,Z2994,Z2994⟩⟩,⟨⟨Z354,Z4382,Z354,Z354⟩,⟨Z1330,Z5293,Z1330,Z1330⟩,⟨Z2282,Z6406,Z2282,Z2282⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z693 u16 16),(R (R Z4738 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),Z5593,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6658 u119 119),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3464⟩,⟨⟨Z988,(R (R Z4919 u12 12) u76 76),Z988,Z988⟩,⟨Z1729,Z5966,Z1729,Z1729⟩,⟨Z2764,(R Z7093 u71 71),Z2764,Z2764⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4118 u12 12) u76 76) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1209,(R (R (R Z5028 u12 12) u76 76) u127 127),Z1209,Z1209⟩,⟨Z2150,Z6188,Z2150,Z2150⟩,⟨Z3035,(R Z7844 u119 119),Z3035,Z3035⟩⟩,⟨⟨Z406,Z4454,Z406,Z406⟩,⟨Z1368,Z5428,Z1368,Z1368⟩,⟨(R u109 Z2317 109),Z6452,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3275 64)⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z4759,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R u29 Z1505 29),Z5700,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),Z6726,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3531⟩,⟨⟨(R u84 Z1031 84),(R (R Z4955 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u99 Z1811 99),Z6012,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2786,(R Z7116 u71 71),Z2786,Z2786⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3880,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,(R (R Z4977 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u104 Z1861 104),Z6055,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2895 49),Z7216,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z261,Z4202,Z261,Z261⟩,⟨Z1237,(R (R (R Z5055 u12 12) u76 76) u127 127),Z1237,Z1237⟩,⟨Z2188,Z6254,Z2188,Z2188⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z506 u76 76),Z4610,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,Z5506,Z1409,Z1409⟩,⟨(R u109 Z2364 109),Z6512,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4831,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5754,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2651 u20 20),Z6980,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4051 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1144,(R (R Z4996 u12 12) u76 76),Z1144,Z1144⟩,⟨Z1967,(R Z6108 u71 71),Z1967,Z1967⟩,⟨Z2978,Z7381,Z2978,Z2978⟩⟩,⟨⟨Z302,Z4322,Z302,Z302⟩,⟨(R u93 Z1299 93),Z5158,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2247,Z6360,Z2247,Z2247⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z562 u76 76),Z4714,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,Z5546,Z1452,Z1452⟩,⟨(R u49 Z2497 49),Z6560,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3401⟩,⟨⟨Z934,(R (R Z4906 u12 12) u76 76),Z934,Z934⟩,⟨(R Z1627 u16 16),(R Z5865 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2734,(R Z7061 u71 71),Z2734,Z2734⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4095 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1175,(R (R Z5014 u12 12) u76 76),Z1175,Z1175⟩,⟨(R u104 Z2073 104),(R (R Z6154 u71 71) u119 119),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3005,Z7667,Z3005,Z3005⟩⟩,⟨⟨(R Z374 u16 16),Z4387,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1348,Z5304,Z1348,Z1348⟩,⟨(R Z2294 u76 76),Z6422,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u80 Z708 80),(R (R Z4742 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1490 93),Z5643,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),Z6668,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3491⟩,⟨⟨(R u84 Z1019 84),(R (R Z4927 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1737,Z5980,Z1737,Z1737⟩,⟨Z2773,(R Z7100 u71 71),Z2773,Z2773⟩,Z3758⟩⟩,⟨⟨⟨Z148,Z4134,Z148,Z148⟩,⟨Z1216,(R (R Z5039 u12 12) u76 76),Z1216,Z1216⟩,⟨Z2159,Z6206,Z2159,Z2159⟩,Z3049⟩,⟨⟨(R u65 Z440 65),Z4478,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨Z2329,Z6468,Z2329,Z2329⟩,(R u64 Z3279 64)⟩,⟨⟨(R u80 Z811 80),Z4766,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1509 29),(R Z5706 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2558 113),(R Z6888 u71 71),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3538⟩,⟨⟨(R u84 Z1036 84),(R (R Z4960 u12 12) u76 76),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1833,Z6020,Z1833,Z1833⟩,⟨Z2805,(R Z7126 u71 71),Z2805,Z2805⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3974 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,(R (R Z4981 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1943,Z6062,Z1943,Z1943⟩,⟨(R u113 Z2928 113),Z7227,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z268,Z4226,Z268,Z268⟩,⟨Z1241,Z5097,Z1241,Z1241⟩,⟨Z2212,Z6270,Z2212,Z2212⟩,Z3082⟩,⟨⟨Z510,Z4654,Z510,Z510⟩,⟨Z1413,Z5521,Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z6522,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3353⟩,⟨⟨Z900,Z4855,Z900,Z900⟩,⟨(R u29 Z1567 29),Z5800,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2659,(R Z7037 u71 71),Z2659,Z2659⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4066 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,(R (R Z5000 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z6122 u71 71),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2985,Z7501,Z2985,Z2985⟩⟩,⟨⟨Z314,Z4354,Z314,Z314⟩,⟨Z1310,Z5183,Z1310,Z1310⟩,⟨Z2259,Z6382,Z2259,Z2259⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4723,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),Z5567,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2508 113),Z6634,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩,⟨⟨(R Z960 u20 20),(R (R Z4910 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1646 80),(R Z5870 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2749,(R Z7065 u71 71),Z2749,Z2749⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4103 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1197 u71 71) u119 119),(R (R Z5018 u12 12) u76 76),(R (R Z1197 u71 71) u119 119),(R (R Z1197 u71 71) u119 119)⟩,⟨Z2083,(R Z6164 u71 71),Z2083,Z2083⟩,⟨Z3017,Z7680,Z3017,Z3017⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4403,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1355,(R Z5312 u127 127),Z1355,Z1355⟩,⟨(R u45 Z2301 45),Z6430,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u80 Z712 80),(R (R Z4747 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1494 93),(R Z5652 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3498⟩,⟨⟨(R u84 Z1023 84),(R (R Z4932 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1761 u97 97),Z5988,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2777,(R Z7104 u71 71),Z2777,Z2777⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4154,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1224 u20 20),(R (R Z5043 u12 12) u76 76),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2171,Z6216,Z2171,Z2171⟩,Z3054⟩,⟨⟨Z465,Z4506,Z465,Z465⟩,⟨Z1382,Z5461,Z1382,Z1382⟩,⟨(R u45 Z2333 45),Z6476,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u80 Z818 80),Z4802,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1529 93),Z5739,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2579 49),Z6905,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3546⟩,⟨⟨(R u84 Z1040 84),(R (R Z4964 u12 12) u76 76),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u99 Z1846 99),(R Z6030 u71 71),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2844,(R Z7135 u71 71),Z2844,Z2844⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,(R (R Z4986 u12 12) u76 76),Z1119,Z1119⟩,⟨(R Z1948 u40 40),Z6082,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2958,Z7276,Z2958,Z2958⟩⟩,⟨⟨Z291,Z4243,Z291,Z291⟩,⟨Z1247,Z5120,Z1247,Z1247⟩,⟨(R u99 Z2224 99),(R Z6280 u119 119),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3092⟩,⟨⟨Z531,Z4682,Z531,Z531⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5531 u127 127),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2435,Z6542,Z2435,Z2435⟩,Z3373⟩,⟨⟨(R Z907 u20 20),(R Z4888 u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5810 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u84 Z2672 84),(R Z7043 u71 71),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4077 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,(R (R Z5005 u12 12) u76 76),Z1155,Z1155⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z6130 u71 71),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2989,Z7625,Z2989,Z2989⟩⟩,⟨⟨(R Z324 u39 39),(R Z4367 u127 127),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1322,Z5230,Z1322,Z1322⟩,⟨Z2271,Z6392,Z2271,Z2271⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4733 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z5579,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2514 113),Z6644,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3458⟩,⟨⟨(R u84 Z971 84),(R (R Z4915 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5954,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2754,(R Z7085 u71 71),Z2754,Z2754⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4110 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1201,(R (R Z5024 u12 12) u76 76),Z1201,Z1201⟩,⟨(R u109 Z2121 109),Z6180,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3028,(R Z7750 u119 119),Z3028,Z3028⟩⟩,⟨⟨(R u104 Z395 104),(R Z4418 u127 127),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1359,Z5422,Z1359,Z1359⟩,⟨(R u45 Z2310 45),Z6440,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z745 u16 16),Z4754,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5679 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2550 113),(R Z6694 u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3505⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z4936 u12 12) u76 76) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6004,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2782,(R Z7111 u71 71),Z2782,Z2782⟩,Z3793⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4174,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1229,(R (R Z5047 u12 12) u76 76),Z1229,Z1229⟩,⟨Z2178,Z6228,Z2178,Z2178⟩,Z3060⟩,⟨⟨Z479,Z4538,Z479,Z479⟩,⟨Z1386,Z5476,Z1386,Z1386⟩,⟨(R u45 Z2338 45),Z6484,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3320⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R Z4812 u127 127),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1533 93),Z5745,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2603 113),Z6920,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3572⟩,⟨⟨(R u29 Z1056 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u104 (R u99 Z1851 99) 104),Z6038,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨Z2853,(R Z7161 u71 71),Z2853,Z2853⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1857 104),Z6052,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2882 104),Z7185,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4186 u127 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1234 84),(R (R Z5052 u12 12) u76 76),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2185,Z6248,Z2185,Z2185⟩,Z3066⟩,⟨⟨Z502,Z4594,Z502,Z502⟩,⟨Z1406,(R Z5502 u127 127),Z1406,Z1406⟩,⟨(R u109 Z2361 109),Z6506,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4822,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5750,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6975,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3585⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4042,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1140,(R (R Z4991 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u104 Z1964 104),Z6096,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2973,Z7330,Z2973,Z2973⟩⟩,⟨⟨Z297,Z4314,Z297,Z297⟩,⟨(R u29 Z1261 29),Z5150,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2243,Z6354,Z2243,Z2243⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z559 u76 76),(R Z4706 u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1446,Z5540,Z1446,Z1446⟩,⟨(R u49 Z2491 49),Z6552,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3393⟩,⟨⟨(R u84 Z924 84),(R Z4902 u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1604 u127 127),(R Z5859 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2682 49),(R Z7056 u71 71),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4086 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1170,(R (R Z5010 u12 12) u76 76),Z1170,Z1170⟩,⟨(R u104 Z2067 104),(R Z6148 u71 71),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2996,(R Z7639 u119 119),Z2996,Z2996⟩⟩,⟨⟨Z356,Z4383,Z356,Z356⟩,⟨Z1332,Z5300,Z1332,Z1332⟩,⟨(R Z2290 u76 76),Z6408,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z694 u16 16),(R (R Z4739 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),Z5620,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2522,(R Z6660 u119 119),Z2522,Z2522⟩,Z3465⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1734,Z5968,Z1734,Z1734⟩,⟨Z2768,(R Z7095 u71 71),Z2768,Z2768⟩,Z3738⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R (R Z4119 u12 12) u76 76) u127 127),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1210,(R (R Z5036 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2151,Z6190,Z2151,Z2151⟩,⟨(R Z3046 u127 127),Z7846,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4458,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R Z5430 u127 127),Z1369,Z1369⟩,⟨(R u109 Z2323 109),Z6454,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u80 Z805 80),Z4761,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1506 29),(R Z5701 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2555 113),(R Z6741 u71 71),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3533⟩,⟨⟨(R u84 Z1032 84),(R (R Z4956 u12 12) u76 76),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6014 u119 119),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2792,(R Z7118 u71 71),Z2792,Z2792⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1096,(R (R (R Z4978 u12 12) u76 76) u127 127),Z1096,Z1096⟩,⟨(R u104 Z1862 104),Z6056,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2916,Z7220,Z2916,Z2916⟩⟩,⟨⟨Z262,Z4206,Z262,Z262⟩,⟨(R u84 Z1238 84),(R (R (R Z5056 u12 12) u76 76) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2189,Z6256,Z2189,Z2189⟩,Z3072⟩,⟨⟨(R Z507 u76 76),Z4611,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1410,(R Z5507 u127 127),Z1410,Z1410⟩,⟨(R u109 Z2365 109),Z6514,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4837 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z5757,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2652 u20 20),Z7017,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4054 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1145,(R (R Z4997 u12 12) u76 76),Z1145,Z1145⟩,⟨Z1969,(R Z6114 u71 71),Z1969,Z1969⟩,⟨Z2979,Z7390,Z2979,Z2979⟩⟩,⟨⟨Z303,Z4326,Z303,Z303⟩,⟨Z1304,Z5160,Z1304,Z1304⟩,⟨Z2248,Z6362,Z2248,Z2248⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z563 u76 76),(R Z4718 u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u84 Z1454 84),Z5547,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u49 Z2505 49),Z6564,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩,⟨⟨Z936,(R (R Z4907 u12 12) u76 76),Z936,Z936⟩,⟨(R u80 Z1638 80),Z5866,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2743,(R Z7062 u71 71),Z2743,Z2743⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4099 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1179,(R (R Z5015 u12 12) u76 76),Z1179,Z1179⟩,⟨(R u104 Z2075 104),(R (R Z6156 u71 71) u119 119),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3006,Z7671,Z3006,Z3006⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4394,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1349,(R Z5306 u127 127),Z1349,Z1349⟩,⟨(R u45 Z2297 45),Z6424,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3237⟩,⟨⟨(R u80 Z709 80),(R (R Z4744 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1491 93),Z5644,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),(R Z6674 u119 119),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3493⟩,⟨⟨(R u84 Z1020 84),(R (R Z4928 u12 12) u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1756,Z5982,Z1756,Z1756⟩,⟨Z2774,(R Z7101 u71 71),Z2774,Z2774⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4138,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1217,(R (R Z5040 u12 12) u76 76),Z1217,Z1217⟩,⟨Z2161,Z6210,Z2161,Z2161⟩,(R Z3050 u127 127)⟩,⟨⟨(R u65 Z446 65),Z4486,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z5449,Z1376,Z1376⟩,⟨(R u45 Z2330 45),Z6470,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 Z812 80),(R Z4767 u127 127),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1510 29),Z5718,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2575,(R Z6894 u71 71),Z2575,Z2575⟩,Z3540⟩,⟨⟨(R u84 Z1037 84),(R (R Z4961 u12 12) u76 76),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1834,Z6022,Z1834,Z1834⟩,⟨(R Z2810 u39 39),(R Z7130 u71 71),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3975 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z4982 u12 12) u76 76),Z1114,Z1114⟩,⟨(R Z1945 u40 40),Z6074,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2933 113),Z7231,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z270,Z4227,Z270,Z270⟩,⟨Z1242,Z5108,Z1242,Z1242⟩,⟨(R u99 Z2217 99),Z6272,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3086⟩,⟨⟨(R Z511 u76 76),Z4662,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1414,Z5522,Z1414,Z1414⟩,⟨(R u45 Z2394 45),Z6524,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3355⟩,⟨⟨Z901,Z4859,Z901,Z901⟩,⟨(R u29 Z1568 29),(R Z5801 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u84 Z2663 84),(R Z7040 u71 71),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4070 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1151,(R (R (R Z5001 u12 12) u76 76) u127 127),Z1151,Z1151⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6124 u71 71),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2986,Z7509,Z2986,Z2986⟩⟩,⟨⟨Z317,Z4358,Z317,Z317⟩,⟨Z1315,Z5184,Z1315,Z1315⟩,⟨(R Z2266 u12 12),Z6384,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4726 u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1470 29),Z5574,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),Z6636,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3454⟩,⟨⟨(R u84 Z967 84),(R (R Z4911 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1649 80),(R Z5871 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2750,(R Z7066 u71 71),Z2750,Z2750⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4105 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1198 u71 71) u119 119),(R (R Z5019 u12 12) u76 76),(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨(R u45 Z2084 45),Z6170,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,Z7685,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z390 80),Z4406,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1356,Z5418,Z1356,Z1356⟩,⟨(R u45 Z2303 45),Z6432,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u80 Z713 80),(R (R Z4748 u12 12) u76 76),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1495 93),Z5660,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3500⟩,⟨⟨(R u84 Z1024 84),(R (R Z4933 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1762 u97 97),Z5990,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2778,(R Z7105 u71 71),Z2778,Z2778⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4155,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1226 u20 20),(R (R Z5044 u12 12) u76 76),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2173,(R Z6218 u119 119),Z2173,Z2173⟩,Z3056⟩,⟨⟨Z466,(R Z4510 u127 127),Z466,Z466⟩,⟨Z1383,(R Z5463 u127 127),Z1383,Z1383⟩,⟨(R u45 Z2334 45),(R Z6478 u119 119),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u80 Z819 80),Z4803,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1530 93),(R Z5742 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2586 49),Z6906,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3547⟩,⟨⟨(R u84 Z1041 84),(R (R (R Z4965 u12 12) u76 76) u127 127),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u99 Z1848 99),Z6034,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u64 Z2845 64),(R Z7152 u71 71),(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1120,(R (R Z4987 u12 12) u76 76),Z1120,Z1120⟩,⟨(R Z1950 u40 40),Z6084,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2959,Z7285,Z2959,Z2959⟩⟩,⟨⟨Z293,Z4246,Z293,Z293⟩,⟨Z1251,Z5122,Z1251,Z1251⟩,⟨(R u99 Z2230 99),Z6284,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3093⟩,⟨⟨(R Z536 u12 12),Z4686,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5532,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6544,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3375⟩,⟨⟨(R u84 Z920 84),Z4898,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1582 93),Z5843,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u84 Z2673 84),(R Z7046 u71 71),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4078 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,(R (R Z5006 u12 12) u76 76),Z1158,Z1158⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z6132 u71 71),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2990,Z7630,Z2990,Z2990⟩⟩,⟨⟨(R Z325 u39 39),Z4374,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1323,Z5242,Z1323,Z1323⟩,⟨Z2274,Z6396,Z2274,Z2274⟩,(R u64 Z3169 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4734 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5580 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2515 113),Z6648,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3460⟩,⟨⟨(R u84 Z972 84),(R (R Z4916 u12 12) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5958 u71 71),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2756,(R Z7088 u71 71),Z2756,Z2756⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4111 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,(R (R Z5025 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u109 Z2122 109),Z6182,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3029,Z7761,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z396 80),Z4422,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1360,Z5424,Z1360,Z1360⟩,⟨(R u45 Z2312 45),Z6442,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z747 u16 16),Z4755,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),Z5695,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2551 113),(R Z6696 u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3506⟩,⟨⟨(R u84 Z1028 84),(R (R Z4952 u12 12) u76 76),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6006,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2783,(R Z7112 u71 71),Z2783,Z2783⟩,Z3794⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4175,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1230,(R (R Z5048 u12 12) u76 76),Z1230,Z1230⟩,⟨Z2180,Z6238,Z2180,Z2180⟩,Z3061⟩,⟨⟨(R Z481 u12 12),Z4542,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1388,Z5478,Z1388,Z1388⟩,⟨(R u45 Z2339 45),Z6486,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3324⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4815,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1534 93),(R Z5746 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6948,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3574⟩,⟨⟨(R u29 Z1057 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u99 Z1852 99),Z6040,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u64 Z2858 64),(R Z7165 u71 71),(R u64 Z2858 64),(R u64 Z2858 64)⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,Z6053,Z1858,Z1858⟩,⟨(R u104 Z2885 104),Z7186,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R (R Z244 u71 71) u101 101),(R Z4187 u127 127),(R (R Z244 u71 71) u101 101),(R (R Z244 u71 71) u101 101)⟩,⟨Z1235,(R (R (R Z5053 u12 12) u76 76) u127 127),Z1235,Z1235⟩,⟨Z2186,Z6250,Z2186,Z2186⟩,Z3067⟩,⟨⟨Z503,Z4602,Z503,Z503⟩,⟨Z1407,Z5503,Z1407,Z1407⟩,⟨(R u109 Z2362 109),Z6508,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4828,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5751 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2628,Z6977,Z2628,Z2628⟩,Z3589⟩⟩,⟨⟨⟨Z35,(R Z4046 u127 127),Z35,Z35⟩,⟨Z1142,(R (R Z4992 u12 12) u76 76),Z1142,Z1142⟩,⟨(R u104 Z1965 104),(R Z6102 u71 71),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2975,Z7340,Z2975,Z2975⟩⟩,⟨⟨Z298,Z4315,Z298,Z298⟩,⟨(R u93 Z1281 93),Z5153,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2244,Z6356,Z2244,Z2244⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z560 u76 76),Z4710,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u84 Z1448 84),(R Z5541 u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u49 Z2492 49),(R Z6554 u119 119),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3395⟩,⟨⟨(R u84 Z925 84),(R Z4903 u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1606,(R Z5861 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2714 113),(R Z7057 u71 71),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4087 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1172,(R (R (R Z5011 u12 12) u76 76) u127 127),Z1172,Z1172⟩,⟨(R u104 Z2070 104),(R Z6150 u71 71),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2997,Z7641,Z2997,Z2997⟩⟩,⟨⟨Z359,Z4385,Z359,Z359⟩,⟨Z1343,(R Z5302 u127 127),Z1343,Z1343⟩,⟨(R Z2291 u76 76),Z6410,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z4740 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5637 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),Z6662,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩,⟨⟨(R u84 Z1017 84),(R (R Z4924 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1735,Z5974,Z1735,Z1735⟩,⟨Z2769,(R Z7096 u71 71),Z2769,Z2769⟩,Z3741⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4122,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1211,(R (R Z5037 u12 12) u76 76),Z1211,Z1211⟩,⟨Z2156,Z6192,Z2156,Z2156⟩,⟨(R Z3047 u127 127),(R Z7849 u119 119),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z429,Z4462,Z429,Z429⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨(R u109 Z2324 109),Z6456,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u80 Z806 80),Z4764,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1507 29),Z5702,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2556 113),Z6822,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3534⟩,⟨⟨(R u84 Z1033 84),(R (R Z4957 u12 12) u76 76),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1818,(R Z6016 u119 119),Z1818,Z1818⟩,⟨Z2796,(R Z7121 u71 71),Z2796,Z2796⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,(R (R Z4979 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u104 Z1863 104),Z6059,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2921 113),Z7224,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z263,Z4210,Z263,Z263⟩,⟨(R u84 Z1239 84),Z5068,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2199,Z6266,Z2199,Z2199⟩,Z3080⟩,⟨⟨(R Z508 u76 76),Z4615,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1411,Z5512,Z1411,Z1411⟩,⟨(R u45 Z2383 45),Z6516,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4848 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),Z5797,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2653 u20 20),Z7028,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4055 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R (R Z4998 u12 12) u76 76),Z1146,Z1146⟩,⟨(R Z1975 u101 101),(R Z6118 u71 71),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2983,Z7498,Z2983,Z2983⟩⟩,⟨⟨Z305,Z4334,Z305,Z305⟩,⟨Z1307,Z5163,Z1307,Z1307⟩,⟨Z2253,Z6374,Z2253,Z2253⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z564,(R Z4719 u127 127),Z564,Z564⟩,⟨(R u84 Z1457 84),Z5554,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u113 Z2506 113),Z6630,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3422⟩,⟨⟨(R Z957 u20 20),(R (R Z4908 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5867 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2747,(R Z7063 u71 71),Z2747,Z2747⟩,Z3675⟩⟩,⟨⟨⟨Z87,(R (R Z4101 u12 12) u76 76),Z87,Z87⟩,⟨(R Z1195 u71 71),(R (R Z5016 u12 12) u76 76),(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u104 Z2076 104),(R Z6160 u71 71),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3009,Z7676,Z3009,Z3009⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4401,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1353,Z5310,Z1353,Z1353⟩,⟨(R u45 Z2298 45),Z6426,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u80 Z710 80),(R (R Z4745 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1492 93),(R Z5646 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R Z6676 u119 119),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3495⟩,⟨⟨(R u84 Z1021 84),(R (R Z4930 u12 12) u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1759 u97 97),Z5984,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2775,(R Z7102 u71 71),Z2775,Z2775⟩,Z3761⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4142,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1221,(R (R (R Z5041 u12 12) u76 76) u127 127),Z1221,Z1221⟩,⟨Z2164,Z6212,Z2164,Z2164⟩,(R Z3051 u127 127)⟩,⟨⟨(R u65 Z447 65),Z4498,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z5451,Z1380,Z1380⟩,⟨(R u45 Z2331 45),Z6472,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u80 Z813 80),Z4799,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1527 93),Z5721,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2576 49),(R Z6899 u71 71),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3542⟩,⟨⟨(R u84 Z1038 84),(R (R Z4962 u12 12) u76 76),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1838,Z6024,Z1838,Z1838⟩,⟨Z2840,(R Z7131 u71 71),Z2840,Z2840⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,(R (R Z4984 u12 12) u76 76),Z1116,Z1116⟩,⟨(R Z1946 u40 40),Z6078,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2942,(R Z7234 u119 119),Z2942,Z2942⟩⟩,⟨⟨Z281,Z4239,Z281,Z281⟩,⟨(R u84 Z1244 84),Z5110,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2219,Z6274,Z2219,Z2219⟩,Z3087⟩,⟨⟨Z512,Z4666,Z512,Z512⟩,⟨Z1417,Z5523,Z1417,Z1417⟩,⟨(R u45 Z2395 45),Z6526,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3357⟩,⟨⟨(R Z904 u20 20),Z4861,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1569 29),Z5804,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u84 Z2667 84),(R Z7041 u71 71),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4071 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1152,(R (R Z5002 u12 12) u76 76),Z1152,Z1152⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z6126 u71 71),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2987,Z7559,Z2987,Z2987⟩⟩,⟨⟨Z321,Z4362,Z321,Z321⟩,⟨Z1316,(R Z5186 u127 127),Z1316,Z1316⟩,⟨(R Z2268 u12 12),(R Z6386 u119 119),(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4730 u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),Z5577,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),(R Z6638 u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3455⟩,⟨⟨(R u84 Z968 84),(R (R Z4912 u12 12) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1654 u128 128),(R Z5872 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2751,(R Z7082 u71 71),Z2751,Z2751⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4106 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1199 u71 71) u119 119),(R (R (R Z5020 u12 12) u76 76) u127 127),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u109 Z2110 109),Z6172,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3021,Z7725,Z3021,Z3021⟩⟩,⟨⟨(R u104 Z392 104),Z4410,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1357,Z5419,Z1357,Z1357⟩,⟨(R u45 Z2304 45),(R Z6434 u119 119),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 Z3269 64)⟩,⟨⟨Z722,(R (R Z4749 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1496 93),Z5675,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),Z6684,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3501⟩,⟨⟨(R u84 Z1025 84),(R (R Z4934 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1763 u97 97),Z5992,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2780,(R Z7107 u71 71),Z2780,Z2780⟩,Z3773⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4162,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1227 u20 20),(R (R Z5045 u12 12) u76 76),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2176,(R Z6220 u119 119),Z2176,Z2176⟩,(R u64 Z3057 64)⟩,⟨⟨Z469,Z4518,Z469,Z469⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨(R u45 Z2336 45),(R Z6480 u119 119),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3317⟩,⟨⟨(R u80 Z823 80),Z4809,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1531 93),Z5743,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2588 49),Z6907,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3564⟩,⟨⟨Z1042,(R (R Z4966 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u104 (R u99 Z1849 99) 104),Z6035,(R u104 (R u99 Z1849 99) 104),(R u104 (R u99 Z1849 99) 104)⟩,⟨Z2847,(R Z7156 u71 71),Z2847,Z2847⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4011,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,(R (R Z4988 u12 12) u76 76),Z1121,Z1121⟩,⟨(R u104 Z1961 104),(R Z6086 u119 119),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2962,Z7307,Z2962,Z2962⟩⟩,⟨⟨Z294,Z4247,Z294,Z294⟩,⟨Z1254,Z5133,Z1254,Z1254⟩,⟨(R u99 Z2235 99),Z6288,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3094⟩,⟨⟨Z550,Z4694,Z550,Z550⟩,⟨Z1440,Z5533,Z1440,Z1440⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6546,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3382⟩,⟨⟨(R u84 Z921 84),Z4899,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1590 93),Z5844,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u84 Z2674 84),(R Z7047 u71 71),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4079 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,(R (R Z5007 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z6142 u71 71),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2991,Z7636,Z2991,Z2991⟩⟩,⟨⟨(R Z326 u39 39),Z4378,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1327,Z5253,Z1327,Z1327⟩,⟨Z2276,Z6402,Z2276,Z2276⟩,Z3183⟩,⟨⟨Z671,(R (R Z4736 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1484 93),Z5581,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2517 113),Z6654,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3462⟩,⟨⟨Z980,(R (R Z4917 u12 12) u76 76),Z980,Z980⟩,⟨Z1712,(R Z5960 u71 71),Z1712,Z1712⟩,⟨Z2757,(R Z7089 u71 71),Z2757,Z2757⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4114 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1204,(R (R Z5026 u12 12) u76 76),Z1204,Z1204⟩,⟨(R Z2133 u97 97),Z6184,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3033,Z7825,Z3033,Z3033⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z4442,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1362,Z5426,Z1362,Z1362⟩,⟨(R u109 Z2314 109),Z6444,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3273 64)⟩,⟨⟨(R Z748 u16 16),Z4757,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z5698,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),Z6704,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3527⟩,⟨⟨(R u84 Z1029 84),(R (R Z4953 u12 12) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6008,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2784,(R Z7113 u71 71),Z2784,Z2784⟩,Z3797⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4178,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1231,(R (R Z5049 u12 12) u76 76),Z1231,Z1231⟩,⟨Z2182,Z6242,Z2182,Z2182⟩,Z3062⟩,⟨⟨(R Z483 u12 12),Z4543,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1394,Z5496,Z1394,Z1394⟩,⟨(R u109 Z2356 109),Z6488,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩,⟨⟨(R u80 Z827 80),Z4816,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1535 93),Z5747,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2605 113),Z6956,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3575⟩,⟨⟨(R u93 Z1070 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1853 99),Z6046,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2863 u40 40),(R (R Z7168 u71 71) u119 119),(R Z2863 u40 40),(R Z2863 u40 40)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1091,(R (R Z4976 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1859,Z6054,Z1859,Z1859⟩,⟨(R (R Z2888 u119 119) u128 128),Z7202,(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨Z247,Z4198,Z247,Z247⟩,⟨Z1236,(R (R Z5054 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2187,Z6252,Z2187,Z2187⟩,(R u64 Z3069 64)⟩,⟨⟨Z504,Z4606,Z504,Z504⟩,⟨Z1408,(R Z5505 u127 127),Z1408,Z1408⟩,⟨(R u109 Z2363 109),Z6510,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4829,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5752 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2650 u20 20),Z6979,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4050 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1143,(R (R Z4993 u12 12) u76 76),Z1143,Z1143⟩,⟨(R u104 Z1966 104),(R Z6106 u71 71),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2976,Z7341,Z2976,Z2976⟩⟩,⟨⟨Z299,Z4318,Z299,Z299⟩,⟨(R u93 Z1287 93),(R Z5156 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2245,Z6358,Z2245,Z2245⟩,Z3102⟩,⟨⟨(R Z561 u76 76),Z4711,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1450 84),Z5544,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2496 49),(R Z6556 u119 119),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3399⟩,⟨⟨Z926,(R (R Z4904 u12 12) u76 76),Z926,Z926⟩,⟨(R u64 Z1624 64),Z5863,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2731 u101 101) u119 119),(R Z7058 u71 71),(R (R Z2731 u101 101) u119 119),(R (R Z2731 u101 101) u119 119)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4094 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1173,(R (R Z5012 u12 12) u76 76),Z1173,Z1173⟩,⟨(R u104 Z2072 104),(R Z6152 u71 71),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2999,(R Z7648 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z365,Z4386,Z365,Z365⟩,⟨Z1347,Z5303,Z1347,Z1347⟩,⟨(R Z2293 u76 76),Z6412,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3209⟩,⟨⟨Z696,(R (R Z4741 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1489 93),Z5640,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),Z6664,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩,⟨⟨(R u84 Z1018 84),(R (R Z4926 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1736,Z5978,Z1736,Z1736⟩,⟨Z2771,(R Z7097 u71 71),Z2771,Z2771⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,⟨Z1215,(R (R Z5038 u12 12) u76 76),Z1215,Z1215⟩,⟨Z2157,Z6194,Z2157,Z2157⟩,(R Z3048 u127 127)⟩,⟨⟨(R u65 Z434 65),(R Z4466 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u111 111),Z6466,(R (R u109 (R Z2328 u101 101) 109) u111 111),(R (R u109 (R Z2328 u101 101) 109) u111 111)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u80 Z807 80),Z4765,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1508 29),Z5705,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2557 113),Z6876,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3536⟩,⟨⟨(R u84 Z1034 84),(R (R Z4959 u12 12) u76 76),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1832,Z6018,Z1832,Z1832⟩,⟨Z2802,(R Z7122 u71 71),Z2802,Z2802⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R (R Z4980 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1924,Z6060,Z1924,Z1924⟩,⟨(R u113 Z2927 113),Z7225,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z267,Z4218,Z267,Z267⟩,⟨(R u84 Z1240 84),Z5093,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2210 u35 35),Z6268,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3081⟩,⟨⟨(R Z509 u76 76),(R Z4618 u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1412,Z5516,Z1412,Z1412⟩,⟨(R u45 Z2385 45),(R Z6520 u119 119),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3352⟩,⟨⟨Z883,Z4849,Z883,Z883⟩,⟨(R u29 Z1566 29),Z5799,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2654 u20 20),Z7029,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4062 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,(R (R Z4999 u12 12) u76 76),Z1147,Z1147⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z6120 u71 71),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2984,Z7499,Z2984,Z2984⟩⟩,⟨⟨Z308,Z4350,Z308,Z308⟩,⟨Z1309,Z5173,Z1309,Z1309⟩,⟨Z2254,Z6378,Z2254,Z2254⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4722,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1462 u76 76),Z5555,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2507 113),Z6632,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩,⟨⟨(R Z959 u20 20),(R (R Z4909 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1644 80),(R Z5868 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2748,(R (R Z7064 u71 71) u119 119),Z2748,Z2748⟩,Z3677⟩⟩,⟨⟨⟨Z88,(R (R Z4102 u12 12) u76 76),Z88,Z88⟩,⟨(R Z1196 u119 119),(R (R Z5017 u12 12) u76 76),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u104 Z2082 104),(R Z6162 u71 71),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3012,(R Z7678 u119 119),Z3012,Z3012⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4402,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1354,(R Z5311 u127 127),Z1354,Z1354⟩,⟨(R u45 Z2299 45),Z6428,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u80 Z711 80),(R (R Z4746 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1493 93),Z5647,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),Z6678,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3496⟩,⟨⟨(R u84 Z1022 84),(R (R Z4931 u12 12) u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1760 u97 97),Z5986,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2776,(R (R Z7103 u71 71) u119 119),Z2776,Z2776⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4146,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1223 u20 20),(R (R Z5042 u12 12) u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2170,Z6214,Z2170,Z2170⟩,Z3052⟩,⟨⟨Z459,Z4502,Z459,Z459⟩,⟨Z1381,Z5460,Z1381,Z1381⟩,⟨(R u45 Z2332 45),Z6474,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u80 Z817 80),Z4800,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1528 93),(R Z5724 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2577 49),Z6903,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3545⟩,⟨⟨(R u84 Z1039 84),(R (R Z4963 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u104 (R u99 Z1845 99) 104),(R Z6029 u71 71),(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨Z2841,(R (R Z7133 u71 71) u119 119),Z2841,Z2841⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,(R (R Z4985 u12 12) u76 76),Z1118,Z1118⟩,⟨(R Z1947 u40 40),Z6080,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2946,(R Z7253 u119 119),Z2946,Z2946⟩⟩,⟨⟨Z290,Z4242,Z290,Z290⟩,⟨(R u84 Z1245 84),Z5111,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u99 Z2223 99),(R Z6278 u119 119),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3088⟩,⟨⟨Z524,(R Z4670 u127 127),Z524,Z524⟩,⟨Z1420,Z5527,Z1420,Z1420⟩,⟨(R u45 Z2398 45),Z6528,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3359⟩,⟨⟨(R Z906 u20 20),Z4873,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1580 93),(R Z5806 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u84 Z2669 84),(R Z7042 u71 71),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4074 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,(R (R Z5003 u12 12) u76 76),Z1154,Z1154⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z6128 u71 71),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2988,Z7575,Z2988,Z2988⟩⟩,⟨⟨(R Z323 u39 39),(R Z4366 u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1321,Z5217,Z1321,Z1321⟩,⟨Z2269,Z6390,Z2269,Z2269⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4731 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z5578,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2512 113),(R Z6640 u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩,⟨⟨(R u84 Z969 84),(R (R Z4914 u12 12) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5953,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,(R Z7083 u71 71),Z2753,Z2753⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4107 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1200 u71 71) u119 119),(R (R Z5022 u12 12) u76 76),(R (R Z1200 u71 71) u119 119),(R (R Z1200 u71 71) u119 119)⟩,⟨(R u109 Z2115 109),Z6178,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3023,Z7748,Z3023,Z3023⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z4414,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨(R u45 Z2306 45),(R Z6436 u119 119),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3270 64)⟩,⟨⟨Z724,(R (R (R Z4750 u12 12) u76 76) u127 127),Z724,Z724⟩,⟨(R u93 Z1497 93),Z5676,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2549 113),(R Z6692 u119 119),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3503⟩,⟨⟨(R u84 Z1026 84),(R (R Z4935 u12 12) u76 76),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6002,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2781,(R Z7108 u71 71),Z2781,Z2781⟩,Z3774⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4170,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1228 84),(R (R (R Z5046 u12 12) u76 76) u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2177,Z6224,Z2177,Z2177⟩,(R u64 Z3059 64)⟩,⟨⟨Z478,Z4534,Z478,Z478⟩,⟨Z1385,Z5469,Z1385,Z1385⟩,⟨(R u45 Z2337 45),Z6482,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3319⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4810,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1532 93),Z5744,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2590 49),(R Z6913 u119 119),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3566⟩,⟨⟨(R u29 Z1044 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u99 Z1850 99) 104),Z6036,(R u104 (R u99 Z1850 99) 104),(R u104 (R u99 Z1850 99) 104)⟩,⟨(R u64 Z2849 64),(R (R Z7159 u71 71) u119 119),(R u64 Z2849 64),(R u64 Z2849 64)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,(R (R Z4989 u12 12) u76 76),Z1133,Z1133⟩,⟨(R u104 Z1962 104),(R Z6088 u119 119),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2965,Z7317,Z2965,Z2965⟩⟩,⟨⟨Z295,(R Z4250 u127 127),Z295,Z295⟩,⟨(R u29 Z1255 29),Z5144,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u111 111),Z6350,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3098⟩,⟨⟨Z555,Z4698,Z555,Z555⟩,⟨Z1443,Z5535,Z1443,Z1443⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6548,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3385⟩,⟨⟨(R u84 Z922 84),(R Z4900 u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1591 93),(R Z5846 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2675,(R Z7054 u71 71),Z2675,Z2675⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4082 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z5008 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z6144 u71 71),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2993,Z7637,Z2993,Z2993⟩⟩,⟨⟨Z353,Z4381,Z353,Z353⟩,⟨Z1328,Z5280,Z1328,Z1328⟩,⟨Z2280,Z6404,Z2280,Z2280⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z692 u16 16),(R (R Z4737 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5583 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2519 113),Z6656,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3463⟩,⟨⟨Z981,(R (R Z4918 u12 12) u76 76),Z981,Z981⟩,⟨Z1723,Z5962,Z1723,Z1723⟩,⟨Z2762,(R (R Z7091 u71 71) u119 119),Z2762,Z2762⟩,Z3729⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4115 u12 12) u76 76),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1205,(R (R Z5027 u12 12) u76 76),Z1205,Z1205⟩,⟨Z2136,Z6186,Z2136,Z2136⟩,⟨Z3034,Z7835,Z3034,Z3034⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z4450,(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1363,Z5427,Z1363,Z1363⟩,⟨(R u109 Z2316 109),Z6450,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3274 64)⟩,⟨⟨Z750,Z4758,Z750,Z750⟩,⟨(R u29 Z1502 29),Z5699,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),Z6724,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3528⟩,⟨⟨(R u84 Z1030 84),(R (R Z4954 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6010,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2785,(R Z7115 u71 71),Z2785,Z2785⟩,Z3799⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4182,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1232 84),(R (R (R Z5050 u12 12) u76 76) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2183,Z6244,Z2183,Z2183⟩,(R u64 Z3063 64)⟩,⟨⟨Z491,Z4546,Z491,Z491⟩,⟨Z1395,Z5499,Z1395,Z1395⟩,⟨(R u109 Z2358 109),Z6494,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3326⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4817,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1536 93),Z5748,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6959,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3581⟩,⟨⟨(R u93 Z1076 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1855 104),Z6048,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u104 Z2878 104),Z7174,(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24969 ok24969)
