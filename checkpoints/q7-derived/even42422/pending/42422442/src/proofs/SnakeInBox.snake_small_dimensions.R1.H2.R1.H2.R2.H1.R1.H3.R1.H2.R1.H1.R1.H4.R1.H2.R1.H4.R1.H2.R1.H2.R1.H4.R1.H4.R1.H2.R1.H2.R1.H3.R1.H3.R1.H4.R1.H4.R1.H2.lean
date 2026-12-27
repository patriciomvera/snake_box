import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s16451 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 138550143057998) (lf 1106053) (lf 1106053)) (node (lf 57729259986953) (lf 13288128520) (lf 57729259986953) (lf 57729259986953)) (lf 140203773452463) (lf 1135023665269669972)) (node (node (lf 1006739465) (lf 9298276005921082507318) (lf 1006739465) (lf 1006739465)) (lf 64327135043605) (lf 140204310323415) (lf 1144046257217454108)) (node (node (lf 8486322021408760414342) (lf 1144046261109768278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6510338135) (lf 3440927) (lf 16107552936)) (node (node (lf 135252212596902) (lf 138004547862550) (lf 135252212596902) (lf 135252212596902)) (lf 16040911047) (lf 1135014318951071772) (lf 963870387358842934))) (node (node (node (lf 1409359877) (lf 138554572652668) (lf 1409359877) (lf 1409359877)) (node (lf 59928551710789) (lf 7674485122781442850828) (lf 59928551710789) (lf 59928551710789)) (lf 16443662547) (lf 138554572562556)) (node (node (lf 1286299) (lf 1135039060915486792) (lf 1286299) (lf 1286299)) (lf 2040023) (lf 16712114409) (lf 810743601041932318)) (node (node (lf 130303739125925) (lf 137998104625160) (lf 130303739125925) (lf 130303739125925)) (lf 1843423) (lf 3162439) (lf 1008916278968844360)) (node (node (lf 1400987) (lf 16846028880) (lf 1400987) (lf 1400987)) (lf 136905372803301) (lf 138551552704636) (lf 16107536462))) (node (node (node (lf 4765048839) (lf 9371900851529957670964) (lf 4765048839) (lf 4765048839)) (node (lf 8707854109071898132620) (lf 127556503011396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104933028053) (lf 95669055619100)) (node (node (lf 1843359) (lf 1117024662674407500) (lf 1843359) (lf 1843359)) (lf 1810643) (lf 8523800687) (lf 9371846796239801221150)) (node (node (lf 1071961176664260750) (lf 138004682096648) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1990819) (lf 3318163) (lf 1008922876038611028)) (node (node (lf 17114325151) (lf 1130537660042870852) (lf 17114325151) (lf 17114325151)) (lf 16040943819) (lf 136351120121976) (lf 139654084264062))) (node (node (node (lf 112711552835717) (lf 8265060179407863906358) (lf 112711552835717) (lf 112711552835717)) (lf 53331750395977) (lf 69827109511223) (lf 8265042150715703230492)) (node (node (lf 99517413499013) (lf 1144052852273938510) (lf 99517413499013) (lf 99517413499013)) (lf 8389402717) (lf 991329) (lf 1135039058096914462)) (node (node (lf 11363716796102272647188) (lf 16845488142) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 16443547845) (lf 3342711) (lf 1144050656069271672)) (node (node (lf 8412670172895966150788) (lf 1130537660848177232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104396091565) (lf 1135017070347386952) (lf 1116992774823936054)))) (node (node (node (node (lf 1597573) (lf 1135023666007867476) (lf 1597573) (lf 1597573)) (node (lf 57729796874249) (lf 891820483057057800) (lf 57729796874249) (lf 57729796874249)) (lf 132507192107241) (lf 131955758227542)) (node (node (lf 106505) (lf 9371864833728054919240) (lf 106505) (lf 106505)) (lf 1098999269653364932) (lf 9372063017957968363702) (lf 94569275572254)) (node (node (lf 127554691580068) (lf 1117024664016584800) (lf 127554691580068) (lf 127554691580068)) (lf 6376054863) (lf 3162407) (lf 954862088324022324)) (node (node (lf 1564861) (lf 16845684774) (lf 1564861) (lf 1564861)) (lf 15503777959) (lf 1008913529518686238) (lf 1135007173199233078))) (node (node (node (lf 4630683653) (lf 1144052855495180412) (lf 4630683653) (lf 4630683653)) (node (lf 100344827885064449117683724) (lf 7674737324360576057356) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9224480056519836713138) (lf 1135043456478969976)) (node (node (lf 1279072873654468628) (lf 9372081006510169096264) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 16711852233) (lf 2072827) (lf 131953073569822)) (node (node (lf 846771849111306380) (lf 137999849668616) (lf 846771849111306380) (lf 846771849111306380)) (lf 106994141370981130044981282) (lf 3457357) (lf 1144024267790205000)) (node (node (lf 12685058221) (lf 16846323828) (lf 12685058221) (lf 12685058221)) (lf 136905372803241) (lf 123156846370912) (lf 1144030865128407124))) (node (node (node (lf 1188989884648439812) (lf 9298167918430513791028) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61028197556295) (lf 134153707094086) (lf 61028197556295) (lf 61028197556295)) (lf 136905641074869) (lf 131952939335708)) (node (node (lf 319523) (lf 9372081008709192351820) (lf 319523) (lf 319523)) (lf 1827027) (lf 1148555360443678910) (lf 8265096195010743402526)) (node (node (lf 3691421747) (lf 85221546557452) (lf 3691421747) (lf 3691421747)) (lf 7852597349) (lf 3162467) (lf 1144030864859971668)) (node (node (lf 1614019) (lf 1130517868967493702) (lf 1614019) (lf 1614019)) (lf 68726792478797) (lf 1135006073083625524) (lf 918833291707646004))) (node (node (node (lf 918828891447050372) (lf 8265096208204882935862) (lf 918828891447050372) (lf 918828891447050372)) (lf 132505178579145) (lf 113038991888536552793096246) (lf 7896125283639350624284)) (node (node (lf 8412526040113556504708) (lf 9371954912317672259668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6241820701) (lf 3482023) (lf 11678351528)) (node (node (lf 134153036538034) (lf 936833944174329870) (lf 134153036538034) (lf 134153036538034)) (lf 1892455) (lf 3391869) (lf 11678351438)) (node (node (lf 98531217821732469624815622) (lf 1130537662458789992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 130307497500845) (lf 131955087138892) (lf 109962840358984)))) (node (node (node (node (lf 1597575) (lf 1117010367009980502) (lf 1597575) (lf 1597575)) (node (lf 128107132035269) (lf 1107993268392067080) (lf 128107132035269) (lf 128107132035269)) (lf 1085498367919587536) (lf 131956429316192)) (node (node (lf 14161436819) (lf 9150539933640156676168) (lf 14161436819) (lf 14161436819)) (lf 12618104422856248672278) (lf 9372058511608756486326) (lf 95669055635486)) (node (node (lf 1400875) (lf 9372063005305799114848) (lf 1400875) (lf 1400875)) (lf 6375989279) (lf 3359031) (lf 1144013272673927220)) (node (node (lf 2056381) (lf 1130512369261789222) (lf 2056381) (lf 2056381)) (lf 13282196222757368004680) (lf 109964250382408) (lf 1117002670294368328))) (node (node (node (lf 1105927) (lf 8265042163909842763828) (lf 1105927) (lf 1105927)) (node (lf 130305886871693) (lf 7674737325460087685134) (lf 130305886871693) (lf 130305886871693)) (lf 66528305913909) (lf 1144052854756982908)) (node (node (lf 1302559) (lf 1135019264605536332) (lf 1302559) (lf 1302559)) (lf 1843401) (lf 2072701) (lf 7822230222052832739358)) (node (node (lf 8707709974640019669132) (lf 138001863180296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1876163) (lf 3424597) (lf 131955086917708)) (node (node (lf 16980091053) (lf 891820486613844036) (lf 16980091053) (lf 16980091053)) (lf 9150666052579048063144) (lf 136350985904248) (lf 1135024765385277526))) (node (node (node (lf 11476787339) (lf 1144046258828066868) (lf 11476787339) (lf 11476787339)) (node (lf 100949364644900102929432590) (lf 7674737355146901635140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9298276040563618513108) (lf 1008901984512376860)) (node (node (lf 1466531) (lf 1144031961552699470) (lf 1466531) (lf 1466531)) (lf 2056403) (lf 8523849849) (lf 9371900839435329765406)) (node (node (lf 12282388627) (lf 936833944040112140) (lf 12282388627) (lf 12282388627)) (lf 6778560549) (lf 3228009) (lf 131956429095008)) (node (node (lf 46734412161093) (lf 1130534361642156102) (lf 46734412161093) (lf 46734412161093)) (lf 132507057873069) (lf 131953610481718) (lf 131953476354100))) (node (node (node (lf 5301854223) (lf 9150548930943806783542) (lf 5301854223) (lf 5301854223)) (lf 131956429430988) (lf 140204444672231) (lf 8265105201110486532124)) (node (node (lf 100617059377319) (lf 9372062998708729348180) (lf 100617059377319) (lf 100617059377319)) (lf 16980386013) (lf 3326231) (lf 123156846411872)) (node (node (lf 1396146124410372118) (lf 1071941932995690510) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 7449927719) (lf 107213927710748) (lf 136351120195704)) (node (node (lf 8486466154191170060422) (lf 1130538762775740532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8855504637150434525356) (lf 117660831105102) (lf 954875282866208844)))) (node (node (node (node (lf 1597587) (lf 1117015864568119392) (lf 1597587) (lf 1597587)) (node (lf 5302231115) (lf 1107994367903711240) (lf 5302231115) (lf 5302231115)) (lf 132507124957392) (lf 1144037461594194016)) (node (node (lf 10256777044238822162438) (lf 9150593976835685220424) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 14430150857) (lf 8121131113) (lf 131952939352094)) (node (node (lf 11745452171) (lf 1144052859924365436) (lf 11745452171) (lf 11745452171)) (lf 17114587295) (lf 3547567) (lf 918844286421270600)) (node (node (lf 2056383) (lf 1130533259983028262) (lf 2056383) (lf 2056383)) (lf 132506789404873) (lf 123158389915744) (lf 131955086950476))) (node (node (node (lf 4764803079) (lf 131953475567668) (lf 4764803079) (lf 4764803079)) (node (lf 130306960629957) (lf 114360215797796) (lf 130306960629957) (lf 130306960629957)) (lf 136905641320629) (lf 1008898685977493532)) (node (node (lf 10551960965571011592206) (lf 1080981572004003916) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 761939) (lf 1139548161054703804) (lf 9297969747952281223198)) (node (node (lf 131403384938639) (lf 138002668584968) (lf 131403384938639) (lf 131403384938639)) (lf 1892547) (lf 3539287) (lf 117659019165774)) (node (node (lf 12819292319) (lf 1130531062973005892) (lf 12819292319) (lf 12819292319)) (lf 9150666052578913616040) (lf 139651064365182) (lf 1135030262943416416))) (node (node (node (lf 95118293049483) (lf 8265042165009354391606) (lf 95118293049483) (lf 95118293049483)) (node (lf 5436465229) (lf 9076734940747651481668) (lf 5436465229) (lf 5436465229)) (lf 9298262528114529304756) (lf 8264952078723155656732)) (node (node (lf 95119098552453) (lf 138554572243022) (lf 95119098552453) (lf 95119098552453)) (lf 9224371956932425629850) (lf 1040481) (lf 9150593953745941037086)) (node (node (lf 1482805) (lf 1130538755796418572) (lf 1482805) (lf 1482805)) (lf 15638241445) (lf 3482023) (lf 136355549347960)) (node (node (lf 8412670172896167502018) (lf 1130531063778312272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104396091621) (lf 963880284506996808) (lf 100067235708982))) (node (node (node (lf 95667109314694) (lf 9371954895824997842998) (lf 95667109314694) (lf 95667109314694)) (lf 16309215443) (lf 136905775440055) (lf 9150593952646429409308)) (node (node (lf 127005875314855) (lf 9298167937122211463254) (lf 127005875314855) (lf 127005875314855)) (lf 16980353229) (lf 3473693) (lf 98967724818484)) (node (node (lf 135802505322663) (lf 2056214) (lf 135802505322663) (lf 135802505322663)) (lf 16577798375) (lf 1008913529384468508) (lf 131953476337716)) (node (node (lf 57729259987013) (lf 9529573384) (lf 57729259987013) (lf 57729259987013)) (lf 140203907735783) (lf 139651063988302) (lf 1135019267961356364))))) (node (node (node (node (node (lf 1138821) (lf 1008922876441264212) (lf 1138821) (lf 1138821)) (node (lf 57729796874309) (lf 13959299080) (lf 57729796874309) (lf 57729796874309)) (lf 1144046262788374758) (lf 1135023667417153620)) (node (node (lf 122893) (lf 9372062982216054931510) (lf 122893) (lf 122893)) (lf 12544308438262509879364) (lf 140204310323383) (lf 9298275991627431346204)) (node (node (lf 8486322024707295297670) (lf 9298276023513268551766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6510338127) (lf 3473695) (lf 138550143418492)) (node (node (lf 135252682399910) (lf 138004682096662) (lf 135252682399910) (lf 135252682399910)) (lf 16040911015) (lf 1144021518205829148) (lf 1008906383632629814))) (node (node (node (lf 2483101701) (lf 139654084280446) (lf 2483101701) (lf 2483101701)) (node (lf 59928820162629) (lf 936825693675880460) (lf 59928820162629) (lf 59928820162629)) (lf 16443662515) (lf 138554572824700)) (node (node (lf 1302683) (lf 1144046260170244168) (lf 1302683) (lf 1302683)) (lf 15101239497) (lf 136905708437736) (lf 900815593589506078)) (node (node (lf 103915460010125) (lf 85221680726024) (lf 103915460010125) (lf 103915460010125)) (lf 1843421) (lf 3293511) (lf 131954818482248)) (node (node (lf 2056363) (lf 16846225512) (lf 2056363) (lf 2056363)) (lf 132506789388457) (lf 139651064332414) (lf 136350985551950))) (node (node (node (lf 11208351879) (lf 9150548929844295155764) (lf 11208351879) (lf 11208351879)) (node (lf 8707854107422429315212) (lf 134153572876356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104933028021) (lf 918828892453175324)) (node (node (lf 1843357) (lf 1135039061183922252) (lf 1843357) (lf 1843357)) (lf 1810635) (lf 14093884496544902529118) (lf 9298077834343338311710)) (node (node (lf 1071961176664227982) (lf 138005084798984) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8929278100447367282850) (lf 3375457) (lf 131955623788628)) (node (node (lf 1144019320927797406) (lf 1107993270875504708) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16040943787) (lf 954862087988478004) (lf 1144050656337707128))) (node (node (node (lf 112711552966797) (lf 1008906378532208694) (lf 112711552966797) (lf 112711552966797)) (lf 5436448841) (lf 66528440148023) (lf 1080973872201269276)) (node (node (lf 125906229502117) (lf 9150548947436481200212) (lf 125906229502117) (lf 125906229502117)) (lf 6510321693) (lf 3187075) (lf 9298275992726942973982)) (node (node (lf 134702322573477) (lf 882790748645785614) (lf 134702322573477) (lf 134702322573477)) (lf 16443547813) (lf 3449251) (lf 1144052855092527228)) (node (node (lf 1630279) (lf 1107999867945271376) (lf 1630279) (lf 1630279)) (lf 132507057627309) (lf 1144024269602144328) (lf 1135007173333450806)))) (node (node (node (node (lf 1138823) (lf 1144030865262624852) (lf 1138823) (lf 1138823)) (node (lf 114912455614661) (lf 936856480001851400) (lf 114912455614661) (lf 114912455614661)) (lf 132507192107217) (lf 1135024764781297750)) (node (node (lf 663565) (lf 131954817744968) (lf 663565) (lf 663565)) (lf 1761367) (lf 9372063017957968232630) (lf 918826693564137502)) (node (node (lf 127554691580068) (lf 1135039062526099552) (lf 127554691580068) (lf 127554691580068)) (lf 8523604055) (lf 3309863) (lf 1008905283852566580)) (node (node (lf 1548467) (lf 882796796832153638) (lf 1548467) (lf 1548467)) (lf 66527500738633) (lf 131954482855966) (lf 1144014372453990454))) (node (node (node (lf 11074117765) (lf 8264961099116549947444) (lf 11074117765) (lf 11074117765)) (node (lf 100344827939109294114947084) (lf 8560226075896518934540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007157) (lf 1135043458626453624)) (node (node (lf 1279072873654468620) (lf 963882476215320652) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1745097) (lf 2089211) (lf 1116988375703683102)) (node (node (lf 1062952877763674276) (lf 1269768) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1892581) (lf 3359055) (lf 954875282463555660)) (node (node (lf 12685058205) (lf 16846340214) (lf 12685058205) (lf 12685058205)) (lf 132506789159081) (lf 123158389948512) (lf 1008923975818674262))) (node (node (node (lf 9597722763) (lf 9371954894725486215220) (lf 9597722763) (lf 9597722763)) (node (lf 61029271330887) (lf 135253218738246) (lf 61029271330887) (lf 61029271330887)) (lf 139104664461525) (lf 1116987276057837596)) (node (node (lf 1351843) (lf 1008923970718318670) (lf 1351843) (lf 1351843)) (lf 1827019) (lf 1148555360443547838) (lf 1080980469405351966)) (node (node (lf 12282405043) (lf 10403020812) (lf 12282405043) (lf 12282405043)) (lf 7047258181) (lf 3342691) (lf 1008923975550238806)) (node (node (lf 1630403) (lf 1130531063107223622) (lf 1630403) (lf 1630403)) (lf 1639370194860933196) (lf 1144021519816441908) (lf 98967724081204))) (node (node (node (lf 918828892453707914) (lf 1080980471015964726) (lf 918828892453707914) (lf 918828892453707914)) (lf 132506252353741) (lf 140204444672243) (lf 8265060165114212745244)) (node (node (lf 1368103) (lf 1117024663211278420) (lf 1368103) (lf 1368103)) (lf 6241755165) (lf 3211529) (lf 98967590600756)) (node (node (lf 134152566751396) (lf 1130517865209397262) (lf 134152566751396) (lf 134152566751396)) (lf 7449944167) (lf 3416479) (lf 117659422523478)) (node (node (lf 1035945575462789314) (lf 1130537662727225452) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104127393965) (lf 1117004870861127756) (lf 1008916279371497544)))) (node (node (node (node (lf 1204363) (lf 1135024765519495254) (lf 1204363) (lf 1204363)) (node (lf 15638077641) (lf 936857579513495560) (lf 15638077641) (lf 15638077641)) (lf 132507124990184) (lf 1117015865977405536)) (node (node (lf 115460667555987) (lf 8265105225299742343240) (lf 115460667555987) (lf 115460667555987)) (lf 16577650887) (lf 2039929) (lf 954857689606422558)) (node (node (lf 11745468587) (lf 9372081019704308629600) (lf 11745468587) (lf 11745468587)) (lf 17114603743) (lf 3424567) (lf 918834390816620598)) (node (node (lf 1564851) (lf 936839992360697894) (lf 1564851) (lf 1564851)) (lf 1621361843598311496) (lf 112163273637964) (lf 1144024268058640456))) (node (node (node (lf 1006706695) (lf 8265060178308352278580) (lf 1006706695) (lf 1006706695)) (node (lf 130306155323589) (lf 9076734911060837531662) (lf 130306155323589) (lf 130306155323589)) (lf 68727329169461) (lf 1144052856904466556)) (node (node (lf 1288046537603203086) (lf 8265096220299510841420) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 2040033) (lf 8389566573) (lf 8264952079822667284510)) (node (node (lf 1062952877763625100) (lf 108862053597192) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1876131) (lf 3539285) (lf 1117004869049188428)) (node (node (lf 16980091037) (lf 1130512371275055172) (lf 16980091037) (lf 16980091037)) (lf 8855486620552901755048) (lf 136352529481848) (lf 1144031964640034902))) (node (node (node (lf 7453250302387237781643) (lf 9298276004821570879540) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1712209) (lf 8560181070686570725444) (lf 1712209) (lf 1712209)) (lf 9298276040563618513076) (lf 131953073553436)) (node (node (lf 1351717) (lf 131956428505166) (lf 1351717) (lf 1351717)) (lf 1728667) (lf 8523849825) (lf 8265105202209998159902)) (node (node (lf 16308953267) (lf 1130517865075179532) (lf 16308953267) (lf 16308953267)) (lf 15906709733) (lf 3309929) (lf 1117015864165466208)) (node (node (lf 97926681079912863791333380) (lf 1130537660177088582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127639757) (lf 1116999922186387510) (lf 1116991675312308276))) (node (node (node (lf 96217938911371) (lf 1080987068085829686) (lf 96217938911371) (lf 96217938911371)) (lf 131956429430984) (lf 140204444672215) (lf 1080981568782778396)) (node (node (lf 96218610196615) (lf 9372081013107238862932) (lf 96218610196615) (lf 96218610196615)) (lf 15101304989) (lf 3375389) (lf 16107536552)) (node (node (lf 1396180759362289702) (lf 1130534357884059662) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 7986798663) (lf 107214061928476) (lf 138550143451260)) (node (node (lf 1035945575395639430) (lf 639588113840177160) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1957999) (lf 123158389325902) (lf 1008918478394753100)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135030263077634144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772262603) (lf 1044949469739221000) (lf 15772262603) (lf 15772262603)) (lf 132506990739664) (lf 1144037463741677664)) (node (node (lf 1269787) (lf 9298167929425630068808) (lf 1269787) (lf 1269787)) (lf 1761493) (lf 136905775554793) (lf 1116987276192055326)) (node (node (lf 15772016811) (lf 9372081032898448162936) (lf 15772016811) (lf 15772016811)) (lf 1144037465621446814) (lf 3178821) (lf 109962437705800)) (node (node (lf 1466539) (lf 1130534359494672422) (lf 1466539) (lf 1466539)) (lf 132506789404841) (lf 16107724968) (lf 1144026467081896012))) (node (node (node (lf 2617368583) (lf 1135006070466002996) (lf 2617368583) (lf 2617368583)) (node (lf 130305886822541) (lf 134151425392676) (lf 130305886822541) (lf 130305886822541)) (lf 139104664576213) (lf 131952670900252)) (node (node (lf 14966579343) (lf 9371909871923351961676) (lf 14966579343) (lf 14966579343)) (lf 761931) (lf 1139548161054572732) (lf 9371756724247253647390)) (node (node (lf 855780147877691534) (lf 138004279394312) (lf 855780147877691534) (lf 855780147877691534)) (lf 1990891) (lf 3359067) (lf 123156577386574)) (node (node (lf 17114325175) (lf 1130533261996294212) (lf 17114325175) (lf 17114325175)) (lf 7449976939) (lf 112163273687116) (lf 1144037462198173792))) (node (node (node (lf 112711552835723) (lf 1080973873946099766) (lf 112711552835723) (lf 112711552835723)) (node (lf 53331750412361) (lf 8560226107782356140102) (lf 53331750412361) (lf 53331750412361)) (lf 9298276040562678857908) (lf 1080962877084827676)) (node (node (lf 125905692598437) (lf 139654083887182) (lf 125905692598437) (lf 125905692598437)) (lf 1810525) (lf 8389599329) (lf 9298167906335885885470)) (node (node (lf 1387137825643986964) (lf 738675560569667598) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16443613413) (lf 3178869) (lf 138554572603516)) (node (node (lf 7822338331541218279556) (lf 1062963871671484496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507057823949) (lf 1008916280780783688) (lf 963870387493060662))) (node (node (node (lf 95668115988618) (lf 1117024661198012470) (lf 95668115988618) (lf 95668115988618)) (lf 8929188018558074372242) (lf 136905775308983) (lf 9298167905236374257692)) (node (node (lf 100617059360903) (lf 9371954913417183887446) (lf 100617059360903) (lf 100617059360903)) (lf 14832738461) (lf 3522845) (lf 109962841096264)) (node (node (lf 104465887019174) (lf 107762541953046) (lf 104465887019174) (lf 104465887019174)) (lf 15638257863) (lf 131954482839580) (lf 1116991675178090548)) (node (node (lf 40136939708425) (lf 936826793187459080) (lf 40136939708425) (lf 40136939708425)) (lf 132507192058031) (lf 963886881576763476) (lf 123156980039758))))) (node (node (node (node (node (lf 1204357) (lf 131955623837780) (lf 1204357) (lf 1204357)) (node (lf 44535120437257) (lf 15570108424) (lf 44535120437257) (lf 44535120437257)) (lf 1080995317913796782) (lf 1144030866671910996)) (node (node (lf 122889) (lf 9372080996614564446262) (lf 122889) (lf 122889)) (lf 12544308438262509879316) (lf 140204310192311) (lf 9372062967922403770396)) (node (node (lf 128104447402149) (lf 9372062999808240975958) (lf 128104447402149) (lf 128104447402149)) (lf 8523620447) (lf 3195173) (lf 139649655046270)) (node (node (lf 1107989974220161190) (lf 882795697320525860) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16577781959) (lf 107212987547678) (lf 131953610555446))) (node (node (node (lf 4630585349) (lf 1135043457217167480) (lf 4630585349) (lf 4630585349)) (node (lf 44535388872717) (lf 7674593209172499939340) (lf 44535388872717) (lf 44535388872717)) (lf 16577880275) (lf 139654084190334)) (node (node (lf 1269907) (lf 9298276015816687157320) (lf 1269907) (lf 1269907)) (lf 16711950549) (lf 1024123) (lf 954858789118050334)) (node (node (lf 130304812884133) (lf 16844488712) (lf 130304812884133) (lf 130304812884133)) (lf 1843409) (lf 3342663) (lf 1117002670025932872)) (node (node (lf 2056347) (lf 16846258284) (lf 2056347) (lf 2056347)) (lf 136904835899561) (lf 11678351523) (lf 139649520484430))) (node (node (node (lf 13355835527) (lf 1080987067951611956) (lf 13355835527) (lf 13355835527)) (node (lf 61028331806791) (lf 114362497499206) (lf 61028331806791) (lf 61028331806791)) (lf 136905641205973) (lf 963864888726962204)) (node (node (lf 15033680028) (lf 1144046260438679628) (lf 15033680028) (lf 15033680028)) (lf 2056413) (lf 140204310388959) (lf 1116979577060179998)) (node (node (lf 8781505959233624260750) (lf 138005219033096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1876069) (lf 3408225) (lf 1117009267095699540)) (node (node (lf 565315) (lf 1130538759554515012) (lf 565315) (lf 565315)) (lf 9224444023324234301610) (lf 1008913530995081268) (lf 1144052855360962684))) (node (node (node (lf 774704907278172292) (lf 1116992771199713334) (lf 774704907278172292) (lf 774704907278172292)) (lf 6510223437) (lf 65428660084791) (lf 9150485866255372320796)) (node (node (lf 8412490009117514285188) (lf 9150593983432754987092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6241820749) (lf 3350935) (lf 9372062969021915398174)) (node (node (lf 103366241173668) (lf 1130511268139532302) (lf 103366241173668) (lf 103366241173668)) (lf 15369543845) (lf 3187075) (lf 98967724851252)) (node (node (lf 47834058006599) (lf 1130533264412213352) (lf 47834058006599) (lf 47834058006599)) (lf 139104127590605) (lf 1008918477656555596) (lf 1144014372588208182)))) (node (node (node (node (lf 1204359) (lf 1008923975952891990) (lf 1204359) (lf 1204359)) (node (lf 14027399367) (lf 1044942872669356040) (lf 14027399367) (lf 14027399367)) (lf 132507192074449) (lf 1144031966183538774)) (node (node (lf 663561) (lf 1117002666804363336) (lf 663561) (lf 663561)) (lf 65426780905495) (lf 9150697582724241866934) (lf 1008898686111711262)) (node (node (lf 15570641062) (lf 1144046261780856928) (lf 15570641062) (lf 15570641062)) (lf 6376054815) (lf 3326247) (lf 1116991674909655092)) (node (node (lf 1548459) (lf 1130511269750145062) (lf 1548459) (lf 1548459)) (lf 1621361843598311524) (lf 1144021518340046878) (lf 1008916279237279816))) (node (node (node (lf 13221601413) (lf 1080963978207084596) (lf 13221601413) (lf 13221601413)) (node (lf 100344827939109294114897932) (lf 9076734909961325903884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727597867093) (lf 1144050655733727352)) (node (node (lf 14832345229) (lf 131955086180428) (lf 14832345229) (lf 14832345229)) (lf 2040021) (lf 2056435) (lf 1135002774213197854)) (node (node (lf 1062944631225090188) (lf 2056200) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1925349) (lf 3457359) (lf 963882481718313036)) (node (node (lf 16980091061) (lf 891820483057057819) (lf 16980091061) (lf 16980091061)) (lf 136904835670185) (lf 16107536547) (lf 131955758039126))) (node (node (node (lf 11476770955) (lf 1117024661063794740) (lf 11476770955) (lf 11476770955)) (node (lf 100948774286038799349235726) (lf 134155988795496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104664461493) (lf 1144008873822109724)) (node (node (lf 1368227) (lf 131955757334606) (lf 1368227) (lf 1368227)) (lf 2056415) (lf 1148555359906676926) (lf 9150539910550412492830)) (node (node (lf 12148170899) (lf 16845471756) (lf 12148170899) (lf 12148170899)) (lf 7047258149) (lf 3178857) (lf 131955758006358)) (node (node (lf 1663171) (lf 1130533262130511942) (lf 1663171) (lf 1663171)) (lf 139104396091627) (lf 900827140072210486) (lf 963869287981432884))) (node (node (node (lf 918828892453707908) (lf 9298113876334496874550) (lf 918828892453707908) (lf 918828892453707908)) (lf 132506252353737) (lf 136905775538391) (lf 8265096193911231774748)) (node (node (lf 1324114368157466630) (lf 1144046260975550548) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 8389369885) (lf 3293449) (lf 109962706878536)) (node (node (lf 134153036538020) (lf 1044920335231418382) (lf 134153036538020) (lf 134153036538020)) (lf 7047274567) (lf 3359103) (lf 123156980662368)) (node (node (lf 963880284776317062) (lf 1130537662861443182) (lf 963880284776317062) (lf 963880284776317062)) (lf 9298240007368016167116) (lf 1135019269370642508) (lf 131954818531400)))) (node (node (node (node (lf 1335435) (lf 1144031964774252630) (lf 1335435) (lf 1335435)) (node (lf 1044949476249747652) (lf 1044943972181000200) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1085498367919587536) (lf 1135030262339436640)) (node (node (lf 46732801187861) (lf 9150548940839411433544) (lf 46732801187861) (lf 46732801187861)) (lf 1108007568553951430) (lf 66528440393833) (lf 963864888861179934)) (node (node (lf 11611234443) (lf 1135043461646352504) (lf 11611234443) (lf 11611234443)) (lf 17114587351) (lf 3359035) (lf 1116992774421282870)) (node (node (lf 1564843) (lf 1130517866820010022) (lf 1564843) (lf 1564843)) (lf 1621361843598295112) (lf 116561320149076) (lf 963882481986748492))) (node (node (node (lf 1543577607) (lf 1080976072835170356) (lf 1543577607) (lf 1543577607)) (node (lf 114912724033677) (lf 1098986069003108372) (lf 114912724033677) (lf 114912724033677)) (lf 112434528969722038816768052) (lf 8264852999531353325596)) (node (node (lf 1288081172555055126) (lf 1080980472492359756) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 2040009) (lf 14020088513050675347548) (lf 1080962877219045406)) (node (node (lf 131403384971431) (lf 138001997414408) (lf 131403384971431) (lf 131403384971431)) (lf 1925351) (lf 3359063) (lf 1144026466813460556)) (node (node (lf 1135011022027194524) (lf 936856485035114564) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 9150634525732254580904) (lf 138550009159804) (lf 131956429127776))) (node (node (node (lf 1155085) (lf 9372062981116543303732) (lf 1155085) (lf 1155085)) (node (lf 44535523156041) (lf 8560226106682844512324) (lf 44535523156041) (lf 44535523156041)) (lf 9298276040563618382004) (lf 1116988375569465372)) (node (node (lf 1315106069256880132) (lf 1135030259721961550) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 2056395) (lf 1040509) (lf 1080981568916996126)) (node (node (lf 16308920467) (lf 1130531059214909452) (lf 16308920467) (lf 16308920467)) (lf 16443580645) (lf 3195245) (lf 1135030262674980960)) (node (node (lf 97926681115941660810297348) (lf 1130538759688732742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104127639725) (lf 1144021519950659638) (lf 1135006073821823028))) (node (node (node (lf 96217938911367) (lf 9150593966940080570422) (lf 96217938911367) (lf 96217938911367)) (lf 5839167571) (lf 140204444672183) (lf 9371909845535072895004)) (node (node (lf 127005338443943) (lf 1080987070233313366) (lf 127005338443943) (lf 127005338443943)) (lf 16980353237) (lf 3391773) (lf 136350985945208)) (node (node (lf 1396180759362289686) (lf 2056212) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 6912794663) (lf 954870333855924252) (lf 139649655079038)) (node (node (lf 1646665) (lf 9395339272) (lf 1646665) (lf 1646665)) (lf 140203907735787) (lf 16107724878) (lf 131955086966860)))) (node (node (node (node (lf 1089541) (lf 1144037462332391520) (lf 1089541) (lf 1089541)) (node (lf 1053954476615417994) (lf 1098992666072973320) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986913395) (lf 136355549307000)) (node (node (lf 237595) (lf 9371954905720602493000) (lf 237595) (lf 237595)) (lf 1843415) (lf 16712130805) (lf 1135001674701570078)) (node (node (lf 8633859947400709554314) (lf 85221681618958) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1843297) (lf 3195205) (lf 954873083440300104)) (node (node (lf 1466523) (lf 16845930564) (lf 1466523) (lf 1466523)) (lf 136904835915977) (lf 136352529449080) (lf 117659287601230))) (node (node (node (lf 2617434119) (lf 1144013269854961716) (lf 2617434119) (lf 2617434119)) (node (lf 8707854109071898132676) (lf 108864805060676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664576181) (lf 1116985077034582044)) (node (node (lf 999903581552459918) (lf 1080987069562224716) (lf 999903581552459918) (lf 999903581552459918)) (lf 104576584825608356753915930) (lf 1139548160517701820) (lf 1080973872335487006)) (node (node (lf 1071961176664260774) (lf 129752774836232) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1925315) (lf 3391835) (lf 136350717116494)) (node (node (lf 12819226783) (lf 1071964473856475204) (lf 12819226783) (lf 12819226783)) (lf 16040960235) (lf 123158389964896) (lf 136355549380728))) (node (node (node (lf 95118293049477) (lf 9150485880549023481910) (lf 95118293049477) (lf 95118293049477)) (node (lf 5436465225) (lf 9002947965552190685254) (lf 5436465225) (lf 5436465225)) (lf 2023543) (lf 8264961085922410414108)) (node (node (lf 99517145063557) (lf 1135043453861691470) (lf 99517145063557) (lf 99517145063557)) (lf 6510321749) (lf 1024121) (lf 9371954882630858309662)) (node (node (lf 1387172460461703204) (lf 747682759824424974) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15906676933) (lf 3195253) (lf 139654084231294)) (node (node (lf 8412634141899923931268) (lf 1071971070926241872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507057823917) (lf 131954818703432) (lf 1008906383766847542))) (node (node (node (lf 95668115988614) (lf 1135039059707527222) (lf 95668115988614) (lf 95668115988614)) (lf 1744981) (lf 140204310421719) (lf 9371954881531346681884)) (node (node (lf 127005875364007) (lf 1117024663345496150) (lf 127005875364007) (lf 127005875364007)) (lf 16980353181) (lf 3359007) (lf 116559910862932)) (node (node (lf 1107989974220161190) (lf 138001997414422) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15638257831) (lf 1116982328255512604) (lf 1144013272942362676)) (node (node (lf 57729796874311) (lf 163848) (lf 57729796874311) (lf 57729796874311)) (lf 140203907735727) (lf 1008922877850550356) (lf 16107552846))))) (node (node (node (node (node (lf 1335429) (lf 1117009267498352724) (lf 1335429) (lf 1335429)) (node (lf 57729259970569) (lf 16375513096) (lf 57729259970569) (lf 57729259970569)) (lf 1144045712696983726) (lf 1008923977362178134)) (node (node (lf 663567) (lf 9150503904843137646664) (lf 663567) (lf 663567)) (lf 16443416773) (lf 9372063017957968363734) (lf 9372080982320913285148)) (node (node (lf 11342758052) (lf 9372081014206750490710) (lf 11342758052) (lf 11342758052)) (lf 6510338079) (lf 3326245) (lf 900818892795478068)) (node (node (lf 1414197356559417370) (lf 891802896575283236) (lf 1414197356559417370) (lf 1414197356559417370)) (lf 16577781927) (lf 963877533244899358) (lf 1116992774689718326))) (node (node (node (lf 4630618117) (lf 1144050656471924856) (lf 4630618117) (lf 4630618117)) (node (lf 100344237589254090412032012) (lf 114358605185036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880243) (lf 139654084452478)) (node (node (lf 1269899) (lf 9372062992111659581512) (lf 1269899) (lf 1269899)) (lf 1843413) (lf 1040507) (lf 1008901984646594590)) (node (node (lf 130303739076749) (lf 16844505096) (lf 130303739076749) (lf 130303739076749)) (lf 843877) (lf 3391821) (lf 1135017068535447624)) (node (node (lf 9224227824150015983770) (lf 16846274670) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 136905372803273) (lf 112163273670732) (lf 1008922876307046484))) (node (node (node (lf 13356032135) (lf 9150593965840568942644) (lf 13356032135) (lf 13356032135)) (node (lf 61028331806735) (lf 127556637229126) (lf 61028331806735) (lf 61028331806735)) (lf 136905641205941) (lf 1008900885000749084)) (node (node (lf 303139) (lf 9372062994310682837068) (lf 303139) (lf 303139)) (lf 1810587) (lf 1148555360443678942) (lf 1134993975838097438)) (node (node (lf 1466419) (lf 698136016963354636) (lf 1466419) (lf 1466419)) (lf 7315726437) (lf 3473761) (lf 1135023665605214292)) (node (node (lf 581699) (lf 936857584546742342) (lf 581699) (lf 581699)) (lf 1941613) (lf 1116991674574110772) (lf 819754099905314868))) (node (node (node (lf 918820095354028164) (lf 1135007169977630774) (lf 918820095354028164) (lf 918820095354028164)) (lf 6510223433) (lf 69826975031351) (lf 9371846795140289593372)) (node (node (lf 8412526037914533249156) (lf 9298167936022699835476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8389369941) (lf 3449251) (lf 9372080983420424912926)) (node (node (lf 1098981675319574692) (lf 891797947900542990) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 9003074085041038983332) (lf 3219847) (lf 100067236479030)) (node (node (lf 98531217785703672605851654) (lf 1130534363923857512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104127590573) (lf 1008918479804039244) (lf 918844286823923784)))) (node (node (node (node (lf 1335431) (lf 131955758055510) (lf 1335431) (lf 1335431)) (node (lf 14027399365) (lf 1098986069003108360) (lf 14027399365) (lf 14027399365)) (lf 132507057856721) (lf 131956429054048)) (node (node (lf 1543675923) (lf 8265096218100487585864) (lf 1543675923) (lf 1543675923)) (lf 12618104422856248672326) (lf 9372063017957162926262) (lf 1134999475678314526)) (node (node (lf 15570641060) (lf 9298276029010826690656) (lf 15570641060) (lf 15570641060)) (lf 8523604047) (lf 3424565) (lf 1135006073419169844)) (node (node (lf 1548443) (lf 891803996086911014) (lf 1548443) (lf 1548443)) (lf 1621353597059760200) (lf 11544101027) (lf 131954818515016))) (node (node (node (lf 13221798021) (lf 9297978767246163886132) (lf 13221798021) (lf 13221798021)) (node (lf 130305886871749) (lf 114358739402766) (lf 130305886871749) (lf 130305886871749)) (lf 68727597867061) (lf 1144050657881211000)) (node (node (lf 990895282651873420) (lf 1117004865827618892) (lf 990895282651873420) (lf 990895282651873420)) (lf 16711950537) (lf 2056427) (lf 1144009973467955230)) (node (node (lf 1062952877763674252) (lf 107762541953032) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1990885) (lf 3391829) (lf 1008918477992099916)) (node (node (lf 12684992669) (lf 891820488761327684) (lf 12684992669) (lf 12684992669)) (lf 9150666052579048063176) (lf 16107724972) (lf 1117010366875762774))) (node (node (node (lf 13624254603) (lf 1135039059573309492) (lf 13624254603) (lf 13624254603)) (node (lf 100949364644900102929465358) (lf 135255768875116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664330421) (lf 900815593455288348)) (node (node (lf 1400995) (lf 1117010363385823310) (lf 1400995) (lf 1400995)) (lf 1826971) (lf 9408965512754617893054) (lf 9298113863140357341214)) (node (node (lf 16308936883) (lf 1130511268005314572) (lf 16308936883) (lf 16308936883)) (lf 7315693637) (lf 3211625) (lf 1135024765116842070)) (node (node (lf 1728707) (lf 1071965573368102982) (lf 1728707) (lf 1728707)) (lf 132507057873101) (lf 963877534855512118) (lf 1008905284255219764))) (node (node (node (lf 1171471) (lf 1080981570527608886) (lf 1171471) (lf 1171471)) (lf 123159329734856) (lf 136905775538359) (lf 9298113862040845713436)) (node (node (lf 10847144912192639614982) (lf 9298276022413756923988) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 15101305037) (lf 3326217) (lf 117659288272982)) (node (node (lf 65424633159703) (lf 1130531059349127182) (lf 65424633159703) (lf 65424633159703)) (lf 7047274535) (lf 3383707) (lf 16107552940)) (node (node (lf 1035937878814244998) (lf 1130538762373087342) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9298240007368016167084) (lf 1144026468625399884) (lf 1135017068938100808)))) (node (node (node (node (lf 1597579) (lf 131956429144160) (lf 1597579) (lf 1597579)) (node (lf 1663051) (lf 1098987168514752520) (lf 1663051) (lf 1663051)) (lf 132507124990160) (lf 1135030264486920288)) (node (node (lf 47832447049751) (lf 1080987069293789256) (lf 47832447049751) (lf 47832447049751)) (lf 15101255893) (lf 8121147497) (lf 1008900885134966814)) (node (node (lf 15772000427) (lf 1144050660901109880) (lf 15772000427) (lf 15772000427)) (lf 14967038111) (lf 3350935) (lf 1144014372185554998)) (node (node (lf 1564827) (lf 1130531060959739942) (lf 1564827) (lf 1564827)) (lf 136905372803303) (lf 123156577935456) (lf 1008918478260535372))) (node (node (node (lf 2617319431) (lf 1008905279020580916) (lf 2617319431) (lf 2617319431)) (node (lf 130306155323533) (lf 16375513110) (lf 130306155323533) (lf 130306155323533)) (lf 139104933028083) (lf 1080950782456741916)) (node (node (lf 1288081172555055118) (lf 8265105227498765598796) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 1117015867253227720) (lf 1139548161054703836) (lf 9150395795362336374814)) (node (node (lf 131403384971407) (lf 114359611817992) (lf 131403384971407) (lf 131403384971407)) (lf 1990887) (lf 3424599) (lf 116559507521614)) (node (node (lf 12819292335) (lf 1130517868833275972) (lf 12819292335) (lf 12819292335)) (lf 9150666052579047833768) (lf 139649520787582) (lf 1117015864433901664))) (node (node (node (lf 5167620109) (lf 9372080995515052818484) (lf 5167620109) (lf 5167620109)) (node (lf 53331750412365) (lf 9002947964452679057476) (lf 53331750412365) (lf 53331750412365)) (lf 9150688575524852891828) (lf 1144009973333737500)) (node (node (lf 99517413531813) (lf 136355548954702) (lf 99517413531813) (lf 99517413531813)) (lf 1663131) (lf 1040505) (lf 1080987066475216926)) (node (node (lf 8929043885775664726162) (lf 1130534357749841932) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15638241477) (lf 3244397) (lf 1144037461929738336)) (node (node (lf 125908377247941) (lf 1044949473161969744) (lf 125908377247941) (lf 125908377247941)) (lf 130307900154029) (lf 109964249645128) (lf 1144013273076580404))) (node (node (node (lf 86871016292486) (lf 9298167919530025418806) (lf 86871016292486) (lf 86871016292486)) (lf 16309199059) (lf 136905775440087) (lf 1080987066340999196)) (node (node (lf 100616656707719) (lf 9150593984532266614870) (lf 100616656707719) (lf 100616656707719)) (lf 14832803997) (lf 3440925) (lf 139649520828542)) (node (node (lf 135801968418983) (lf 138001863180308) (lf 135801968418983) (lf 135801968418983)) (lf 16040927463) (lf 1008895937198424092) (lf 1008905284121002036)) (node (node (lf 44535120453701) (lf 936825693675814920) (lf 44535120453701) (lf 44535120453701)) (lf 132507192090799) (lf 138551552344142) (lf 1117004869451841612)))) (node (node (node (node (lf 872488965) (lf 136355549397112) (lf 872488965) (lf 872488965)) (node (lf 1679437) (lf 1107999865461932040) (lf 1679437) (lf 1679437)) (lf 16577896691) (lf 136355549569144)) (node (node (lf 253979) (lf 1117024662405972040) (lf 253979) (lf 253979)) (lf 1761481) (lf 16712130793) (lf 1144008873956327454)) (node (node (lf 95119232770189) (lf 85221546491912) (lf 95119232770189) (lf 95119232770189)) (lf 1585320401457348688) (lf 3342661) (lf 963880282695057480)) (node (node (lf 2056371) (lf 16845946950) (lf 2056371) (lf 2056371)) (lf 136904835915945) (lf 138549740724348) (lf 123156845822030))) (node (node (node (lf 4764917767) (lf 8265096207105371308084) (lf 4764917767) (lf 4764917767)) (node (lf 8117504253868195217548) (lf 114362363281476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104933028069) (lf 1134999475544096796)) (node (node (lf 1302685) (lf 9371954907919625748556) (lf 1302685) (lf 1302685)) (lf 1827037) (lf 9335178535360133824700) (lf 9150485867354883948574)) (node (node (lf 1071952929991475342) (lf 138004547862536) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1990851) (lf 3473755) (lf 139649252048974)) (node (node (lf 17114325167) (lf 1130534361507938372) (lf 17114325167) (lf 17114325167)) (lf 15906726091) (lf 16107552931) (lf 138554572636284))) (node (node (node (lf 112710479093893) (lf 9298059833138968330294) (lf 112710479093893) (lf 112710479093893)) (node (lf 6510223439) (lf 9076734941847163109446) (lf 6510223439) (lf 6510223439)) (lf 69827109511255) (lf 1080963976596471836)) (node (node (lf 125905424130181) (lf 1144050653250650190) (lf 125905424130181) (lf 125905424130181)) (lf 6510321741) (lf 1024097) (lf 1117024659587399710)) (node (node (lf 1387172460461703188) (lf 10403037198) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15906676901) (lf 3252619) (lf 1135043456814514296)) (node (node (lf 8412670170696942895236) (lf 1130534362313244752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104396091597) (lf 1117002671837872200) (lf 131953610571830))) (node (node (node (lf 783713206178758790) (lf 1144046258962284598) (lf 783713206178758790) (lf 783713206178758790)) (lf 64327135158341) (lf 140204310421687) (lf 1117024659453181980)) (node (node (lf 8486285992611741450374) (lf 1135039061855010902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1826911) (lf 3408159) (lf 123156980629600)) (node (node (lf 135252682399922) (lf 114359611818006) (lf 135252682399922) (lf 135252682399922)) (lf 16577847527) (lf 1134996726765027356) (lf 900819992575541302)) (node (node (lf 44535120453641) (lf 13153894408) (lf 44535120453641) (lf 44535120453641)) (lf 140203773485231) (lf 1117009266760155220) (lf 136351119769678))))))
set_option maxRecDepth 524288 in
private def p16451 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c1e0228a96881b10341d9451786ca083c28b4b0580560392580c36516012c0e211815683b700b40ed43c1809e0f0219dc3c302390cb619d832d08ad2c0601781de95ff082c28b42bd86960af2108c3570422145e0168516857b07540e982e504ea08ac29482bc95e70414579437186e203b21a8c35103a5086e10d83c481ff0e2407f4afd86c6039a57dc14b036e05fa57cc32b151d2bde0d4851a95eb14142a7838e95e70df41ac8af1820203fc073856101c92bbe1b280e695070654097455586ca0392292c37500820914292402786961554013438382720e0c54145638ac6009a56ec437068509de0a98276956b046c1a1453f8126006a266c2230999126e0dd81a6872b0bc425b4027804e14fa1c9c37909362b8a193c395064e0e4a2b7c319017915ae25082888ac729dc2a545598a960d2c014854f0a3a075201dc03b06de03b22a5c34b071d142e28585408a7f08942664525956a149428680ec8a470e240f8451986f607c2278c36f09e1040e06681028a2f072456e44ed8082148a06ac1c709d9031e06380d4889f12a422740a9813a02a2059c09f016502de04f80b6896b129425a40ab813a02aa05cc09f017102d604f80b483d3071c0f444c3894e130a27dc51909f513be28b84ee8a531564294450f8ac6143a29ec56b0a79149e2b585268a7715bc29d45118ade1442194c54b06510af629f82bc8a7714ec15e453d8a7a0af2576c38103d51506020854082db072c0b64ac781962b1a13bc4ad04ed2ad60208ab4862f028c18b43c1839a0f0225ec4a909792a8e0e48aa295430df45504093814a024a214c4ad08510476067811c898f12ac26344cb8956132a07fc0cd01fd08760e6821c815f028405740e9819603a2073c0cb01cd039606580e483b707240ed41e1839207821e2c4af078912ee25484ba897312a425c44b7895212da0f8c1cb03e1055e068815684f7073c13d40bd814602f225fc4a9097d07760e481dc83b307240ec448583761212036c4ab00d929f60238a7c8a0f07242834a6f85f229ba56ec23503b904ce0cd819502f904b6096818d02652a5e1c08a8e94cb0d7456e4561836e2992286c5170a19026620e828d02de0262278c0c9152d11a618a8aa481330264234856109e12b361c28acc8a5f15ac2974049804a0122575c0b1018907560e281d481df03240774ae9835a069a573c021009103b606480ec95cb0d2c1b5838e8acf0d2424c83908aab29dc1c845158ace15520c3c56f0a2a061a571c41f090d2b861a983bd08120fc223dc47b0301077e0e481de95bb07240168adc8a47071c0b784ed0a82142e285852295bf00e402444eb89d6012256ec23b03b92b6e235834282f3108c0d3417782ee05e40d34ad588122b522b0c5170ac10406066810095b30ef41f84ad7838a00940ea4ad5877a1012567cacf07d92b4e27a84fe8a8303241ba80ee8a1715042854ad18a421532567c33b08a12a160238a84807b05bc01e44ed86e60a340f441838a8213b20c0c1810326060a0f7c35509420ed201ec0c906de00f407741eb839607aa0b6c04503dd05ae0b6818b02d52b3614981ea95972b2c26f84d90ec52b2e3aa84d50ead2b2616282bf0376132a22dc475153d115622d832f08a90e461b68390958f0d940744ac580960192561c1b702f52b060258068891f107c22b448b89160cdc247411580f2045402581308a27158c2894abf825604cc08a8066957b012c0334abb814e0284033427784ee10a22aec5670ab92ae60258076956f003c1a14ab586ea079e0e381e69567071c02081e89563052c0d34aaf819a0e0c1a14a97871e03b403e854c8acb003454b45318ac614c2212c343095a109416c41d3838a074a290c5650a4113360e2834b0406074a227c44f09750c5e18b80bc80db0c640e084cc80d701ac001806c890b12ac18a8485099508b6225843b068508a611482bb04592ab625482f5088212fa148c29109cf139c2804aab921a135448544bd85f212f2554c4a9097612f420f835b06850f061e0821c954f12ac23584cb059210a2552c1bf099d2a8e1ab81d895430d6408283b281ab0d3406a4a9f8376132254ec381041a2a3a54dc1b301892a6618e80c4952f004c03b4a9582a6069a267c4ab099d25ce0e480cb005e006a4b8c97312e20b62549c5050a9d141e1b2802f03b914162b3850489cb13942834053814e014a548c0570c9107b60e581ec951f072c0f74a8d871204f2542c1cb15092a2e0b1836308461162540c30706221e7a27eca8109f909361268a8989d2140a543c4ab0999040e255810307060e1c2674a85871207ba541c0cd02052a062b7854294ff044c0a041f3839607ca53ec0cd0712040a2afc11307c204ba295c56f0a55155e2af855694f7107c2284537895212f228ec5670a3914d62b785348a5b13d42a244e989d214b2273c4e70a6d29e6287856309ed132625584c894ef14742b3854e94eb028c053807694e7044c09e43b982260fa406d812a876f0edc19583b8828b066c0a24a71819e03440d3451b822604ba284c5090aca146a537c4a903620fac25f44f58ad613d2536c0d7035204a2535c1cd039e0b62534c2750509299e13a829094cb052c2a4c1130352069a03ec5650a1101ee03d800b00f9138e2718549065115a62b5856894c715bc27e456d8ade15b2530c1a90255) (ReplayFast.packedGroup 6 0x2526089812a927b0fdc1fd8342804f07f401345638406158a282c3610a0924be12b8b5e92570be45ab42d3835605a2076c1ad05a5035602080ec807f00fc06a40c786be031a2aac02f0aa9247617e8b508a47011c29147e5805e2b1a3ecc1bf080203d4539456f81e22b0a284c3130376132a282c1d905f62952117c2eb045d13ae2728343095a053c2a444e581ea0fec53943ef87fa01b2148c29101690fb60db8b0c86a306e40bd42d3888612e2124c19b0316035c0954247827a05040258b1a84730bb4055423787c604ba11ac3eb097908be02b80aa83a706fc1fe84c8833b0c4426383f3162e02da0cbc47115b505b60e0831900da132c1fc8ada824f07042b740c78056049c074409b845e08e416c403386b6263a011c37916f5008605280a70469007e1ad8ace803b24ac49e801f003a07d4010816d14ca24da010c93d03a6008a00ec937003a0114019401d927a072c0e98b75003a06840cb813b0042072c0e98b75032e068409d801f03ea24f453282cf033a026c4c589bd159a133c0c280c7040a258c4bd89c3048e05bc3ec40c792fe278c0b784c10fc9026e49e81d316d1008e5b48936803f074c00f8249126d007e00f8023011a271a011c937004600cc2724023808a1392010c37b15a9007e11b801f0042252449e81d3046e008c01280c701362612063c93d03a6028405380c6846f074c49e893716d208dc49b82d309ca028c16bc04315710b4e0d08197014604f403d84e4846f24dc49e801d06a60ef420482d307da0fbc11b812705ae24f411b837708120ef42028351027213960468a8c86a324f411b821f007202344c98b7f01da14241a842d7811a28e2169c93d126e074c05080a700ce0fac03242bd80222ada125c0f30275074e5be808512bd05b60b681fb040a271a0b6c9af03fe26d203fc16508ad007649e8937003a07d453281d30402081c0b689af04920004497807f057908d6065802b0035007600e81d3926e028c0e98001010a2ae44b641d3927a02345b489d6813708ec55d401d926e0074046809b046a072c0e98b75005a0b4a0e9c937003a023404d8235127a029405382d312e6092c51c8993069a074a169ca75057b02144b1424b86ba2bfa11ac93d16fe000455d409b811a007449b893d013600040228b691519026e04d834b046909265b4893c846b29d4042895d03a700dc278409b811a00740e5893716ea00ac0e980470135074e0238b6b153a2a3204dc1a1032e29d40a0810f01fd00ce0518ab8803b24dc04d8033003a00940468b81127900ce49e80a1014e00cc046806716d2019411a81270a3e074c51c4235843e08cc5bf40c7824e0192019c02b000200cc28280c7010a256a019c4eb014e028c01c80370066259a0e9c4e5018d026e49b893d05ae0b3c16382d3010a023411a809b12e227745be8b6881370db449e809b16fe2aec00e802d005626141a68af481370db401c80550136028c0128ae50696153c2a6851d0a42074c0f381e9043e092c1248abb057a000455c891c846b24f44e789c716d208d400e802b135e261c5728a93018d2e0655d8b7f846e08ec4da4b7d800229d2119c34b03a5082e10582330a0d2dee24f83b496f300ac1af812701c92da611b8aba93b70dfc202493d927a2da44ed4235805a08d455d4b778342063c05080a700ce01ac015812a96eb029405380cd008e006a49ec08d12792dce158829d03d52dc626b875296df0b3c5b6c197150d03fe02380fe9297028c0624937929602240458b69126d2a5e21b84289317264c102898a937b277410289bc926710dc25d492f83ea2a5c497820704022db2497c93303f224ba546c08512d105b60b68207041226d20b6c937040624ba03fc1a1032e029c051807f151a05b25b6ca9d135d256e53a895a96d3028405183250189263e1de8aae928f0ef454341dd86ba083c11981dc9247110425d491f928e247c53a80831245251e044894692cf259c5b4898e96d7029c0518b69827201fa57acaf5018d251e05380a3010a01dc4a3444f85ea06b42274b6781e204321edc3cf07b60d0a5b2c1b305fa2d4429b843716b92d8e06780cd02752d860e481cd04792d7e16f822a96bb0f641e6834296b710f4226834296b30cdc195845696af0f7c1214a5586c2077c02fc05f015d286e52a8a1b03f6296a56cc40b15b12d560fb820514012d4e17b844116a306cc25d43c187820b6259bc2fd166d2d3e079810681ef03dc0834b4d837e050e2398315099504fe0a18195027d2d2e1ef823c969303c40c04b4787fa2d0a099c0f1026604f25a2c313168706fc5434b418a52140a59fc43302bd2cf623a84ca967703c409e4b3986c60d7c25f4b37836614da59ac3fd08b52cce1d4810e845708641154b31888612ea597c0fb15852cb623f848316570f741e88342963f0bc40d88313037614dc2658a8707aa2c7a591c1b116452ca61be83ae964f03dc0bd4a67861a025c2318a66964b144c2804b2385e22c62590c3fd037e04f40218140963f0dfc554453389f614ca58ec12906be039a58dc04300352c661f08536962f2a24127424d878e04ba05cc311012e079412680b8962b01540964b13861e0794233828f84ea0a3a588c0eb02792c3e29484f8961b03c409d40ed86ea03b2574c45708a2052c574438380860e0a585c1c10632132a584c3130995)) (q (ReplayFast.packedGroup 6 0x2432540c31914d5155e231827505230c3414845518aae15420b1c19b02c604aa536c4a9161601b418c837f129509260d480e10491100e19c833d0805284e0d4844d07ce12e21d8c37d076127760c9816893af07e4509405380a60b2c05e4993829605ea4b3c12b034e12b4595495b962e0d0c4b180f902f9242e0df8a8c888f11d458543dd87ba256a124c05d025104d60a584470ac212b44b340b993ae242a052c0b9014a0bf409a84d714da247459b844307c21eda05cc0a5035a04d405c87b50eda1bc42d585a90c8e135c227895d13ba1edc4c983c709f214a415a824894db06b45988908937b052c4de49dd835a12e421e844d127a25c420b83ab04dd0b3e0d6895c84931e5c3d3878d00ae2a0205cc0a50172205c3a889dd0cee044c1e383eb14da22f402a822f05d62d3a05cc0a5035a12a405c83e1046a12e45498249087a11342cc8597127a0b3c5634b4f89f214a411588d295eb0f84076490989ae24224b3c14b0ac206dc2578966879f0f3c10d4947856a09ba052c0b90f7202e44858947017202943aa4947817204d4169c4d7121d04d609a8b7f128e2bd416987ba95eb04d45bf894705a603b421cc3e112190b4e0d6844301da12ec15f82f916860ff41698443035a12ec15f8b4307fa06fc1ff8401087203b455bc3e71599251e5bf81350172244c0df8ab70296251a55bc0b90f7202e44898b7f15ea242a546c40107fe2ada4dec443035a05a24a3c47502fd13ae221891c85a705ac0b4835f0326251c1f8416d80da0fd40b6413581722d3c27580a103562e040a582d302ca0d8c5bf8561026a0bf4057802b0ade039209ac14b014206ac5a781b7034e15840b282d306c6244c30b8a8d02fa03c409a89bc970313ac05c8b7f170224345c184eb01722dfc5c087b5123a113421e8b3707aa1d443ec8acc970702e42758b7f12162e065c0891d166e10f41f087bb07fa074c5a18315091a0e1c1bc810d0de12e064898af50f712dfe40b84eb01722df63b6881b16f70f8459b4b75817e1b6a57fcad3045d252e5358aa889d713ac4a587b492db03740b2494b92da13ac05c8b4f15fe1d444ee890d0c221f641ea83e7037e252c55b4aff817213ac4854ac585f2264a081c1c10632040a4b6c81709d702e45a7896d158a2bfc2754b4f895612a44894b2181e20d4257fc94b0ac125b656280b909d62bd448983e112d92bd608983ef07fa2dac5908af514c92b1605c8a938dfe1db440d8249835a035c1f08248932708bc3cb495d87be12f2167c1bd018902e605c87b509aa257405c84b102b20b3c4c94a8184c6074411449938de21eec2d585a9152606fc1fe81d3075210e4238841908260f6c13748978d2e2a044c944eb818a0fbc3dd43d18752104a05cc95d096205640d484d5059e0f4455589d7112e12ac0df88d304ba13ac05080bf0ac225ec36b8873117a01c410c80b9028623d2275c4b107a2257455588d3037e12ac3088113035219dc176875101ae29b43ec812b00aa0f1c11c801d09f214a411588bd07720f5c55b43d189aa13744ae811303520f4457f84eb01ae29b45a7816500b201740688ac489d7135426e84ea95ff186c57f861296d7044c5b543d192ba135426e83d109d71d5c57f875287a3031408981a901ae04ac1e3801d07ba0f440de83ef0c32186c2754b6b837e0ff40e98101070e29ca5a8c4d510392c5e2578117034d111e0d480e3088e059a4aec95d102d053e0a7816495b712740b54aa581c6111c0b5495d8eda1bfc052854989ba2062052c3a912b901d6052814d0a9101ce03a8072937b052c05081ab05a605941b18a8d01ca2a940158b50859f26f456d82cf162e0ad45494b6980de049a5afc651045e1fca5abc0e115792c5e58b86fe8783047c0b240ad815a018c1e04b1b88a205a24c3c079024d0b3e16782b515b6261c4de83ef15260ff40df81a90226299458d8b21018a2a9455c8b51857e02ba58dc11314e60e1c0808b1787562572167c2b515b6261c16789bc961b0eac5b349938d2e264c3cf42cf89560ff45a182cf0ac22a4a57fc1d308e20ff422d83ef037e044c532810116422bd655c8a6c8207040c021812695e3066c0c681a114fd01ce039801a95b70ad44eb4ad5829e10a2567c5a90b560d0a566c60f0c220d0a21cc14f08722a9a234c47308d12b1e08981a914e6050457b812b019a012c0218b7701ae0384578854906722b160a6801a958706a44bdc2fb12f52aee1aa816a956f06a42a48a71029e0d0a55ac3fd0831271e24189c6820304f40808140952713743db4a8d837e12ac241847f14ff29c455a81a694eb00ac56241018086040215ec2bd0686005c03c4a65837e29fa530c14f034d02ce04b80b28cdb19b411788b2865f0cbc195848c85ef0bdc0574a558e5e08bc31c41e1805a078208ec051023928e60388311016d278e58589db00d927760d48751102e035c4a449d789ba24224e7c401068526f642482b51379271e23f83428457096411549c3822e086a4dec4dd108d26d618680b6935f0ffc10d499380e202da4c7c3fd0825262e06b8249849205924c3c913056a261626e891092ff025c18680b492f7018c057497381ea042223dc47b11f525c649e841292db1d5c40e87bb01ae044c53049678686258c07e817c92c711bc23c834292bf02fc36e495d81ae043a4adc1a901c6) (ReplayFast.packedGroup 6 0x1b41bf8447046a028c25581c114e202e41f183f5024e0af406d80f70229031e28880a880f3070425580a314e2031c29b400d8026003403c40c787aa29b204ec43111cd014e05d80a50222014c33e87571096034c0d880c710f2052404e8186818f014c05280bb02221d5c06380d3036e06c42548113121a08d41f0895b025e2ddc0d340c781a60294425867d01b213cc53180c710f2052404e40c78c32186c08980f107da031c03781390db903660d880a5109602a411788e901ea22fa04ec1b1014a212c27b850f08720272063c0a3036212a408981bd034e0fb406381510252036403940d381a6031209cc0b7061a11ea069c9850cfa0294425891301a621e40a48b83024702a453c8b3e81a70fdc4c2409d9292034c0ad815d012a10ac29c88e880a702ec0888113014a014c091809d0d1a04e452a84f314c62ea204ec73b16e212a40de80bb0362044c05181a7028e02943858639013a129c18781390e5e295417580570432096427984f909ee14ec294850f0456089c1e38aad02561d04069809504fe058209cc1b107d62e84537412587c22e8425c412380a62b2a07ac3eb1559014e02980c481e7054c0be405b81e206dc53940538176016c0d889850176016c125812301b2032c08881130362062c0de80f5027603cc0de892300a602f400d82c9012503d607a83a9021a044405d805b01ea092c1d481250271092e05d805b0362261459980f4827304e420940f58176016c0d88aaa80b7016c08881bd014602ec08980a501ea12a40d38ac700b6243207ac98500b7044402d80ba818f044c07883ed018e08d455e40c781b2041a02dc1bd0146044c0528b1100b62e9433d867709520f840d380c70a35016e58881bd0146044c052805b0952225c11a81a714e20554125851b02520f8442288730cda13cc2b680f48497028c0de811300b612a40d38235112e2c4405280c707c2211433684f90a52092a0aac33f0032055a07ac3e707aa06f407a8a7307e60c2c15088f481eb03d40828343086e0552125c0a3037a044c25481a7046a015406383c70496055c16dc013000a019a125c43709760b6c469822b1179031e11a894909720364581801300cd016e58881bd0146044c5558923125613941d4805b0a362cac256824b034d016e1d48113037a139405180a500b62cac06389670497109c21184a280b70ea402d81bd0146044c4a4841301b6036449e8067095a004c0d38b0302ab109c251405b837a028c08983b907c6146c4b8806100b612b40d3815500e6092c00d4b11837a028c08980f107da29cc1fb84a9046a069c5388151020e03640398abd0abe100a1fbc1bd01e229cc555892312560ea41fb810901b6258c5a44ac787c2256e4a484b90a6e036c2118bae82230444062466d815219b2185c30b1711044608886fe830f08bc11a88be82232c5c05d895b014a1f3c3ee8149103a129c328809d158e06c411a889716be200c27984f7012a061c287815b0222205c06983e102552ba60d8823492b706e456380a3017619442de80a50f9e12a40d88a71046a225c5af880309ee0254287881707c212e42158437087e256c0a3819b02c2034c0954ac5875226be4a3841a8aa315441e5492b97221852491cb8f0c2d225e17a89228b53086412c824e8a2302545d1417380f202f20afc15102fd02ee5c0876d0de202ec05287770c8e16a42d5815f112e13fc27a822f01522b143cb87a70f6a0ff44ae83df031a12dc4d78413073608b20afc3ef0f6902ee378876d170203143dd8b4f014a1ddc32380bb0f0605243da81bd013a0ea415687a7012a02a427984f702e6143c22e8bab02bd130e1ef84b682e71eec253856d0a22061c2618b1102e502ee07880a301761ed2204c84709ae212a1f2c1c9039a2e64495435185f20f9205dcbbb036e03c42548351169203440c5819b02a60fb409e80bb07ee0fec4a582f5021a0e8c2048ae909712eee1d4810c97730bac11543e587ca2b7621f84b6897b0be425e84bb07a60f9456e4bb786f60d0a5dac67d09ae19e25d9c441096d2ec60008078975f0bd422b4b81970203125d6c0f1027a066c2b74b818f721ed45c083ef0ed904de0a8856e80a304dc0284b1182220fcc5884bab8856128a5d4ca390e752e9e07d813a86cf00ac073c35901cd075e0eb8366967f025459f44c38f761e7c18784c297070ab447440a985d202540544b2597061b5a577c02f15dd05d604b830d02ea2c9405a4ba589aa19f25d1ca7902bd2e86097812b00562bf25cfc015000e019a5cec02b02c9273e1ff89ce9737002c00080689733005c00480648a730bd425f44fb89f614e25cbc069015d2aee1ac8aba972b0fbc05c4b93870e12325c8c4d50c312e3e26a861a971b033c066813c960b06ac58282f685af050416b813c96c701dc5b140e582ca2dfc0724b8b81ea04325c4c46709852e0e51c88d294c312b45304b31835a2cc219dc54910350146028833a930b26145c14b8794e20bf40508b3714da0ef40364b8585f212f41e98a6c80bf0bec0d5805e97070b4c489498589aa26125c0c4d50f7525b60d5896c8bcb17942f3801a960b2dfc5828164967b06ec59e4b7f82ca0d8c0b44b2783722c9a5a8c4850fb903ae075810c969f135c3db4b17903a135c40c4ac796a2206a549c3a908352a361fc84c8879f0fd41e7490d9212))) (q (q (ReplayFast.packedGroup 6 0x25140128199033e249c0c2816f0956130438b403181be081c0fa836306be0d2c0e28199033e2be40188047124e24a449f894306de04ec4a083bb01de25140bd804a81df032420e816f0652143407740df9346037606583590cd9012e25684ab052500961d6802503ea2a140254025804a012e06e899e805f08cc4be4025805e045449683ad020a067c16880cb0396011c0f380db01be0094044808512aa012c4b74025804a2682119c035009100960128ae5153a269a017c02f125a03741d680cb1366011c0f380df0396067c1688089010a253c4b2804b809614fa017c11501ba0eb4065836503ce00bc4e441e7895e12b40e5850e822b023449640dd81ba24b2017c191033e083c580828702d200ba06ec3ad020a268c1d680dd0c2a0e1c25784ad06ca0724557820106da00e44d389ab0c320c9c2a6852103ce09144d085170112253206ec20106da159c4ce89a9022a037406b854b004b00942a7851d0466087c0448085129a2b044b0411586c612b4254811508b2124c13e839114ee07722b3c99d040200e42ec856686e312b42558387090d07761a5820715ad00ee01d837103b900be01787e483bb277c4e48b0712d500be01781a303220772337c347069227ac4f0820b13a504ee25781a3033212ac1c08b070276101a0eec51703ba04ba285c50b06e919b625784ad03962eda30cc4a9092612544d48287079d17662a98183009117362988b00892326544c6899104162662149c38505250126103804885270a4c24844ed8402081c4d94489868e0e321d6c19f033205ec16682d1021a12241d6837706f60a544d5828d8346066409e819f02f626244bc899f02de0a343ed43ad8196067c0cc817b021a0d6424484af095a18541a181cb09da0eb42e6899f0b9f24b40fd899c89db0b3416881cb052a067c0cc817b09da17342e985cf0bab25144ea81fb1389173e25585cf02de25e22e9c929132207ec4c644ed839607d427645cf8baa173c22f85d289db26244bc899f09da26aa2e6c2cd05a2072c14a819f033205ec25585cd0bb2178c23389aa891312b42558379093e122230ac4af095a032c0e48365068513c64e589b903f624ea020c04109e10e461a581f907211846255890a86eb0dd4559460f89b221422b6c52d063d0a3e0f2828e8acb0f7c05d43d3837e132210dc3d3043514e618e8aea861f136448441a183620c3a0c7c1a1003a0f1c0c7812e848f2e34123409980820262298c28702d1020e0428083010e27da288c08d011627ca287c389068508ee0458087011a27ca0f0c23b03c113de4ff81f91401004e52081fb148d0016009800500d113160d4812b16ae04ba25fc2fd097d0396002814d01c90bde0d582f6894f0b7c16e87f089370f1c00e435786ba10520b3c35506b2059a0efc35703bd123e4fa808b1405058e0d4816288a7032c229447b85c20b8c16e866e88a70334083435d86ba07620f0c35d03c111160dd847f01e502d627e80b4887312ac0a5849a884b0cbc53d40438086264a1e7c3370656114217fc169083e09fe5bf8b1a82ab0cfc19c848c81ef02a4569897e818f070413f40bb85ea2eca056c2f5045a12ea048c431018d003e007875080a703ec0c0400f814a02ec40b81bf00a61ed41e786d701ee003c26584c905fe0fcc59288d30a0601c427481090b5222f2007c4ab102e06fc05087b5035e044c0d38155001e109c12580910aca299426280ac81ef02ec25581bb00a602843da81af102e044c0d3815300b60ffc1f687d9079e03dc06d8acc81ef03dc55c812887ef1594125417d8802123208ac36308a5027608a809d10910456217817c815b273c056811487d7070405084ab03662e1a1e7c0bf00a50ee6006824a8007000c5d843a58006000403b439f891e132a187c3e7061710fc25c42bd80e6276a13fc0a3095629c45c2424b884e055a11ac14902e9075e13a853c830f11240b440bb81761d420bec42d107d05860a480c6817724340298aab102e247421b843f166e1ed41ea80bb159905761c2842482b70ea45b34109835e25ea05dc39f171501e618d82d880a704240ad868d0c7216642cb80bb00f2044c029873b147213fc27a8a5515d21d5411c80550ea2074c1e783e3025a263c1ac89c716d5056e084807900a60fbc3a84109821203120a3caff147104e60d88932801f00540078b62822b036c0944109814a02ec02980790212045403683ff16160fbc05187d9037e044c2558b950362069c2138ab712b5045625581bf014604e403683ff16161f64089844708d6036408a8342827329c40d88614822b185c0aa81118362069a084c053161601b403c83ef0176183c30884b107fe2e540cb80d981b60e9408740798dfe031403c818900a602ec0d8818b102e036418c8a8707ea132c593817b024e261c06680170096271c596810881b3036419d410981b604b203cc0790ca103d61d4810301a7036c0844079818a014c05d80a501a61f3c0888b5f09ee14c43f982eb00f203d417a88191006025421880c714d205245a8880c82230cec07ac44702062eec40b40d982062eea069c0530176034c11a80a51092028c25581c114e2171426e8847108a0ea40b680db021d034e06980a300a612ac0e08a71017608d43ee881b0292048c40185bd102e0cec1f183a902da036c22281d681a7014c05d8b0b08fe) (ReplayFast.packedGroup 6 0x12ac1898a6a804f0cac19a83f0804b0d341c74023804a008c5778191033e009c10785cc804f04544d04023804e02340114027804e00bc0138935004600940188029127e24c45bc803712420dac2b140378396008c01284af095a032c5bc835f06860da41c0856312ad00a60188023004a27945bc802880630f1c011825300960094498822308361cc2017c0dd1269008e01780df004600be013899e8047008c4d0820d0062269a011c023134200bc01281a3033208341f98a85006d00be013802313662b942a98183005e24d2018ca85027500a60458954804f00e401389b7004a00a44dd8b790116253a014c039004e012c0118025095e12b425484ab01960f1c01489b906da0d1c1c7854d0076164439186ed082a00f406a8aaf138a00c44c6403d8046009416284a905a20d8c07182890132270201dc0290072078c10a40318a4201f40e380c90a820dd4232846709c61d8c1e487348053009c01c8023004a12bc25680cb06b200c401d8029138a0de42cd8342806326dc25784ad0b220d0c1bb89bf048a1c6a014c359004a12bc25680cb0052032c0128023004e0d6401d84ab09261d741d8846108be142c4c640298052166c018875880530e9c1cc859d0685009e01c804b0046009425784ad0196009c01e83590052088c38c859306860e643984029807a0d64013834f12ea00a401c8023004a032c01f804704fa075428f84ef15be24e2023c4ad09521284228403f895e12b416282d10512278401f82810b2a0d0c1cc8742807b009c4ba80290072012c0118025058a0b4401e8363051201241b6804701ce2782023c4cd14ee011a024c9d913d2088c140872a807b009c01c804b004a00f402480ef13b1012601e80270072012c012804901df088c398404986da00f44ba80390046009425684a909561c8c2ac827d0502278422882af159500f601383c70072106a013c039004e268201dc4af095a12a4255803d074e0e641a185a10b4613442ce402792ea00e40258049004e00ec01282250e560a044d440e785021562013c4ad09520d8c22884930942268c01389a5004a2de44a6404992ea00e40258023004a0b141688289009203bc07381050e320aa43994105804a008c07780e702ba095c082415d82ba1c94152872082bb0aa41518752820b1cf4154871a81df0a6414b87190e42095c38d40e78926008c01284ab01ce03bc082871f05461d2c12b8738820b12ac22f872905461d5c12b873e81df1cd422f872c81cf008c01280e716f203bc045895881df12b4255839306e2121c4cb837f0a4a279a073c4ab13ca0e4c527404984fa0db42ac404786da152a01dc02500762de4046893e807f12a42598726807702344904039808e00e401284a9095600ec01f84990ec21d7c269875304da1d6201fc03b055e009425484ab159500ee0118025095212ac19287270e52134c39040398076268c01c834b133900e6073854f0aa614740c189a9007e008c0248977126200e457340d580fa12bc256859106860e1c06a898c80930d8c01184ad09520124228827d03aa0774014892480931274024894481cf0db4011838e809300e402440998e4e1c742198706807f00ec4d1899d06e6008c2a5854d0a4200fc4bc408f856a228a023c9a30077084c0128359008e008c25784ad095212ac065803b007b1ca42c88727068613441cb87248077008c01281a303322a8401bc13d0df500c61ce8342804707d401e85070b9e07d401e8507006200ec01283590046175425784ad095212ac0658935136608144e4804713a21304047837d068607bc01b863313a612cc4e6408f83ea00f42838031007600941ac80230baa24d44d982051392011c4e884c103460664255813d0e09011e1bb840c807b00ec01881f5008e2c0401283590046012c19280ef0942124c2ea84af095a06440cf80cb02d2039c1b38009007a0d0c55083690ba6267c04781fb0112253a047c925124e250c047809881df0b341688295056d012e01282d5058a08fc5bc823c808f00ec1ac81f5004a011c1db83b506ee00f45bc804b0422105a025c03b004a07d40238359076a0ddc1bc837d0062175414d828c807b009416a82c5007a155411f840f0485011e01d8025058a0b440238aef0ad5011e0c8819f030d00f60d18191046d00ee01d803103ea00940c8819f09e21734577403b806207d4012803b15de2c0401d8191033e14c201dc4ed126a07e44984037881e0eca018c04701ba268c01881f50412012c01b899d1602125c16681cb01960b1425782d5034a0d940ae8287093227c201bc1cb03c6009425782d5034a0b3416280cb133a0d9457786150a0e2c040f3815d02b20da41c0821f04fa03bc01b89ef050e27b420e84350ab601f401e8982806f18541b4838d006e141c10f854f0a9a145403e803b07760f2a01dc1e300760b340e580cb058a12bc16a81a506ca05741058a4f007a2602077c49113360eec2a88488809700c40f181f5133a2c04143866e808f00c406e81f5004a24ec498855515de141c5808047068e0d241c5893f12860f8c2248758808f032c018893106ca0b340e582c5095e0b540d2815d128a037449d81f5160209f430a8369004a2bbc0ac82871286125420e84350aba153c1c6403181be081c065803103ce24a425684af03960d0c1c08941059a0b1416a81a502ba)) (q (ReplayFast.packedGroup 6 0x2a1a06fc4ab0ba207540aa84370992065c3ef409585d2025406f41d589760afc16384cb14e205520e7c75109be1d6a0e6c1b10272068429b83d50075072e1bf8537077a00f20e4c4750a11071e02281ec838b225c05d818b03122a9c26483f900f902d618380b5063d067e2468439090d013e1df804f0439002600482bc815b00240564199801212f20cbc009139d01ce0048072831f00243084185801229fa0bac00915e105b6004816c826b002409a41738012271a0b7c00916590576004824682ab00240cb4033801200ca09dc0091655039e004893c81bb00244b840d58012258a04cc00916c901f60048b5c80c700241ed404b80122d6a021c009163d00fe004822c807b0024554403b80120d0a00dc009003500de18a8473098d00961b68024805f00240db81130296158403a80a7031e2e7400d8043174d00a60cd818d02c900860048021123d006626c84e1118d00260048019005e002400c84d90012006401e8037055a00a201bc13b0bc500a600480190c0a0b74014803f0bde00f401d80e704c20a8418f860d0a86012c2fc40298012006401b803d00760374150831a801300a400482b300f9002604c80090c4e2c8c2dc400989ae0acc004807d0c3e2c8c2d9403b8076018c153801880c700ec06a84e109b20ab4317403b817e030400c80d502aa136400c803b00c6160c0ae854509ea08bc01f85ee82bb0c7c01f82650bdd05560608019054200f2025c275039607240e881e5135a067a004c29d0012012a09dc13b0562006209dc2b50079012e189804a807f00fc0ae803681ab0024036402986460c840048b6d005100be017803c813300245b7816e80ef0c4c263403d81aa00f403b404b950e131c0dd8154809306ec543403b860a0c043064017834604ea008c1fd04122822004c0490032030c0248019002207340e4800904d60bbc01d823f07c62e62004c0490032002400b806702e605d404c81850092006400883fd009613740cc82b30bd5066602b8572830b17bc02b858282eb05cc024801900220ac40ba85ef07fa16ea0bac26304b2175a0b9c1730092006415982b102ea098c26b85de82eb135c2f54173802e002403380490032135404c804b80920064008804b0bda2c8c2d3404b80920064008805700950266192895112a60c8c1908a6a809313640088049007a00dc1f085b88093004401e80490bde099404c8009002e00dc03b8b3701da02ec2c180670b96181402b8095144502660088049007a01dc18e894680ef1364270862e8093004401e8049081600dc59b815c8093004401e8049006f136426f86328023100c00880370132006201bc01104a6100c01b82ef0076126c0144037802200dc2f44011802216ba023c303063d00462018011008e01da0b7c2f1005101de00c802f01a90046201833d067215ec008801905c600bc30f84db0c4606c420285f506060c7c2a2852715d2044c2bd8009002e019c2f48057049a08aa008c4030bea004400b832302de01dc0b780290b1601c419289688277008c09540e7860a0c1c2c640d589c2187a04cc03d0131022e2b680a880c70b8c16e8574805f0ad401e831d04e6018c0b7808b01ce00bc17c84df01a9039e01e85dd039607240e28a1b03f202de1008a0a8117127c5854063802e004403b803d054218242c582b5007a0c7413985f5056a072c038825f146207942ee403d81160a840b98175007a17c42c3825f00e202dc5318543055a0c7c16e85fa807b022c18e80c5007a0ad409d8198807b0c74062813b030a022c09d82ad0396072412d81e5007a018c0e381d3039e12840738a46839f128c1d486e8838f127c0e58a470396072407341c583960724528803914b500f60fa831d039607241378a5109be00f20cfc1cb039208640e889b10a75066626f85e0830f14a42a3418589be17da045c1850276022a0c2c31d02e603120b7c0a302dd060e0e0814282e7004400b831903820fbc0b9417586060c1c2c2416f89562a020b4c3df166d03be0d883e1097100c60d88b188033006401881b301de003a0aecae907c9012617c8048827706cc077cb3712ba0f840d982fd0012005c5cb40df815214cc14240318032003c19e83390662002419f80170b7a2b3c0898ae903620f84033812e8033166400c80308027039c0098a048033185c0078019171e03141f785bc8033003c09d80ef0c2600640088009002e018c2f281590c2e037c198833f03920ad415685db0bfa11640e884331469018e0e681c907c6018a09dc15900120cc40748617001e13745998612822b0f844a4410585f22cc2073c4f70402081c51e40df8062037c07385aa81bf0ad415586130bfa02542bc80df01df137430b40e78bb6039c05f81090bb6179c13185890022005c2f9807704de01c451740e780620ce40e581cd067e073c2bc80c5012a028c2fe82ad0536184c30384dd0c2e0bd425482d90be60c640f2861b090e117c52540e38292118c0ba40df814a0cc419f84571239037625480a105fa29aa06ac25f0bed03262d4852b09e5026612f85f480c70bec03182428117138426f862a80fb01f431784dd0c6501f626a84d70c55012e2c08b230ae101260e681c91695011e05082f3005100fe26c8626807b180c0e885ec80770bbc5b04039840e275a01bc2590be900c605285c4805f17d412b85e88053) (ReplayFast.packedGroup 6 0x58c2118222854b2054585806d083e0fe41fa803b087e2042114c07505fa2cdc01883d9079a138426c82290f661ebc0aa81d284530bf4018876a830f0b7c0e8831f030e08a2098ca6f00fe0d8c0d883df0a3600ac08980a3002e06f457e80cf09ca108c07381310075072e0aa83d2830b28e4369405d80ba006a0abc00f052a01d40ab880f0f5a138447e82a5034201b41578b0a82af01d417e84e111fa203c013c139037e06cc05084a909d6072c48e8b37086e10fc0138179030a116c0ab800503c5072e0d9891d06a2065c21b82c4827306840e58139058b05e423883d2855f11ac0bc42a595d219cc36a88cd028e22e2151c2e305be19a214cc3e707aa00ea14ac4d9120101d603a88ff10260a5410982d6852b01d4124c8f9052a01d447c88ff0f62204c3a782d1041b1f641fe81bf0752263c264846b027501d616280750ed61eb410982a480eb0b1414c807505aa084c151407585320b1403a80c10e9a030c33982490daa06fc46682af168a2c240a384ff07fe22e427a815507d2036c106429985320b5615982c4857b0af43d942c5858a031416a84df0f550b5617982e901420b1408981af09be135447d84ab037e0b520bbc177084e2e4a162c2e905e60fbc26f82c485e7137c40640f581ea05b2174c4df11e90b5e48384d70566240a16ac289034d0b46270890285471354151422783a2089a166c3a316cd0b1626a88fa85872a940b642bd8f5e11843c042b7895a2a52157c8cd14721b52154c1a9025d0a9626a87b285471374482429989ba2042124c4d5120101d626e88fc80cf0f1c115406185ce10cc25a4017837a028c1f181a902260f7457b8a61002e0184073807500cd024e08981af037a028c1ee8a610492039c0338075029a0b44049429784be0994455419f94c2067a14ac4d9120d054609d8150833306c40cc4293860615b2146c3a108210a2608981bf07fa074c53982d7084e0e1c09d851a83e70e140f9428783622ba40ec835d06c212e2142c2f5007e12da0f9c1f3008a049a088c4a30742044401d427d88ea2cf4164827d1592116c1fc83f500fa2b7401d427d82a62a5a139c4a9166203b40d6844305820afc1ec83cd03aa05540c98429098e0fe403e426d88ee11b401d4259877e14da048c149012109461fa818c849b11d40f0c1d3001d07160d9850503c607840e2420b87f2082a01bc3f9006d091e0e0831680b70ff402d4245886e039a121c1bf033108fe2188094847b1ff403886a88467261426f84e109b2246a118c2f703560f04582411f823e01a20a8c11303160544095851b0056006a111c11301ce0f445d04133836e04ca10fc0450a31087626c8774813b027442388e50866243a10dc6df00e2235a106cb15047106460528830828b064c0a24007800e064208ac0070229079e003820c839b001c0f341cb800e07320ccc007039500be003802e8013001c00440ad800e02b20cbc007033105e6003819682db001c0b64135800e04d20b9c00702e505be003816e8253001c0944155800e055209dc0070275039e00380e681bb001c06e40d5800e035204cc007013101f6003807c80c7001c031404b800e012a021c007008500fe003803e807b001c01e403b800e00ea00dc007003501960bc84ba800f114c003859f09be01942cb41b5817e06d2032c0c300c908460de80ce841f10641de841a804b0804012420388de054c0bf41c5836612fa0d1c35506a612da0c8c20f0882071201cc203007105d60118af2828306fc0a04123832a048a06fc0df0cbd013e118804e802f064400b413187ae270a094c4a91295048e0d18174822b0c540f384ca8223054c21440d185c20344270875e81a30b8416e82ad0e8d033e2548110819b06fc0d340cb88ba08d203fc1b10229001e09180cd036201fc06780cb01a20f840988b37000d048e06681b100fe084409181bf018a2cdc1f085be824703340d884a9043629c4003893681a3088c00740cd88a6163a03fc0c300fe0acc0918b23031203342d8407f85e20acc25d83330682034406582a700fd048e00380cf019616b40d8812880cb0a7411980650566087c10984dd0b810196305821d02460acc15385c900ca180411bc2750129048e2da81a9024508ce15982330c621374316423389ae1354314421d843a15fc26f82b30aed08460518210845b025c2ab422585f2130a111c4d90c49087610e857c843f188426e861c843b13742bf421189560704538404784be011a066c0cd019e16942d6813d07fa0842091c0d101960592032c0650c521724218860080cb01942e1842d0b8d019621784330bfd00560a48122800f001c00a806515d22e7a10dc0a1095206cc538421386262d1a108c4d70b6d083e238846b00fa02ea0c6c3cd041e2a1c15f82cb0a6e06341e2420f8312065429b82c3078908360b98a9e841712040ee414187fa133a041c0830a2227ec0448a2080e7015c326406782822e34039400b801600040334209894a0b9c29e41fd89be137443982b310f50326064822e83f30c2412e81e504a107d608d821a81bf030c43984d909be21fc43e87df0f0a06fc06f41ed88e210041e941e7890211f401d41e383660bf405741dd862a131a06fc1b10ba2072c43984e110f6225c0d0814310d6037c43783d504ea12e459b80ed0856197c04a882c83970c4c17884cb0396)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0d680a3047e09440e6832f07f2067c025811d09722b640414289860a0c9a063c0c712ba0c3a13bc25f10cd05ee157827702f61f440d082c282f72bd40bd8288855f09dc1578764858713643eb42af8ede09cc10e428989b2208a142c35f15b509de13b84df0fa909de13b84d909be2084161882884ef137c3b9426d89b2137c42b41a589be213a0bdc1c1034905be1f78232827b06dc1fe8445024604f20afc1bb08ea057a097c195033605ea055c16f161e02aa096c12d025e0d8c0ca839e82ab0be41ef84b7086e25740c4835104a20554546803a84ab0f7c128895d050a06241fc84c906f21042105c2f5096e105c225843b01cd065e1e683d900fa09b413c403f84a2079c01f4173837e0d440b981970316082c0bc81f50075082e21b8aa682e70cd420081ca805706cc17e8b39005502ce53384e7016500f612881d3168e0afc01e403f84a20a1401f83d902e601f20e6c20b039908fe12882d91592120c14442278362069422189dc827306fc09c82bf1686132c1ff82ae82e705cc13b421984ea08fa0b7c2e504320954113410187fa074c2388100812b10cc04a415183761424543816f08fe120c1fa815108350cae0b98508824304840f542eb88ce08d2055c2eb01550bee0b18ba08243071c1c08a85027d00a6090802885b3094417d81e78656079a144c47f02e601f416c41e787f2079a0d0c251006203bc0d082af057e0a220abc25102ae0f6429b4289886e131c1fc803a841b0ff4106845b16d5075614480cc834b06a4255844301da06841ea81d4826b03bc1288b0b00da0dfc02540238232008a017c135034a00ba1a5c25f11610d26270867e868f138446b434389c21ef21a0c4d909be1f1213cc279152d0cfe26c87c0867b137c34340e989b203a2011c1b71561008601180208673136426f86e68667138436f433189c221ea187c31d061e138448b432d89c21a12194c2570ffd0c9e18187a4846301545a0892e804f0634013418f833608c205cc18f01710c6e0d8855e84472bd41114317801203ca017c1a9005d0b0627088c0839b09440d682fb00960b0425c83d900fa073456a430989c2137c46e42fb835a012c25d42f785be0b7445a42e989c2207a16cc1ad089a12e2074c4e10f8500ae074802b03c50086089802085af12a459b82fd00ca0a620a8c3a3007503ee29b84b905ea2d62010c0fb02a200840d342a3803a24dc1e38b7682a3054c07e8150848f10c43674085945e0214501421b86f604320dec10d05d2041a0cec2e105be1fe2069c3a301a5002618e82a1037a2ba41198315033a00220dec2470542002427084d90546086c0778a13087a077400c868511be08bc2798a6314721b940de882683bb09440e6803b07f20772151cb7b0435091e151800900620bd4077842b07c22cdc0d882a109c21364123811302ea01fc2af8ba10d0a23c442a802b157a05841f68882848f0a8427084d900120a8c077803105ea0cb41f08b3703620c7441380c51616091c0e6800306c62afa151c2a10012086e18e8233062a06765a3811789c2137c412408b85c6022a004c00915d204a408b818f89c2137c48a412989b2137c48c4117863a060c00481090189002614d82c509c2136426f82a111ae23ac4608917122a086416e81291426045c33f81470dbe028c036818f0011045e48a8a13122e0c5446b8117166e086c36f83d5039a0672094c48510f606c418a88d7043223ac42682a3025219fc117805702c213e421580678a52019c25c41298956235c05083eb05fa247410d86df05b22d64094819c855315b41174117822e060c2758918822f24541f5891681c3039c070400980da091c0048003157a045c1de82a882eb0c545a340e1822606a457b812b098a104c00580e102e909660d4898a8013091c585806d001a000c004412984b204a20dec1b1037a04c403f855f05ae0c5a179c85711e602a434342f1960204b2151c1b1058209e425d82a30a6d0ba61ac83ae8423044c10842d780562af205dc3e1017503362558113019901760d7805d015d02065168a1f010228ca121c2430d990b5626f88c285a30fa41eb803a858b097c13288ac816f286c01c80b714a10a9613382651111017602c805c85470f9c22b429785c20b7c464429384be09944574243886610b435b407987fa11a2027c04f00f108a622e81d282af05cc0e9402785fa009a079c07502ae090c11482b305e22c8c1ef8169096e10ac4ae81ad031209ac153876b0836105c10986ef03460e4c07380f30c8a0a4c26b87b281e703c4079429391c6210c0b08870845301d40ab8243164608a414987950c8a1a540a3879c852703040ab424382ae01d414988fd101e0a5c12181b10f590a5e26b890085270acc0ab42298186055a0c2c1b1112d055e114807502ae2ba43d541578452055c03a88b711960a4c338822f09e6298c406829711f60fbc0c24297901a029426b88f704461eaa149cb7b0f55088e0d883e101de068421b82228453055c03a822915d21dac27084d90f5e06343d9422982ae08a414980c4831b0ff40c68b47057e074c238846b039601f456e4293852e055c11484d905460a941f788bb0cea2344149822e854b1dac26c84e102ae08a403a82a5018905d60ba813e855f06840aa42a581de00c416383e103620a9403f8113037a0fbc1b180cf120a) (ReplayFast.packedGroup 6 0x3400384d911d900de07e84790301003601e8053000e00dc111800d017e2cdc1e3816909b21e943cd869f03c608c451c400d80a600f401b8223000e011c1ac84d90f4a19343cd800d045d01ce26c8072808f001c029803d006e088c14483df044a15941a8843701ce07d401d8397082209a426c87a50c9a1ea40a18792800b0c740f180050542011a05ac3df044a0d4421b80e703ea00ec1cb8412806f00f400380e9062e03bc1f0803108562cdc17a8037046e136427088f0809f0bd410584b704de112c21d83ab01b9011e13d804e807b0c740038233056a001c05a834d069e02f402382dd007a0cba064c97f017502f60038267067a022c181832e8177136426f8884816b0c7400380b4808313640204053800e014c18b82d905ca2dec05d80ef0856136440582370cad02d6156823280a7001c10e4047817e0ce2020c4df119100de26c832c800f011c01b8007063a014c5a68139004e05cc079806b058a09c454c8b0b00da111c0f9846b02f20d1424f80b5145228ac0938383144a079402040b595221e62051cb690191014e01b80b500da2c2c223804703820c64051800702b2278c1e180530edd02d6023800700bb0c7403d823d0ede2ba41628271145d014e06783b90179011e003803700a62c2c036846b016a05e4023831d01b2073a029c0b5000e04d40238317060200dc26f88d91472097c038850309d22a64029811b046a11741e983f3049e0aec01f4053967a11d40af8053057e017205ac4df000e2082023c00702cd00fe46c803d808e13f451c4033812e00ca01bc007006e0c5c1a140378602001c18e80b9006e0fac1a4806d07e6070418c8347007a2ba416080bd00de032201ec007068500de2708037037e2a64003831d01721d641a181130fb20b5a01bc00705d100ce14882b9016900362968046800f13840068159000e00cc1f783eb007a121401f817b006e1954403825f011500f601983ef000e138401e83170ee100f6019806d16160dfc00683ef000e1384145848d083e03bc3b84033800e138401980f3062e05d43b8403389c2001c0068159063a00cc0f3803f006e034c54d803c81a71aac4038a3905ba0c1201bc7ff01f61e8a019c00709c200340ac8033006e1f8407d8786806f001c270800d006e2ba40694037800e13840068159006e034e3b881d308ba08d434d403781f62dec3558655028e1fda019c6c510ca1ffc1148234800f00340aa831d000e05b41ec816d074226ba003c00d006e03cc0aa827d000e06840c684a70ed21d9c12f81cd0d210036006803307de045a019c00d064e034c01940d183ce0342069c17500ea074c22e84df09c208d444081e70ebe034607882cd027900ce08b800d863a00cc0068051837e074c1fe81ed07a211ac03189470201003601982a101a20564223810300da05b406981c11616028c2558127001a014412581b5034d034626f807501a2116c1f982b5032e20043f7807114722a240fc40d189be01d415681970fc62004170826080670a84019811103a60ff45a381ed08d60b2c03181230742104a019c03301a22a641f78110832709941a5411189be1c0a019c2ad167a0b2423a81e708b60fd408881bb166a00cc37440d180ea064c1f7820d03a6117406884df04ee08d412b40d181a2137c3c4419380ea02fc0ce83010325067626f82650ff1064e0ce8197063e150c26f8a6306c5034606881cd0325065e26f86ac8327137c347412383da048c0e5414384b6022a01bc0370286064c0c48279032e0c2c0ee436589b21a020fec4e11099059e26f87be823707f443e4101966a2ad40b3811b0752040204ac275012907ce0f98b0a86c725fc3f140338302080c0bf80330316066c545812a851f0c0418f80b50a86025c29a886d051e217a187c14b16fd03ee0d883e101f600f217cc2f9061d05be0b780b885f7066c17d42d7835e0b5a0bbc37102ed0cd6187890c83cf0cd40f342118146084213cc46d04f10d8608f87ce86bf056408f41258362049216bc0a105ad05de0cd817680cb12b4032435985c60b7c3214353854201d212bc6c304ae1b1a0b3c3fd156a059c1a981ca8247048c1e2417d883e05f209bc4a315c2131a011c4eb0189006e0d5814b026e008c597896d003501ce039879a82cf0ff420b40a782ce0ed2011c0a7004507960f287a0869b137c1a6435588be1c5a1a7c4df09b222a219ec4d906790d3626c88f2865f137c26c88e0855f117c1574329870e2b8a193c4e109be1b8a09ac4df0dc1047e09a811d023e1a8426f84d90faa1f5c3e8800702aa09f425387cb0f921f1c12b82a1039a1f3209ac11f0269098612f81cd812e02d208fc4df023d061e1308186823f047c156811d063a031408e811f039a13ac1708327060e0c7c2a18a63147220020e6c6ad09b21abc13986a8823f0ba408e81cd023e045c22782cf094e138440887f709b2209c11f87e1012e0ca405a41cd85d2045c0e682d989c20b6208fc4e10d5501360a581ad0142078c21c8165173a013408f432784be2002182c4fd008d0b8617082dd10110be609482f9166204a2172c4d909be20a216cc4d9104d0b0e180830311990abe24982bd08c61e2a0bdc3010606233a08ec17b023a04d627087d2823b05ec26c84e109be207c4138825026a0fac0d6895d0239067e27084df10a50476585806d0382)) (q (ReplayFast.packedGroup 6 0x121a004c005002e0024006800f004e212c26a884916f61dda013c005041a1dda007c005001a002400b8847000a028426e84d71092212c0d983eb03aa1dda004c005002e0024013802b09aa00bc019895f000a003c1f780510d1100ce002800f006600de00287ba805f0014007800909aa00ac01384b1002e02fc10686dd10f2025c0a4897f0a022b2c28983a901d605c2015c005004e00242588017001e2cd40ad8aca804f002400b802700560014258823309ba05bc0e9887501961b62015c005004e00242588017046613740688752804f002425880b88013001400b8009004e00ac007802f10ee0bac5ba402f800a056c3aa402b804e002400b8037005e02fc015800d013200fc344800505d61e0a01fc39712e500be00b802f001100de0048017001a00dc04c4027800a002400b802712262dd4002803f10ee08d422e81e0807f00141264027800a005c01387bb005f0014111800e801300240178005169e00f617e80050062003a017c00505a5002605f800500121eec0178005002e1a5c002800d0067074c22e82350f0500be00287b9000a005c17e81b302ae003a004c005002e02840d78113005e244448986dd001e24741f0807f0636038c5d080db00b2002443c402f835e005c050802f03aa02e2017c005002e03ec00740178186005a011c4d509ba215200bc005002e02941b04021800a102200dc0050149005e05f80168033135426e88f0802f030c00286a700320ab40618005002e200c21982e7001a09d4186809f00321fec51c84ff0a5e15a410480610eda00141e382b505060424110826f15261cba00cc0c3002e00142a44017818600145be80c3001b00140074009822606dc15b80e7022606dc15b8a7301fa008409d812a800f06a406b87d905a22522002c31d000e00240028129066a0034275860e801b001c0048005063a0cd409484d90c1e0d9417c80ed05c623141e3822f00ae13e4294822b11b500160048005000e005c006801907d613ac35a4019802e002400280bf0269005e00380170032006c08280ed1662110c15f8227026e11ac011811d00da0a140bc40238032005c00d8009044e001434c401b8032005c0048005000e196c35a811d00da060c0b983f3058620e405188348033005c0048005000e069409a811d161601b42358179154a059a00bc009000a001c18e80b903fa0ccc1a481ad023a01b406382e3068e0ffc20082c1045e012c02b806709f100360048005063a02e41f58332801300240068017059e113c00d8019004600bc26c803301da0a841e382b501e60c04039879b0f52061c3c94033802e003400d801900460024074402f817e0062011c0ef07c2058c10840198012003400b80050031006e1af80168033136427086e515ea1a7a00bc009000e00cc0068017023a088c0174017800a001c26c86ba801b00241978009000e09b4006804104ca136414b800506720474181834101260aa419e400d800e002413680050672047400b83408013001400484e1001a00f45a3818d057e00c434d400d89be00240028327007a083434e4005800e0c740588005001a04a419a80230c1d003600680b1063a006c01184df0032001416a82df007d006e00680050162001c0d2801b0cb6009c02e401b800e001400c8835028e20e200cc00d000a006408285391586059a00cc00d000a02c400381a502e60172006c005001a097c1a3400d863a001405c800703fa003416082df00320d2402683310686073418b4019800a051c1a3400d800a0c7405c8ae906850016006800504be099400c805300360b3c15a84d90549006e006800504be0cba00cc007063a08cc01982cf00310016058831d00360014011801b000a0b3c006800701d203bc1f08031142610f459b82c701c2047a002c01b0a722cdc003800d0066247421b805f16a60bf4050803d044612a4058800480bf00340038033003602d401e402f800e00ba029c00709b220f2019c4d909c22152017c4d90ef9006e006831d04660d4c01e800d0036010416f800704da0c741198307063e0d042a18a63005e032200dc007001a09b418e8233007a0d0418b8ac3055a11ec01781cd01750036006801b04e600f40e981ed08d600cc129805300c6137c0c94053968e0b2c0e9846b07fa0a340914033807a00340e9845d166a006c15080f3055a09cc15a803309be219c43682dd051d006e00680070036063408f401b801a001c00d807500f2047a00dc01b04be001c26f883a80370034003811f03a62cd422e84df006620ba006c0070036003401882bf168e047a006c01b00a60b3c00684e10525003601e801b00a6074c0ba823f08ba03cc270800c80a7001c270877a803702c4003819f003606a401e83fd16de075200dc007033e12ac058803d03a60ff45a38175037e2dbc15f8539035602bc00d8b9b1572014c0d38119173a01a2029c1770289006e01e8175000e067c1848539168e0afc0d580af03a611740df83fd0956017c00d81ab05fe066c0a6815c8037097c29c8007033e017c07980330116006c029408b89be13844404053800e067c29c81ab01ca063c0ae403d800e047a006c0330f0d002600383ef0239001e0068007067e002414a830102522ba418e8335030a0bdc01e827509b22314132808b063e0d942a2891d0a5e10ac14181d1011d011e06a8180807b) (ReplayFast.packedGroup 6 0x1b4045804b001a011c02c404b80da022c029804b003604e407d800c80db137402a806d0542040a036c14900da137402a82ad012a046a02ac07f00aa024435f405580aa2294574879080ab01e4061806d0d7e223451c84ff09ea0c44177809f094a0bb411c889f0f22015413583e304820a9c14e82171122075c44a407f818201e2013c8a3012601fc0138b230f25024e159807e808f12c402382b3009d011e1598047137a017a023c0c501260f841e683d90372011c101807d01f200ba049c093082e104c1d383a9013a00bc049841309420e5204ecb2315d209ba049c4b10566013c13e89bd01260e5c1d4802f044604941e184068127024c20d84b10566013c1ec83cd01aa0f84251809d0049024e2588093064a013a049c3250126251c4ae818b031212740bf409388160ad4049409d887e0912049c225072a09ba048c887012201b40a3888c8123030c03c408f818601b2043c1470fd101b605f806d05661992036c0bf0cc601b426b8666810b2c040b2406d8426193a02bc05710be01b426e885c80db0acc09440578efe04a4591885a806706dc5d64023817604dc08080e30171006658e8032802b013c25880190036021415680148033124c02784b10465004e01180190866004c34180a909e6298c51c88dc803323bc00c809d0426201a011c853109a027401182130fa5013e0068087006e006c017803f0226049201bc087001a013c03a806d02620fbc01b805700db2ba4012405787be0ea41a88225086e037201bc03709ae033a027c01b00be013c062403183620f840d0803101de0afc17a812c809f0034043804f00da006c02f82ad00ae04ac05e811902c210ac07780d280af013c00d805f00ae00f411180a080af013c03682ad011e015c0518161085603bc06c408f81a2088c088405780ae013c11784f90a522ee41e38ac480db006c02f82ad01d6024c07480bb00ae02ac15a8148809f023c0ac801302b201b4056811d009e033c18d821101de0b6c581404f89ae031c01b809107c2013c08240ad8132029626b805c80db01b41fc83ef04a204f401280a1013206c404880ad0221023e00d802107de0d82043c00d0196021c00d80da810f0144043808f02de0512043c0510286047c07184d70492021c0ba814480a3051400d805f0282036c0288087023e02941508249055a0ad4084808b015213ec589411d823a135c091415787de0032083c10f1652041a097c2af05790106020812f0ebd05563a2874909a21d1a097c4b100821d14219870c816f2a8c1ab4039947e29140fd8a02802f2ba400b4011825e02dc01c8010829b118c1aa412f816e04bc10281f7142904be50681ff14a5025e0a688c1012e1e643fa8155118a06fc0cc812e82ab135c460414d8566025a097c4dd118503261ae82f0807b00f432586490192135c32682130c8100f615980c8806b00d401e40e784d6106a059c7130e561a2c059873281cb06dc0788b21025e054c59d82cd01cd01d6062801b00bd01ce0f58523043501a603480750d6901a6039865b01ca01a427f84f5045e20d4159884d09ba213c5748778800b00145da409d800a02720a4c00503210516002881a828700144874141800a19ea09ec0050fb904de002865c826b0014415412b800a2182094c00510b1048e0028874823f001443b411d800a21e208dc005111d046600288b2822f00143644115800a21a2088c0051005042e00288e4821300144734105800a23a2081c00511250406002863481fb001435940ed800a1dda075c005106503a6002883e81cb001442240e1800a211a06dc00510910366002879e81a700143cb40d1800a1e9a067c0050f6d0336002870a819700143aa40c9800a191a063c0050cf902fe0028660817b001433540bb800a196205cc0050cf102d600287408163001431c40af800a1d4a052c00511a9028e0028862814300143284099800a206204bc0051179024e0028836811f001436d408b800a226a043c00512250216002891080ff001444e4079800a226203ac00501822112039c00501862112034ca391071009e01384d700d1009e45284d5114d005e01384dd002d01a626e88a880cf12b4257803a80c706fc5844061837a0eda019c1891505005600289130cfa21e4425801511d100ae002802b0065017e00480f30542004a01ac0350d6210b435c4035885e091a009c0c3002500be00286f0804b00143b64013801203cc0068013046605d401740138026003405f803303c62cdc0b4840f17362ae40264013800a003400480f3053e0a6c019801308aa027402f87e5004a05d41194025800a027422a8033001203cc374810b149a28dc5038a3b046600d42428a7d149208041b681e915a2009202fc005149a281c52182071132137444d4013801a0024079829f053600cc0f181c5123a05a45ac8b9b00a62a3c009405d800a207202cc0051132135c44e4053800a1e32026c085010e02344fc404b800a1faa020c0410e8e10bc3844041885a10c4387403f800a1bfa019c00901e60a840618032807b090c3714033807a08cc01e8033017e06bc00480f30142033418a848501720ff40a083f714c900f6019800901e60bf459b803107ce0f5419a81bf022900ce01e802f800a0cea004c005001200ae06180a48013030c0044027922a135448b401789ae2462007c42707f6))) (q (q (ReplayFast.packedGroup 5 0x18ea00ac04100160044591874308621d62008c02b00e1002e0348b230dd500060008007800601d2000c003054e0a7415980c301e60c941918321002a0094245802900022d641e7800b16460a1c57483b70e8600440368381027e00bc03780b3000e009c52c400b864a1bcc1fd82cf083202dc03580390105000601281ef00021bcc20c841b041e0f1c1ad803b15da0074033842101360042000c48b01e6044c01880010112005c045801103e20114005802f0476020200bcae908aa06a404281210021000600b83c7003a022c00f801103620a640f8843d00ca00040058018806300c420c40298e021ba40e18b2308aa0f3c0d481ef083601e409d802905462982012c02b004a1c0459183cf084a07bc03b8031883601e4576835d00210096031817d1689005615982a7002a1424012802b8de6084c37440258086115453d81a9061d0056159829d054e009401581a902960054042870116460bfc04e818101fe0042015cb5908aa07bc57182870302148c00840258de61ba40db801516b211540f78ae3083605fc0a9807c802b06dc57d83291325003e0198b49001e15ba001c0c1001a000c00a8025007e00ac22380f4805700540018047028a135402e4003802a006c012800d013213740a280a5036200c4093895d000600aa00ac0150182003200ac0c1002900be0a6871508ce1d8200ac015005e0394025402f802a006c017811302ae04941194015808e0fbc56583ef008e006c02f80e500a2135400a409b81360d7204ec27f066e029a04bc1170d961a4c352809704261b4204bc117012e2c8c365409789aa1b3a00cc19503120062003c263000d024e12e8006812307ec003408f83ee001a045c1db019102260c582fa810f021c26b84d51049021e41384dd105101fe580801080572b040158abc809f013c2474039800e087c01c40718dee135c37a406d87120df40084059885a10bc4204057825e1f0c233878680ab283c0468a56809f02340448a268097013c258816e807300e45aa89ff03fe28f2008c2150022001a013c1d1000f009c0368055000e015a013c0070fda0164025802706260bbc036826b12ba0b3c1ef822504aa09440c48b590996107c01d81a301cd0166025808f000e1f9c0038087000e012c06086a280af13743f7405386260542003c0530096016400386c104261af2003c007004f014c013400780fe012c1898213037e066454384cb07e61174450888b09ba01c451c831100aa140c5a681c908d613a407980570b5208d404b8723000e01a203fc05300961e4c109878e80f30f8c073405380a601b6159804a80b30304025405389ae0152025c01b00be) (ReplayFast.packedGroup 4 0x5e02b80f2802b00540468a11011e286200aca5914be024450f40138022001c109800100160e6c1d1832501860acc14e82a700062c8c00a83e30276076400980d70352053a009c0f308aa0134037821f0025005600380111646084c000800b07360c9414e80f301860acc153800304b211540268b7300de0e940ef8013802e00d400989b509fe13d426b805905e5003e003800100160004008800705660e8c00780150002001c008800f05662c8c1928053010d005e02a8017011a024452e4017942e023c50e400f85660a74109800e802b0c8400a877509ae1dc200ac32b07ea0122008c001002a001c06182b300220c9455d83af020e0ddc1be80d70ede04fc53a804e802b000400382b3054e030c14e80f3002e00540788b6700c20de41bb8132802f207c03486530432201200ac007053a03cc06182b3054e000c0348015012e23ac071886a802b005443d867f01ee1b7a00ac21901be038c31b4011800e0004005c29d054e0c94086810f0a4601fa000c00b000e0a741538001064a05ac5808011011a013451f8091038e2912008c16b1602281c50189fd13fe024c14087368017001c06182b3053a0a9c008870d00161c3c03486f909a2084c3884011802a03cc00880171646006437e821302a9006611b863f09ba18f200bc743046e)) (q (ReplayFast.packedGroup 2 0x16c09a400b80020ac415a82ab053e001c07980030012003400580af02162c3404a80368017086405a8097161a038c08a400980360d84050809904320442003c00901e5000600383250002000c03d804c80030004003800b064a003c00882b3053a0a9c00182130916004c00b8073002a077c01683a50105) (q (ReplayFast.packedGroup 1 0xaac00380f3003600240058023000a003401e805b0161002e00082b1056a0aac14f800701e6000c004801b0016038407e80ed01d20084116800d019a) (ReplayFast.packedGroup 0 0x60004158829f056a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16451 : (runProg 6 (evenMask 217) (s16451,get4 s16451 0) p16451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  intro h8 h24 h32 h64 h72 h76 h80 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u32 (R u24 (R u8 Z1209 8) 24) 32)
  have u22 := (R u32 (R u24 (R u8 Z1215 8) 24) 32)
  have u20 := (R u32 (R u24 (R u8 Z1218 8) 24) 32)
  have u56 := (R u32 (R u24 (R u8 Z1221 8) 24) 32)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u31 := (R u64 (R u32 (R u24 Z1615 24) 32) 64)
  have u30 := (R u64 (R u32 (R u24 Z1621 24) 32) 64)
  have u28 := (R u64 (R u32 (R u24 Z1624 24) 32) 64)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16451 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5564 u23 23) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1828,(R (R (R Z6830 u28 28) u68 68) u92 92),Z1828,Z1828⟩,Z2831,Z4666⟩,⟨⟨(R u8 Z354 8),Z5705,(R u8 Z354 8),(R u8 Z354 8)⟩,Z2156,Z3042,(R Z5189 u56 56)⟩,⟨⟨Z986,(R Z5859 u56 56),Z986,Z986⟩,(R u45 Z2383 45),Z3463,(R (R (R Z5336 u20 20) u23 23) u56 56)⟩,⟨⟨(R (R Z1410 u75 75) u92 92),(R Z6276 u75 75),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,(R u113 Z2613 113),Z4184,(R Z5448 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5582 u23 23) u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1930,Z6893,Z1930,Z1930⟩,(R u113 Z2927 113),(R Z4714 u56 56)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5784 u56 56),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u108 (R u76 Z2278 76) 108),(R u108 Z3092 108),(R Z5222 u23 23)⟩,⟨⟨Z1128,(R Z5956 u68 68),Z1128,Z1128⟩,(R u108 (R u80 Z2468 80) 108),Z3642,(R Z5377 u20 20)⟩,⟨⟨(R u93 Z1496 93),(R (R Z6504 u28 28) u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2665,(R Z4308 u20 20),(R (R (R Z5484 u22 22) u56 56) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5637,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1974,(R (R Z7691 u28 28) u92 92),Z1974,Z1974⟩,Z2984,(R (R Z5088 u22 22) u23 23)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5811 u56 56),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,(R u109 Z2314 109),(R u64 Z3216 64),Z5276⟩,⟨⟨(R Z1198 u88 88),(R Z6016 u68 68),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u113 Z2519 113),Z3756,(R Z5398 u20 20)⟩,⟨⟨(R u93 Z1595 93),Z6560,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2719 113),(R Z4410 u23 23),(R (R Z5505 u22 22) u56 56)⟩⟩,⟨⟨⟨Z292,Z5675,Z292,Z292⟩,Z2041,Z3006,Z5152⟩,⟨⟨Z926,(R Z5837 u103 103),Z926,Z926⟩,(R u45 Z2332 45),(R u64 (R u32 Z3283 32) 64),(R Z5308 u56 56)⟩,⟨⟨(R Z1332 u30 30),(R (R Z6128 u28 28) u92 92),(R Z1332 u30 30),(R Z1332 u30 30)⟩,(R u113 Z2556 113),Z3857,(R Z5416 u20 20)⟩,⟨⟨Z1763,Z6620,Z1763,Z1763⟩,Z2775,Z4584,(R Z5529 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5570 u23 23),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1837,(R Z6839 u68 68),Z1837,Z1837⟩,Z2867,(R Z4680 u56 56)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5760,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,(R Z2187 u74 74),Z3047,(R (R Z5193 u20 20) u22 22)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5863 u56 56),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u45 Z2393 45),Z3498,(R Z5345 u20 20)⟩,⟨⟨(R u93 Z1484 93),(R (R Z6408 u28 28) u92 92),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2617 113),Z4236,(R Z5452 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5586 u23 23),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1947,Z7001,Z1947,Z1947⟩,Z2942,Z4722⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5788,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u108 Z2282 108),(R u109 (R u93 Z3141 93) 109),(R (R Z5231 u23 23) u56 56)⟩,⟨⟨(R Z1142 u88 88),(R Z5980 u68 68),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u49 Z2505 49),Z3675,(R Z5381 u20 20)⟩,⟨⟨(R u93 Z1531 93),(R (R Z6524 u28 28) u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2672,(R Z4350 u22 22),(R Z5493 u22 22)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5645,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1989,(R (R Z7702 u28 28) u92 92),Z1989,Z1989⟩,Z2988,(R (R Z5098 u22 22) u56 56)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5816,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2318 109),(R Z3259 u128 128),Z5293⟩,⟨⟨(R u29 Z1255 29),(R Z6034 u74 74),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2524 49),Z3765,(R Z5402 u20 20)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),Z6572,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2742,Z4462,(R Z5512 u23 23)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5688,(R Z296 u72 72),(R Z296 u72 72)⟩,Z2068,Z3023,Z5159⟩,⟨⟨Z934,Z5846,Z934,Z934⟩,(R u45 Z2336 45),Z3335,(R (R (R Z5313 u20 20) u22 22) u23 23)⟩,⟨⟨(R (R Z1356 u74 74) u92 92),Z6138,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,Z2575,Z3874,(R (R (R Z5423 u22 22) u23 23) u103 103)⟩,⟨⟨Z1789,Z6664,Z1789,Z1789⟩,Z2779,(R Z4608 u56 56),(R (R Z5543 u23 23) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5574 u23 23),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1856,(R Z6846 u68 68),Z1856,Z1856⟩,(R Z2887 u128 128),(R Z4696 u56 56)⟩,⟨⟨(R u65 Z452 65),Z5771,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z2212 u44 44),Z3051,(R (R Z5208 u22 22) u23 23)⟩,⟨⟨Z1042,Z5867,Z1042,Z1042⟩,(R u45 Z2397 45),Z3572,(R Z5351 u20 20)⟩,⟨⟨(R u93 Z1488 93),Z6416,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R Z2652 u20 20),(R Z4276 u20 20),(R Z5470 u22 22)⟩⟩,⟨⟨⟨Z88,Z5612,Z88,Z88⟩,⟨Z1960,Z7137,Z1960,Z1960⟩,Z2962,Z4730⟩,⟨⟨Z724,(R Z5794 u103 103),Z724,Z724⟩,(R u108 (R u76 Z2286 76) 108),Z3158,Z5240⟩,⟨⟨Z1146,(R Z5992 u68 68),Z1146,Z1146⟩,(R u113 Z2509 113),Z3710,(R (R Z5386 u20 20) u56 56)⟩,⟨⟨(R u93 Z1535 93),Z6535,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2676,(R Z4358 u22 22),(R Z5497 u22 22)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5649 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z2002,Z7733,Z2002,Z2002⟩,Z2993,(R Z5110 u23 23)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5827 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2323 109),(R u64 Z3265 64),Z5297⟩,⟨⟨(R u93 Z1292 93),Z6070,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2532 49),Z3795,(R (R Z5408 u20 20) u56 56)⟩,⟨⟨Z1723,Z6588,Z1723,Z1723⟩,Z2764,(R Z4498 u56 56),(R (R Z5517 u23 23) u56 56)⟩⟩,⟨⟨⟨(R u8 Z309 8),Z5695,(R u8 Z309 8),(R u8 Z309 8)⟩,(R (R Z2080 u72 72) u103 103),Z3030,Z5178⟩,⟨⟨Z967,Z5851,Z967,Z967⟩,(R u109 Z2358 109),Z3430,(R (R Z5322 u20 20) u22 22)⟩,⟨⟨(R (R Z1381 u28 28) u31 31),Z6154,(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,(R u49 Z2588 49),(R Z4132 u22 22),(R (R Z5428 u22 22) u23 23)⟩,⟨⟨Z1815,Z6704,Z1815,Z1815⟩,Z2783,(R Z4628 u103 103),(R Z5552 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5578 u23 23),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u45 Z1873 45),(R Z6854 u68 68),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R Z2891 u88 88) u128 128),Z4706⟩,⟨⟨(R Z536 u12 12),Z5780,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u108 Z2270 108),(R u64 Z3063 64),(R (R Z5218 u22 22) u56 56)⟩,⟨⟨(R u93 Z1082 93),(R Z5871 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2424 109),Z3620,(R Z5373 u20 20)⟩,⟨⟨(R u93 Z1492 93),Z6432,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2660,(R Z4296 u20 20),(R (R Z5477 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5628 u56 56) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1967,(R (R Z7514 u28 28) u92 92),Z1967,Z1967⟩,Z2976,(R Z5083 u20 20)⟩,⟨⟨(R Z750 u31 31),(R Z5803 u56 56),(R Z750 u31 31),(R Z750 u31 31)⟩,(R u45 Z2298 45),(R Z3206 u128 128),Z5245⟩,⟨⟨Z1193,(R Z6000 u68 68),Z1193,Z1193⟩,(R u113 Z2513 113),Z3724,(R (R Z5391 u20 20) u103 103)⟩,⟨⟨(R u93 Z1591 93),Z6548,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2680,(R Z4368 u22 22),(R Z5501 u22 22)⟩⟩,⟨⟨⟨Z281,Z5667,Z281,Z281⟩,⟨(R u8 Z2034 8),Z7746,(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z2997,Z5122⟩,⟨⟨Z921,(R (R Z5833 u56 56) u103 103),Z921,Z921⟩,(R u109 Z2328 109),(R u64 (R u32 Z3274 32) 64),Z5304⟩,⟨⟨Z1307,Z6096,Z1307,Z1307⟩,(R u113 Z2552 113),Z3830,(R (R Z5412 u20 20) u56 56)⟩,⟨⟨Z1759,Z6608,Z1759,Z1759⟩,Z2771,Z4568,(R (R Z5524 u23 23) u103 103)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z5701,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u109 Z2121 109),Z3034,Z5184⟩,⟨⟨Z971,Z5855,Z971,Z971⟩,(R u109 Z2363 109),Z3455,(R (R Z5327 u20 20) u23 23)⟩,⟨⟨Z1404,(R (R (R Z6252 u28 28) u75 75) u92 92),Z1404,Z1404⟩,(R u113 Z2603 113),Z4172,(R (R Z5439 u22 22) u56 56)⟩,⟨⟨Z1821,(R (R (R Z6737 u28 28) u68 68) u92 92),Z1821,Z1821⟩,Z2818,(R Z4648 u103 103),(R Z5557 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5567 u23 23),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1830,(R (R (R Z6831 u28 28) u68 68) u92 92),Z1830,Z1830⟩,(R Z2834 u103 103),Z4668⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5706,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,(R Z2157 u44 44),Z3043,Z5190⟩,⟨⟨Z988,Z5860,Z988,Z988⟩,(R u45 Z2384 45),Z3464,(R (R Z5338 u20 20) u23 23)⟩,⟨⟨(R (R Z1411 u75 75) u92 92),(R Z6280 u75 75),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,(R u113 Z2614 113),Z4188,(R Z5449 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5583 u23 23) u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1936,(R Z6909 u74 74),Z1936,Z1936⟩,(R u113 Z2928 113),(R Z4716 u56 56)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5785 u56 56),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u108 Z2279 108),(R (R Z3100 u92 92) u128 128),(R Z5225 u23 23)⟩,⟨⟨Z1138,(R Z5958 u68 68),Z1138,Z1138⟩,(R u108 (R u80 Z2474 80) 108),Z3649,(R (R Z5378 u20 20) u56 56)⟩,⟨⟨(R u93 Z1497 93),(R (R Z6512 u28 28) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2667,(R Z4312 u20 20),(R (R Z5485 u22 22) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5640,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1975,(R (R Z7694 u28 28) u92 92),Z1975,Z1975⟩,Z2985,(R Z5093 u22 22)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z5812 u56 56),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,(R u109 Z2315 109),(R Z3237 u31 31),Z5283⟩,⟨⟨(R Z1199 u88 88),(R Z6020 u68 68),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u113 Z2521 113),Z3758,(R (R Z5399 u20 20) u56 56)⟩,⟨⟨(R Z1604 u96 96),Z6562,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u113 Z2720 113),Z4442,(R Z5507 u22 22)⟩⟩,⟨⟨⟨Z293,(R Z5682 u103 103),Z293,Z293⟩,(R u8 Z2043 8),Z3009,(R Z5153 u56 56)⟩,⟨⟨Z927,Z5840,Z927,Z927⟩,(R u45 Z2333 45),Z3318,Z5310⟩,⟨⟨Z1342,Z6130,Z1342,Z1342⟩,(R u113 Z2557 113),Z3861,(R Z5417 u20 20)⟩,⟨⟨Z1765,Z6622,Z1765,Z1765⟩,Z2776,Z4588,(R Z5530 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5571 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1845,(R Z6840 u68 68),Z1845,Z1845⟩,Z2869,Z4686⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z5764 u56 56) u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,Z2189,Z3048,(R Z5199 u20 20)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z5864 u56 56),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,(R u45 Z2394 45),Z3505,(R Z5347 u20 20)⟩,⟨⟨(R u93 Z1485 93),Z6410,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2642,(R Z4240 u56 56),(R Z5453 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5593,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1948,Z7010,Z1948,Z1948⟩,Z2946,Z4724⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5790 u103 103),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u108 (R u76 Z2283 76) 108),(R u109 (R u93 Z3147 93) 109),(R Z5232 u23 23)⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z5986 u28 28) u68 68) u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u113 Z2506 113),Z3680,(R Z5383 u20 20)⟩,⟨⟨(R u93 Z1532 93),(R (R Z6528 u28 28) u92 92),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2673,(R Z4352 u22 22),(R Z5494 u22 22)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5646,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1994,(R (R Z7703 u28 28) u92 92),Z1994,Z1994⟩,Z2989,(R Z5099 u22 22)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5823 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2319 109),(R Z3260 u128 128),(R Z5294 u56 56)⟩,⟨⟨(R u93 Z1281 93),(R (R Z6058 u28 28) u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2525 49),Z3774,(R Z5403 u20 20)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),Z6580,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2757 u22 22) u56 56),Z4468,(R (R Z5513 u23 23) u103 103)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z5689 u56 56),(R Z297 u72 72),(R Z297 u72 72)⟩,Z2070,Z3026,Z5160⟩,⟨⟨Z936,(R Z5847 u56 56),Z936,Z936⟩,(R u45 Z2338 45),Z3352,(R (R Z5314 u20 20) u22 22)⟩,⟨⟨(R (R Z1357 u74 74) u92 92),Z6140,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,(R u49 Z2576 49),Z3875,(R (R Z5425 u22 22) u23 23)⟩,⟨⟨(R Z1812 u103 103),Z6680,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2780,Z4612,(R Z5546 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5575 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u108 Z1861 108),(R Z6848 u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R Z2888 u88 88) u128 128),Z4700⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5774,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R u108 Z2223 108),Z3052,(R Z5215 u22 22)⟩,⟨⟨(R u93 Z1070 93),Z5868,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2411 109),Z3575,(R Z5354 u20 20)⟩,⟨⟨(R u93 Z1489 93),Z6418,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2653 u20 20) u56 56),(R Z4280 u20 20),(R Z5472 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1962,Z7150,Z1962,Z1962⟩,Z2965,Z4732⟩,⟨⟨(R (R Z745 u16 16) u31 31),Z5797,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,(R u108 (R u76 Z2287 76) 108),(R u64 Z3169 64),Z5242⟩,⟨⟨(R Z1147 u88 88),(R Z5994 u68 68),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u113 Z2510 113),Z3715,(R Z5387 u20 20)⟩,⟨⟨(R u93 Z1536 93),Z6536,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2677,(R Z4360 u22 22),(R Z5498 u22 22)⟩⟩,⟨⟨⟨Z244,Z5650,Z244,Z244⟩,⟨Z2030,Z7735,Z2030,Z2030⟩,Z2994,(R (R Z5111 u23 23) u56 56)⟩,⟨⟨Z883,(R (R Z5828 u56 56) u103 103),Z883,Z883⟩,(R u109 Z2324 109),(R u64 Z3267 64),Z5298⟩,⟨⟨(R u93 Z1293 93),Z6072,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2549 113),Z3799,(R Z5409 u20 20)⟩,⟨⟨Z1735,Z6592,Z1735,Z1735⟩,Z2768,Z4504,(R Z5518 u23 23)⟩⟩,⟨⟨⟨Z340,(R Z5698 u56 56),Z340,Z340⟩,(R (R Z2081 u72 72) u103 103),Z3031,(R Z5179 u56 56)⟩,⟨⟨Z968,Z5852,Z968,Z968⟩,(R u109 Z2359 109),Z3451,(R (R (R Z5323 u20 20) u22 22) u56 56)⟩,⟨⟨(R (R Z1382 u28 28) u31 31),Z6156,(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,(R u49 Z2589 49),(R Z4136 u23 23),(R (R Z5429 u22 22) u23 23)⟩,⟨⟨(R Z1817 u103 103),(R Z6713 u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2787,(R Z4632 u103 103),(R Z5554 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5579 u23 23),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 Z1905 109),(R Z6857 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2892 u88 88) u128 128),Z4708⟩,⟨⟨Z618,Z5781,Z618,Z618⟩,(R u108 (R u76 Z2272 76) 108),Z3080,(R Z5219 u22 22)⟩,⟨⟨(R u93 Z1083 93),Z5872,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2433 u103 103),Z3632,(R (R Z5374 u20 20) u103 103)⟩,⟨⟨(R u93 Z1493 93),Z6436,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2661,(R (R Z4300 u20 20) u56 56),(R Z5480 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5630 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1969,(R (R Z7519 u28 28) u92 92),Z1969,Z1969⟩,Z2978,(R (R Z5084 u20 20) u56 56)⟩,⟨⟨(R u80 Z759 80),Z5806,(R u80 Z759 80),(R u80 Z759 80)⟩,(R u45 Z2299 45),(R Z3207 u128 128),Z5246⟩,⟨⟨(R Z1195 u88 88),(R Z6008 u68 68),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u113 Z2515 113),Z3733,(R (R Z5392 u20 20) u103 103)⟩,⟨⟨(R u93 Z1592 93),Z6552,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2682 49),(R Z4388 u23 23),(R Z5502 u22 22)⟩⟩,⟨⟨⟨Z283,(R Z5668 u56 56),Z283,Z283⟩,⟨Z2035,Z7770,Z2035,Z2035⟩,Z2998,(R Z5123 u56 56)⟩,⟨⟨Z922,(R (R Z5834 u56 56) u103 103),Z922,Z922⟩,Z2329,(R u64 Z3276 64),Z5305⟩,⟨⟨(R (R Z1328 u28 28) u30 30),Z6114,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,(R u113 Z2553 113),Z3842,(R (R Z5413 u20 20) u56 56)⟩,⟨⟨Z1760,Z6610,Z1760,Z1760⟩,Z2772,Z4572,(R Z5526 u23 23)⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),(R Z5702 u56 56),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z2133,Z3035,Z5185⟩,⟨⟨Z979,Z5856,Z979,Z979⟩,(R u109 Z2364 109),Z3458,(R (R Z5330 u20 20) u23 23)⟩,⟨⟨(R (R Z1407 u75 75) u92 92),(R Z6254 u75 75),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u113 Z2604 113),(R Z4176 u56 56),(R Z5440 u22 22)⟩,⟨⟨Z1822,(R Z6740 u68 68),Z1822,Z1822⟩,Z2820,Z4652,(R (R Z5561 u23 23) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5568 u23 23) u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1831,(R (R (R Z6833 u28 28) u68 68) u92 92),Z1831,Z1831⟩,(R Z2836 u103 103),Z4672⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5707,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,(R Z2159 u44 44),Z3044,Z5191⟩,⟨⟨Z1019,Z5861,Z1019,Z1019⟩,(R u45 Z2385 45),Z3489,(R (R Z5339 u20 20) u23 23)⟩,⟨⟨(R Z1412 u75 75),Z6362,(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u113 Z2615 113),(R Z4224 u103 103),(R (R Z5450 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5584 u23 23),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1937,Z6963,Z1937,Z1937⟩,(R u113 Z2933 113),(R Z4718 u56 56)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5786,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u108 Z2280 108),(R u45 (R u29 Z3115 29) 45),(R Z5228 u23 23)⟩,⟨⟨Z1139,(R (R Z5964 u68 68) u74 74),Z1139,Z1139⟩,(R u108 (R u80 Z2479 80) 108),Z3651,(R Z5379 u20 20)⟩,⟨⟨(R u93 Z1498 93),(R (R Z6516 u28 28) u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2669,(R (R Z4314 u22 22) u23 23),(R (R Z5487 u22 22) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5643 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1983,(R (R Z7697 u28 28) u92 92),Z1983,Z1983⟩,Z2986,(R Z5096 u22 22)⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z5813 u56 56),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,(R u109 Z2316 109),Z3254,(R Z5289 u103 103)⟩,⟨⟨Z1200,(R Z6024 u68 68),Z1200,Z1200⟩,Z2522,Z3759,(R Z5400 u20 20)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),Z6564,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2731,Z4452,(R Z5508 u22 22)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5684 u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u8 Z2045 8),Z3015,Z5154⟩,⟨⟨Z932,Z5844,Z932,Z932⟩,(R u45 Z2334 45),Z3328,Z5311⟩,⟨⟨(R (R Z1354 u74 74) u92 92),Z6132,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,(R u113 Z2558 113),Z3866,(R (R Z5418 u22 22) u23 23)⟩,⟨⟨Z1770,Z6656,Z1770,Z1770⟩,Z2777,Z4602,(R Z5531 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5572 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u108 Z1849 108),(R Z6842 u68 68),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2872,Z4692⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z5765 u103 103),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,Z2209,Z3049,(R Z5203 u20 20)⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z5865 u56 56),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,(R u45 Z2395 45),Z3506,(R Z5349 u20 20)⟩,⟨⟨(R u93 Z1486 93),Z6412,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2650 u20 20) u56 56),Z4252,(R Z5468 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5594 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1950,Z7014,Z1950,Z1950⟩,Z2958,Z4726⟩,⟨⟨(R u80 Z712 80),(R (R Z5792 u56 56) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,(R u108 (R u76 Z2284 76) 108),(R u109 (R u93 Z3150 93) 109),(R Z5233 u23 23)⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z5988 u28 28) u68 68) u92 92),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u113 Z2507 113),Z3684,(R Z5384 u20 20)⟩,⟨⟨(R u93 Z1533 93),Z6533,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2674,(R (R Z4354 u22 22) u56 56),(R (R Z5495 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5647 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1999,(R (R Z7720 u28 28) u92 92),Z1999,Z1999⟩,Z2990,(R Z5101 u22 22)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5824 u56 56) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2320 109),(R Z3261 u128 128),Z5295⟩,⟨⟨(R u93 Z1286 93),(R (R Z6060 u28 28) u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2526 49),Z3793,(R (R Z5404 u20 20) u56 56)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),Z6584,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2762,Z4476,(R Z5515 u23 23)⟩⟩,⟨⟨⟨(R Z299 u72 72),Z5691,(R Z299 u72 72),(R Z299 u72 72)⟩,Z2073,Z3028,Z5173⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5849 u56 56),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u45 Z2339 45),Z3357,(R (R Z5317 u20 20) u22 22)⟩,⟨⟨(R (R Z1359 u74 74) u92 92),Z6146,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,(R u49 Z2578 49),Z3880,(R (R Z5426 u22 22) u23 23)⟩,⟨⟨(R Z1813 u103 103),Z6692,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2781,Z4616,(R (R Z5547 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5576 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1867 u68 68),(R Z6850 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R Z2889 u88 88),Z4702⟩,⟨⟨Z478,Z5776,Z478,Z478⟩,(R Z2241 u75 75),Z3054,(R Z5216 u22 22)⟩,⟨⟨(R u93 Z1076 93),(R Z5869 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2420 109),Z3589,(R Z5360 u20 20)⟩,⟨⟨(R u93 Z1490 93),Z6420,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2654 u20 20) u56 56),(R Z4288 u20 20),(R Z5475 u22 22)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5621 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1963,(R Z7254 u74 74),Z1963,Z1963⟩,Z2970,Z5068⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5798 u56 56),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R u108 (R u76 Z2288 76) 108),(R Z3183 u30 30),(R Z5243 u56 56)⟩,⟨⟨Z1187,(R Z5996 u68 68),Z1187,Z1187⟩,(R u113 Z2511 113),Z3716,(R Z5389 u20 20)⟩,⟨⟨(R Z1552 u96 96),Z6538,(R Z1552 u96 96),(R Z1552 u96 96)⟩,Z2678,(R Z4362 u22 22),(R (R Z5499 u22 22) u56 56)⟩⟩,⟨⟨⟨Z247,Z5651,Z247,Z247⟩,⟨Z2031,Z7742,Z2031,Z2031⟩,Z2995,(R Z5112 u23 23)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5830 u103 103),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,(R u109 Z2325 109),(R u64 (R u32 Z3268 32) 64),(R Z5299 u56 56)⟩,⟨⟨(R u93 Z1299 93),Z6080,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2550 113),Z3811,(R Z5410 u20 20)⟩,⟨⟨Z1736,Z6596,Z1736,Z1736⟩,Z2769,Z4512,(R Z5519 u23 23)⟩⟩,⟨⟨⟨Z343,Z5699,Z343,Z343⟩,(R u45 Z2084 45),Z3032,Z5182⟩,⟨⟨Z969,(R Z5853 u56 56),Z969,Z969⟩,(R u109 Z2361 109),Z3452,(R (R Z5324 u20 20) u22 22)⟩,⟨⟨(R (R Z1383 u28 28) u31 31),(R (R (R Z6192 u28 28) u74 74) u92 92),(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,(R u49 Z2591 49),Z4164,(R (R Z5430 u22 22) u23 23)⟩,⟨⟨Z1818,(R (R (R Z6720 u28 28) u68 68) u92 92),Z1818,Z1818⟩,Z2815,(R (R Z4636 u56 56) u103 103),(R (R Z5555 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5580 u23 23),Z35,Z35⟩,⟨(R Z1920 u103 103),(R Z6860 u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u49 Z2895 49),(R Z4710 u56 56)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5782,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u108 (R u76 Z2275 76) 108),(R u108 Z3081 108),(R Z5220 u22 22)⟩,⟨⟨Z1091,Z5883,Z1091,Z1091⟩,Z2435,Z3633,(R Z5375 u20 20)⟩,⟨⟨(R u93 Z1494 93),(R (R Z6496 u28 28) u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2662,(R Z4304 u20 20),(R (R Z5482 u22 22) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5631 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1971,(R (R Z7688 u28 28) u92 92),Z1971,Z1971⟩,Z2979,(R Z5085 u20 20)⟩,⟨⟨(R Z776 u75 75),(R Z5807 u56 56),(R Z776 u75 75),(R Z776 u75 75)⟩,(R u45 Z2312 45),(R Z3208 u128 128),(R Z5273 u56 56)⟩,⟨⟨(R Z1196 u88 88),(R Z6010 u68 68),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u113 Z2516 113),Z3735,(R (R Z5394 u20 20) u103 103)⟩,⟨⟨(R u93 Z1593 93),Z6554,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2708 113),(R Z4404 u23 23),(R (R Z5503 u22 22) u56 56)⟩⟩,⟨⟨⟨Z290,Z5669,Z290,Z290⟩,⟨(R u8 Z2037 8),Z7773,(R u8 Z2037 8),(R u8 Z2037 8)⟩,Z2999,Z5133⟩,⟨⟨Z923,(R Z5835 u103 103),Z923,Z923⟩,(R u45 Z2330 45),(R u64 (R u32 Z3277 32) 64),Z5306⟩,⟨⟨(R (R Z1329 u28 28) u30 30),Z6118,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,(R u113 Z2554 113),Z3843,(R (R Z5414 u20 20) u56 56)⟩,⟨⟨Z1761,Z6614,Z1761,Z1761⟩,Z2773,(R Z4576 u56 56),(R Z5527 u23 23)⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u103 103),(R Z5703 u56 56),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,Z2136,Z3037,Z5186⟩,⟨⟨Z980,(R Z5857 u56 56),Z980,Z980⟩,(R u109 Z2365 109),Z3460,(R (R Z5333 u20 20) u23 23)⟩,⟨⟨(R Z1408 u92 92),(R Z6260 u75 75),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2605 113),Z4178,(R Z5442 u22 22)⟩,⟨⟨Z1824,(R (R (R (R Z6753 u28 28) u68 68) u74 74) u92 92),Z1824,Z1824⟩,Z2822,Z4656,(R (R (R Z5562 u23 23) u56 56) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5569 u23 23),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1834,(R (R (R Z6836 u28 28) u68 68) u92 92),Z1834,Z1834⟩,(R Z2839 u103 103),Z4676⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5758,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,(R u108 Z2176 108),Z3046,Z5192⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z5862,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,(R u45 Z2386 45),Z3496,(R Z5342 u20 20)⟩,⟨⟨(R (R (R u29 Z1483 29) u30 30) u31 31),Z6366,(R (R (R u29 Z1483 29) u30 30) u31 31),(R (R (R u29 Z1483 29) u30 30) u31 31)⟩,(R u113 Z2616 113),Z4232,(R Z5451 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5585 u23 23),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1946,(R (R Z6984 u28 28) u92 92),Z1946,Z1946⟩,(R u113 Z2934 113),(R Z4720 u56 56)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5787,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u108 (R u76 Z2281 76) 108),(R u45 (R u29 Z3121 29) 45),(R Z5230 u23 23)⟩,⟨⟨Z1140,(R (R Z5968 u68 68) u75 75),Z1140,Z1140⟩,(R u49 Z2490 49),Z3672,(R Z5380 u20 20)⟩,⟨⟨(R u93 Z1499 93),(R (R Z6520 u28 28) u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2671,(R Z4336 u22 22),(R Z5489 u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1987,(R (R Z7699 u28 28) u92 92),Z1987,Z1987⟩,Z2987,(R Z5097 u22 22)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5815,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2317 109),(R Z3258 u128 128),(R Z5290 u103 103)⟩,⟨⟨Z1254,Z6030,Z1254,Z1254⟩,(R u49 Z2523 49),Z3761,(R Z5401 u20 20)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),Z6570,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2734,Z4458,(R Z5509 u23 23)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5685 u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,(R u8 Z2048 8),Z3018,Z5156⟩,⟨⟨Z933,Z5845,Z933,Z933⟩,(R u45 Z2335 45),Z3333,Z5312⟩,⟨⟨(R Z1355 u92 92),Z6134,(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2574,Z3868,(R (R Z5419 u22 22) u23 23)⟩,⟨⟨Z1788,Z6660,Z1788,Z1788⟩,Z2778,Z4604,(R Z5542 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5573 u23 23) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u108 Z1855 108),(R Z6845 u68 68),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2878,(R Z4694 u56 56)⟩,⟨⟨(R u1 Z408 1),Z5769,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z2210 u44 44),Z3050,(R Z5206 u20 20)⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z5866,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,(R u45 Z2396 45),Z3566,(R Z5350 u20 20)⟩,⟨⟨(R u93 Z1487 93),Z6414,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2651 u20 20) u56 56),(R (R Z4254 u20 20) u22 22),(R (R Z5469 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5596,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1956,(R (R Z7120 u28 28) u92 92),Z1956,Z1956⟩,Z2959,Z4728⟩,⟨⟨(R Z722 u74 74),(R Z5793 u103 103),(R Z722 u74 74),(R Z722 u74 74)⟩,(R u108 Z2285 108),(R u109 (R u93 Z3151 93) 109),(R Z5234 u23 23)⟩,⟨⟨(R Z1145 u88 88),(R Z5990 u68 68),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u113 Z2508 113),Z3708,(R Z5385 u20 20)⟩,⟨⟨(R u93 Z1534 93),Z6534,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2675,(R (R Z4356 u22 22) u56 56),(R Z5496 u22 22)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5648 u56 56),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z2001,(R (R Z7725 u28 28) u92 92),Z2001,Z2001⟩,Z2991,(R Z5105 u23 23)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5825 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2321 109),Z3263,Z5296⟩,⟨⟨(R u93 Z1287 93),Z6064,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2528 49),Z3794,(R Z5406 u20 20)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),Z6586,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2763,Z4492,(R Z5516 u23 23)⟩⟩,⟨⟨⟨Z300,(R Z5694 u56 56),Z300,Z300⟩,(R (R Z2078 u72 72) u103 103),Z3029,Z5176⟩,⟨⟨(R Z960 u20 20),Z5850,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 Z2357 109),Z3359,(R (R Z5321 u20 20) u22 22)⟩,⟨⟨Z1380,Z6148,Z1380,Z1380⟩,(R u49 Z2579 49),Z3881,(R (R (R Z5427 u22 22) u23 23) u56 56)⟩,⟨⟨(R Z1814 u103 103),Z6696,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2782,Z4620,(R Z5549 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5577 u23 23) u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1871,(R Z6853 u68 68),Z1871,Z1871⟩,(R (R Z2890 u88 88) u128 128),Z4704⟩,⟨⟨Z531,(R Z5779 u56 56),Z531,Z531⟩,(R u108 Z2269 108),(R u64 Z3057 64),(R Z5217 u22 22)⟩,⟨⟨(R u93 Z1077 93),(R Z5870 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2421 109),Z3613,(R Z5362 u20 20)⟩,⟨⟨(R u93 Z1491 93),Z6428,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2659,(R Z4294 u20 20),(R Z5476 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5627 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1966,(R (R (R Z7350 u28 28) u75 75) u92 92),Z1966,Z1966⟩,Z2973,(R Z5069 u56 56)⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z5802,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u108 Z2289 108),(R Z3205 u128 128),Z5244⟩,⟨⟨Z1190,(R Z5998 u68 68),Z1190,Z1190⟩,(R u113 Z2512 113),Z3719,(R (R Z5390 u20 20) u103 103)⟩,⟨⟨(R u93 Z1590 93),Z6540,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2679,(R Z4366 u22 22),(R Z5500 u22 22)⟩⟩,⟨⟨⟨(R u8 Z262 8),Z5652,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z2032,Z7745,Z2032,Z2032⟩,Z2996,(R Z5114 u23 23)⟩,⟨⟨Z920,(R (R Z5832 u56 56) u103 103),Z920,Z920⟩,(R u109 Z2326 109),(R u64 (R u32 Z3271 32) 64),(R Z5303 u56 56)⟩,⟨⟨Z1304,Z6088,Z1304,Z1304⟩,(R u113 Z2551 113),Z3813,(R Z5411 u20 20)⟩,⟨⟨Z1755,Z6606,Z1755,Z1755⟩,Z2770,(R Z4560 u103 103),(R Z5520 u23 23)⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z5700,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u109 Z2115 109),Z3033,(R Z5183 u56 56)⟩,⟨⟨Z970,Z5854,Z970,Z970⟩,(R u109 Z2362 109),Z3454,(R (R Z5326 u20 20) u22 22)⟩,⟨⟨Z1401,(R Z6196 u74 74),Z1401,Z1401⟩,(R u113 Z2602 113),Z4170,(R Z5438 u22 22)⟩,⟨⟨Z1819,(R Z6723 u68 68),Z1819,Z1819⟩,Z2817,(R Z4644 u103 103),(R Z5556 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5581 u23 23) u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1924,(R Z6861 u68 68),Z1924,Z1924⟩,(R u113 Z2921 113),(R Z4712 u56 56)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5783 u56 56),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u108 (R u76 Z2277 76) 108),(R u108 Z3086 108),(R Z5221 u22 22)⟩,⟨⟨Z1127,(R Z5954 u68 68),Z1127,Z1127⟩,(R (R Z2457 u16 16) u44 44),Z3641,(R Z5376 u20 20)⟩,⟨⟨(R u93 Z1495 93),(R (R Z6500 u28 28) u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2663,(R Z4306 u20 20),(R (R Z5483 u22 22) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5633,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1972,(R (R Z7689 u28 28) u92 92),Z1972,Z1972⟩,Z2983,(R Z5086 u20 20)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5810,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,(R u109 Z2313 109),Z3209,Z5274⟩,⟨⟨(R Z1197 u88 88),(R Z6012 u68 68),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u113 Z2518 113),Z3738,(R (R Z5396 u20 20) u103 103)⟩,⟨⟨(R u93 Z1594 93),Z6556,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2713 113),(R (R Z4406 u23 23) u56 56),(R (R Z5504 u22 22) u56 56)⟩⟩,⟨⟨⟨Z291,Z5670,Z291,Z291⟩,⟨(R u8 Z2039 8),Z7774,(R u8 Z2039 8),(R u8 Z2039 8)⟩,Z3005,(R Z5134 u56 56)⟩,⟨⟨Z925,(R Z5836 u103 103),Z925,Z925⟩,(R u45 Z2331 45),(R u64 (R u32 Z3280 32) 64),(R Z5307 u56 56)⟩,⟨⟨(R (R Z1330 u28 28) u30 30),(R (R Z6126 u28 28) u92 92),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u113 Z2555 113),Z3854,(R Z5415 u20 20)⟩,⟨⟨Z1762,Z6616,Z1762,Z1762⟩,Z2774,Z4580,(R (R Z5528 u23 23) u56 56)⟩⟩,⟨⟨⟨(R Z352 u103 103),(R Z5704 u56 56),(R Z352 u103 103),(R Z352 u103 103)⟩,Z2144,Z3038,(R Z5187 u56 56)⟩,⟨⟨Z985,(R Z5858 u56 56),Z985,Z985⟩,Z2382,Z3462,(R (R Z5335 u20 20) u23 23)⟩,⟨⟨(R (R Z1409 u75 75) u92 92),(R Z6262 u75 75),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,(R u113 Z2612 113),Z4182,(R Z5444 u22 22)⟩,⟨⟨Z1825,(R (R (R Z6829 u28 28) u68 68) u92 92),Z1825,Z1825⟩,Z2828,Z4662,(R (R Z5563 u23 23) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16451 ok16451)
