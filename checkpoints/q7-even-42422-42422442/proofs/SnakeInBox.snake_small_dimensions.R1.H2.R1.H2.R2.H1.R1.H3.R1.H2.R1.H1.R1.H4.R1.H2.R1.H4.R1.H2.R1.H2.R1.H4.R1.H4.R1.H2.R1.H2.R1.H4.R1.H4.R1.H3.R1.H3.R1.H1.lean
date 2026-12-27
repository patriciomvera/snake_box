import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s36169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 8707655931444491223180) (lf 7527172381168909221904) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13624729743) (lf 963869283820683316) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 138001997414456) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888523) (lf 1116999919636250640) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638579221) (lf 9298167905236374257692) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761493) (lf 1117009263874408532) (lf 1761493) (lf 1761493)) (node (lf 7986896951) (lf 1130537662861443182) (lf 7986896951) (lf 7986896951))) (node (node (lf 29139004465157) (lf 1116987276527599660) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094074909) (lf 1008905283852566580) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 936825693676175372) (lf 3219847) (lf 3219847))) (node (node (lf 99517145063557) (lf 123158389456992) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 7896125292435443646508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 114359611818006) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 7674728330355460833316) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 97318524477583) (lf 9298167898639304491024) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418129) (lf 963870383332311094) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194641) (lf 1130517868833275972) (lf 7584194641) (lf 7584194641))) (node (node (lf 7527046286980775231620) (lf 107212853608476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 7379481342685233922078) (lf 1499191) (lf 1499191)) (node (lf 1117015867253227720) (lf 16844488712) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 66528440393785) (lf 107756703105032) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269899) (lf 1008913530592428078) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 1135012670488936512) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1130511268139532302) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 936826793187524622) (lf 3178765) (lf 3178765))) (node (node (lf 96218610196615) (lf 8264843985735028801552) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 810743597954924590) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 936838887815544859) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506491) (lf 7674728336952530599984) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622097) (lf 7895981168451274506268) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 1130533262130511942) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745353871) (lf 109964250382408) (lf 11745353871) (lf 11745353871)) (node (lf 35737953558581) (lf 7896125284738862252062) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 127553751547912) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 891820483057057800) (lf 2072701) (lf 2072701))) (node (node (lf 1302685) (lf 1116999922186387510) (lf 1302685) (lf 1302685)) (node (lf 11806208975238779568176) (lf 1008923975550238806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 91269867290644) (lf 7315726437) (lf 7315726437)) (node (lf 3326231) (lf 936857579513495572) (lf 3326231) (lf 3326231))) (node (node (lf 96768366002340) (lf 6420241635954756255760) (lf 96768366002340) (lf 96768366002340)) (node (lf 1679437) (lf 900815590502498350) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1130517866820010022) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 8707755023276515573828) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 819744752043212816) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783057) (lf 864776897878818844) (lf 106114751783057) (lf 106114751783057)) (node (lf 1761367) (lf 9298276015816687157320) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 1130538760359821392) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 97316511015053) (lf 783720904101576748) (lf 97316511015053) (lf 97316511015053)) (node (lf 2056381) (lf 900814494748966956) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 991297) (lf 1062977062656868360) (lf 991297) (lf 991297))) (node (node (lf 417827) (lf 1135012670153392192) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 783720900679024684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 130852286480404) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 891820483057057814) (lf 3260709) (lf 3260709))) (node (node (lf 59926672416805) (lf 6715425569931664982032) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 7896026217641687826484) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 1130512369932877872) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391835) (lf 9076843028238220197958) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 9150485859658302554128) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159878) (lf 1116991671688364084) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584211053) (lf 138004279394360) (lf 7584211053) (lf 7584211053))) (node (node (lf 42334217805837) (lf 774708756574732316) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 783718704742776862) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761481) (lf 9298167937122211463254) (lf 1761481) (lf 1761481)) (node (lf 136905775440087) (lf 639588113840177160) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10182981059645553156100) (lf 819750800632234030) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389107741) (lf 918834390816620598) (lf 8389107741) (lf 8389107741)) (node (lf 15101305041) (lf 1130538755796418572) (lf 15101305041) (lf 15101305041)) (node (lf 3318163) (lf 1098955282677432332) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 1135030264486920288) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 9298077842039919706156) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 138004547862550) (lf 16040911047) (lf 16040911047)) (node (lf 3309873) (lf 8707800041680603316260) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3277175) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 7895918118056491204636) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 1116992771199991862) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161841) (lf 1130533261996294212) (lf 7584161841) (lf 7584161841))) (node (node (lf 17043571204103) (lf 864777994370547742) (lf 17043571204103) (lf 17043571204103)) (node (lf 30239992635415) (lf 783713204097630238) (lf 30239992635415) (lf 30239992635415)) (node (lf 778315) (lf 91269867290632) (lf 778315) (lf 778315)) (node (lf 8121131113) (lf 936838887815544840) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478020865789331144716) (lf 1135002774548742190) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516151) (lf 109962437984328) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1130517865209397262) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 1107963581577740302) (lf 3211535) (lf 3211535))) (node (node (lf 127004935774343) (lf 7379409277394614468624) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027399367) (lf 7896026214343152943150) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915945) (lf 1062939682415673380) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408193) (lf 891820483057057848) (lf 3408193) (lf 3408193)))) (node (node (node (lf 107763146522757) (lf 107214463729699) (lf 107763146522757) (lf 107763146522757)) (node (lf 62126769446957) (lf 6715398554930970476572) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 1008911877164236864) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1130537660177088582) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854093) (lf 117660831776854) (lf 26939175854093) (lf 26939175854093)) (node (lf 1405158271937331252) (lf 954849989938020382) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810525) (lf 130852286480392) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 1098986069003108360) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1843359) (lf 918839888039215168) (lf 1843359) (lf 1843359)) (node (lf 565315) (lf 1117015864165466208) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 10402332692) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 1098992666072973332) (lf 3473693) (lf 3473693))) (node (node (lf 127555161366692) (lf 7527046280379342618640) (lf 127555161366692) (lf 127555161366692)) (node (lf 44535388872717) (lf 918829989012013102) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1130533259983028262) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 8707800059272789360708) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133315338247) (lf 900809545336029200) (lf 40133315338247) (lf 40133315338247)) (node (lf 106114751733905) (lf 7896125283639350624284) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104422856248672326) (lf 963882477960216652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664330421) (lf 1130534363923857512) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11879456909) (lf 810742495423397932) (lf 11879456909) (lf 11879456909)) (node (lf 2056383) (lf 810743601713020974) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 137998104985612) (lf 16980353229) (lf 16980353229)) (node (lf 8389599345) (lf 1099008059235991560) (lf 8389599345) (lf 8389599345))) (node (node (lf 1466531) (lf 963880284506996808) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 810742498443296812) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 135250333057044) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 1044943972181000214) (lf 3211559) (lf 3211559))) (node (node (lf 90671650296583557193433100) (lf 810727105280507920) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 864790092018352180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1130531061630828592) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375457) (lf 9076843033735778336848) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 9298077826646756917264) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978771065127054) (lf 8265006136212335362102) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856913489) (lf 138004682096696) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112709673787525) (lf 878297595318222876) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593222676) (lf 92369580851230) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1843413) (lf 1117015860944175200) (lf 1843413) (lf 1843413)) (node (lf 1117028513516142774) (lf 78069083783176) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10256632915856606773254) (lf 900815587818102830) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980123837) (lf 100066833334326) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 738675560569667598) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 9076734909961325903884) (lf 3482023) (lf 3482023))) (node (node (lf 8412526037914533249156) (lf 138549404860528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 1008900882047959084) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 138005219033110) (lf 15503777959) (lf 15503777959)) (node (lf 3178809) (lf 9076861023945032040484) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 8781442908838841073806) (lf 774711505353801756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 9150485886046581620800) (lf 14027432137) (lf 14027432137)) (node (lf 1990771) (lf 1130537660042870852) (lf 1990771) (lf 1990771))) (node (node (lf 81604190059559036492267526) (lf 95668787241006) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 10402332680) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 1062940778772611080) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990895282651873420) (lf 1135006073083625524) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 963882481718313036) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130533258372415502) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 936826793187803150) (lf 3457297) (lf 3457297))) (node (node (lf 8486322024707362447522) (lf 9150296708473952649232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035269) (lf 9297978763947629002798) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 792724804284579878) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227973) (lf 936857579513495608) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 92369916657680) (lf 2617319431) (lf 2617319431)) (node (lf 11216124826914795126800) (lf 8264925057125391384604) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544200348022960848916) (lf 1135012667536048192) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 112434676557187076642734132) (lf 1130531063778312272) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 44533509398543) (lf 123158389915744) (lf 44533509398543) (lf 44533509398543)) (node (lf 1405189058732695604) (lf 9150593953745941037086) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6510321693) (lf 135250333057032) (lf 6510321693) (lf 6510321693)) (node (lf 974959) (lf 1062958370958917640) (lf 974959) (lf 974959))) (node (node (lf 1581201) (lf 1008911880586788928) (lf 1581201) (lf 1581201)) (node (lf 1614019) (lf 1135043456814514296) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 108862053597204) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 936838887815544854) (lf 3408159) (lf 3408159))) (node (node (lf 7181017131) (lf 9150359758868735950864) (lf 7181017131) (lf 7181017131)) (node (lf 100344827885064449117683724) (lf 963865985285799982) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930605) (lf 1130537658029604902) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244369) (lf 9076843027138708570180) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188989884648439812) (lf 954852740864573456) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1466419) (lf 9298077833243826683932) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 9298167931624653324364) (lf 14430134471) (lf 14430134471)) (node (lf 9150688575524852891828) (lf 1130538761970434152) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 936845489248256140) (lf 918828887084204067) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1400987) (lf 918829992770109486) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 1130512367516958732) (lf 794719) (lf 794719)) (node (lf 8389402689) (lf 792710503452540940) (lf 8389402689) (lf 8389402689))) (node (node (lf 10773132750418740527108) (lf 112157702848579) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7822338331541218279556) (lf 7527136367765052981292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 137999849668630) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 1044949469739221014) (lf 3326247) (lf 3326247))) (node (node (lf 90673421238059478307602444) (lf 819734304535265296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 7896107282434980642868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930401964) (lf 1130534360165761072) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3162467) (lf 9076897076931306881104) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 91276186993368266130636814) (lf 963849492611383312) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843418185) (lf 900819988549009462) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 138005219033144) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6346382602072256233604) (lf 864776894858919964) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134153036538034) (lf 7895981169550786134046) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711950537) (lf 85221546491912) (lf 16711950537) (lf 16711950537)) (node (lf 1112522164304265398) (lf 114354578161672) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 954858789453594670) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 954868685393788992) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 1130500273023090702) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 792711602964185102) (lf 3227913) (lf 3227913))) (node (node (lf 10847144907794593103878) (lf 6346382602065745772560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 1135001672419770412) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 90170355810340) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326265) (lf 9002947947960004640806) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 1008898685977493532) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 8265096213702441074752) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 1130517868967493702) (lf 16443662515) (lf 16443662515))) (node (node (lf 96216999387271) (lf 105564391891008) (lf 96216999387271) (lf 96216999387271)) (node (lf 135252682399922) (lf 864777997390446622) (lf 135252682399922) (lf 135252682399922)) (node (lf 1827019) (lf 108862053597192) (lf 1827019) (lf 1827019)) (node (lf 136905708437736) (lf 108856349229064) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551960982613777399830) (lf 963877534855512118) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 1135019267558703180) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1130537656418992142) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 114354578178068) (lf 3293461) (lf 3293461))) (node (node (lf 97318121824421) (lf 900812294115098640) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 864786793483468846) (lf 1663051) (lf 1663051)) (node (lf 1117020816129196200) (lf 1130511269750145062) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162439) (lf 1098992666072973368) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 878296495001272336) (lf 4764852231) (lf 4764852231)) (node (lf 106114751783085) (lf 7379517370382741323804) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804037) (lf 9150593976835685220424) (lf 14832804037) (lf 14832804037)) (node (lf 139104664576181) (lf 1130534362313244752) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44533509398537) (lf 136350717468792) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564861) (lf 9298275992726942973982) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 137998104690700) (lf 8389369933) (lf 8389369933)) (node (lf 1024097) (lf 1044949469739221000) (lf 1024097) (lf 1024097))) (node (node (lf 1008911880251736208) (lf 105560633008192) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1613893) (lf 7379481350381815316524) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 127553751547924) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 891809487940616214) (lf 3522847) (lf 3522847))) (node (node (lf 1417261) (lf 7822203192758487072784) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1116988373153480750) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630956) (lf 138000520904752) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3539285) (lf 9002947965552190685254) (lf 3539285) (lf 3539285)))) (node (node (node (lf 5033287691) (lf 89619862257680) (lf 5033287691) (lf 5033287691)) (node (lf 12282388627) (lf 8265105201110486532124) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 963886876006727764) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147495) (lf 1130537662727225452) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 1008900885470511148) (lf 5570224147) (lf 5570224147)) (node (lf 4362575925) (lf 864790095776448564) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 1130531059214909452) (lf 778271) (lf 778271)) (node (lf 7584096321) (lf 7674584201973245181964) (lf 7584096321) (lf 7584096321))) (node (node (lf 88255274414894044026257412) (lf 1135023662652096579) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 7527172396562072010796) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 107762541953046) (lf 7986798663) (lf 7986798663)) (node (lf 3506477) (lf 1108015258624950294) (lf 3506477) (lf 3506477))) (node (node (lf 130304007577741) (lf 7896071233846752313360) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730823) (lf 8265060178308352278580) (lf 16040730823) (lf 16040730823)) (node (lf 7584211047) (lf 1130538758212337712) (lf 7584211047) (lf 7584211047)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 8707709976289488486540) (lf 7822320286348798918672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966907023) (lf 1008905280094470196) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 114359611818040) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957921293) (lf 1134996725959720976) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140480991253) (lf 1116978477548830748) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950551) (lf 1135023662652325972) (lf 16711950551) (lf 16711950551)) (node (lf 7986667575) (lf 1108016360619688046) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 1135001675037114412) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 98967321706548) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1098963530625744908) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227907) (lf 1044912086343680012) (lf 3227907) (lf 3227907))) (node (node (lf 125906229469349) (lf 1135030259721961507) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430052551) (lf 8265060173910305767468) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 127553751547926) (lf 15638257863) (lf 15638257863)) (node (lf 3178801) (lf 7674737337554715590692) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3342709) (lf 1597575) (lf 1597575)) (node (lf 131403519221927) (lf 1116971880479064080) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192777) (lf 9298122883533751631926) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194609) (lf 1044942876092203076) (lf 7584194609) (lf 7584194609))) (node (node (lf 7527046286980976582788) (lf 92369916772382) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339772698647) (lf 7527055295275178770462) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 10402054152) (lf 761939) (lf 761939)) (node (lf 8121147497) (lf 108856348950536) (lf 8121147497) (lf 8121147497))) (node (node (lf 1286173) (lf 95668451278894) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 918844286421270600) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 891797947900542990) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 1044913185855029262) (lf 3195149) (lf 3195149))) (node (node (lf 127005338443943) (lf 702640714223419408) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455614661) (lf 7084369475098456277038) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860044872) (lf 936838892849070116) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522875) (lf 8707800048277673082928) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446959) (lf 8264916049926136627228) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933395) (lf 963875880890449984) (lf 5704933395) (lf 5704933395)) (node (lf 68727597867093) (lf 1071965573368102982) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6420178585566483398790) (lf 112161460944931) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 66524279136309) (lf 8265060166213724373022) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056395) (lf 138004279394312) (lf 2056395) (lf 2056395)) (node (lf 8389566573) (lf 936856480001851400) (lf 8389566573) (lf 8389566573))) (node (node (lf 10671595665) (lf 1135007172595253302) (lf 10671595665) (lf 10671595665)) (node (lf 12953575601) (lf 117659019378774) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 137999849668628) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 1044943972181000212) (lf 3375389) (lf 3375389))) (node (node (lf 1044931881915957412) (lf 6715389541134645952528) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388921925) (lf 9298059828740921819182) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 1044926383417786406) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 9002902928456405270596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 13355835527) (lf 13355835527)) (node (lf 106114751766697) (lf 7527172387765978988572) (lf 106114751766697) (lf 106114751766697)) (node (lf 65426781003799) (lf 8265096220299510841420) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 1062977065811017832) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059469) (lf 783720897659125804) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564851) (lf 918828893258481708) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 792718755963994124) (lf 16980386013) (lf 16980386013)) (node (lf 925793) (lf 1099005860212703240) (lf 925793) (lf 925793))) (node (node (lf 1351843) (lf 1135012667535679552) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 9297942734051098345516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 138004682096660) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 936856480001851414) (lf 3309861) (lf 3309861))) (node (node (lf 59926672416781) (lf 7084360451406527102992) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 8264961099116549947444) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 936845489918836784) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440987) (lf 9076861042636729712710) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286727) (lf 3309933) (lf 286727) (lf 286727)) (node (lf 26941189316623) (lf 8265060158517142978576) (lf 26941189316623) (lf 26941189316623)) (node (lf 999913480043151502) (lf 1135006070466281524) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856946257) (lf 129752774836280) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 80999653353768227677749252) (lf 878296495806578716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64324987297813) (lf 900812295054622750) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040023) (lf 1117010363386036310) (lf 2040023) (lf 2040023)) (node (lf 136905775440055) (lf 76969572139016) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 30238650327059) (lf 864786790463569966) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559221) (lf 954863187835650102) (lf 12953559221) (lf 12953559221)) (node (lf 1843409) (lf 85221680775182) (lf 1843409) (lf 1843409)) (node (lf 3326211) (lf 8560181039900245147660) (lf 3326211) (lf 3326211))) (node (node (lf 6641602578041397330052) (lf 136350381572208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 8265096202707324796972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 130852286480406) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 8781587017975575740452) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3309943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458745999) (lf 8264852999531353325596) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716465226405969936) (lf 1135007169977909302) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129454063665) (lf 1071964473856475204) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 25840603766799) (lf 107212987826206) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 9297942726354516951070) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 137999849668616) (lf 680011) (lf 680011)) (node (lf 8121131065) (lf 1062939679260966920) (lf 8121131065) (lf 8121131065))) (node (node (lf 10478164998020038606868) (lf 1135002771931029550) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 1117002670025932872) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1044920335231418382) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 7674584203072756809742) (lf 3244303) (lf 3244303))) (node (node (lf 100617059360903) (lf 7526983229984559317008) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 8264961095818015064110) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 1071946881670430756) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 936856480001851448) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 734172510832263184) (lf 1105927) (lf 1105927)) (node (lf 62125695672337) (lf 7084333436405832597532) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132995510293) (lf 9150593972437638709312) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389300) (lf 1107994370387132486) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 44531361898509) (lf 123156577386531) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511308769138242404404) (lf 8265105202209998159902) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510321749) (lf 138004682096648) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054572732) (lf 1107993268392067080) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1286289) (lf 918841539252813888) (lf 1286289) (lf 1286289)) (node (lf 581699) (lf 1135030262674980960) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 16844783636) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 1108013059601661972) (lf 3490077) (lf 3490077))) (node (node (lf 1400875) (lf 7822194185559232315408) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 8265096203806836424750) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930667) (lf 1071947981182058534) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457357) (lf 9002947964452679057476) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1188959098322862084) (lf 900827137522073616) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 797232803100295312) (lf 8265060165114212745244) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12617996332616565440534) (lf 9150548943038434689100) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618513108) (lf 1099005862830047336) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14026940557) (lf 819749701120606252) (lf 14026940557) (lf 14026940557)) (node (lf 1466539) (lf 819750800967778350) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 882790748511567884) (lf 14832738461) (lf 14832738461)) (node (lf 8389599329) (lf 1108015258624950280) (lf 8389599329) (lf 8389599329))) (node (node (lf 1351717) (lf 109964249923656) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 9297969755648862617644) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 138005219033108) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 1062958370958917654) (lf 3227943) (lf 3227943))) (node (node (lf 90673421238059478307651620) (lf 7379517363785671557136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 9150449850652492824628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598604) (lf 1062946279485440048) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3408225) (lf 9003074071839315427408) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 61026049810471) (lf 8265096187314162008080) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770662473870) (lf 864791191529979958) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913457) (lf 134150821412920) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552868493) (lf 810737553593761820) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 6420241643651337650206) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711852233) (lf 1135030259722092640) (lf 16711852233) (lf 16711852233)) (node (lf 1117028513516011702) (lf 1062927584632881160) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10256777044238822162438) (lf 918829986595848227) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 1116992774421282870) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 747682759824424974) (lf 827459) (lf 827459)) (node (lf 3514795) (lf 9076861010750892507148) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 138551552344176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 9150593961442522431532) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 747687708499165220) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211577) (lf 7674728331454972461094) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651726) (lf 864783497901375516) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206733) (lf 8265060184905422045248) (lf 15101206733) (lf 15101206733)) (node (lf 7986913395) (lf 1107993270875504708) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961376916589078724614) (lf 107214062026798) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93696104730988573316399126) (lf 7379562407478526738462) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 16844783624) (lf 1810635) (lf 1810635)) (node (lf 16712130805) (lf 96760781733896) (lf 16712130805) (lf 16712130805))) (node (node (lf 1302559) (lf 864791188510081078) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1008918477992099916) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1071941932995690510) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 8707800029585975410702) (lf 3178773) (lf 3178773))) (node (node (lf 8486285992611741450374) (lf 774711504548495376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 7379562416274619760686) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425576) (lf 1130500274633703462) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260741) (lf 1044943972181000248) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 92368640958480) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333678096) (lf 783712104586002460) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308438262509879316) (lf 9298276011418640646208) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028083) (lf 1062963871671484496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 26939175837705) (lf 11275206691) (lf 26939175837705) (lf 26939175837705)) (node (lf 499755) (lf 9298167906335885885470) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 138005219033096) (lf 6241820749) (lf 6241820749)) (node (lf 1720439936224313406) (lf 1071965570347876360) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1843345) (lf 1008911876090257472) (lf 1843345) (lf 1843345)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 138001997414420) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 891803990382395414) (lf 3440927) (lf 3440927))) (node (node (lf 11745468587) (lf 7084333429808762830864) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 1008901981559586862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 1107976778201088038) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375445) (lf 9076861041537218084932) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1188989885118226438) (lf 1008895936393117712) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3691421747) (lf 8265096193911231774748) (lf 3691421747) (lf 3691421747)) (node (lf 14967038151) (lf 1117004865827897420) (lf 14967038151) (lf 14967038151)) (node (lf 9298276040562678857908) (lf 1071986464089030764) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1204243) (lf 918828892922937388) (lf 1204243) (lf 1204243)) (node (lf 2056363) (lf 963865989043896366) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 936833944040112140) (lf 6510338079) (lf 6510338079)) (node (lf 8121098337) (lf 76969572204556) (lf 8121098337) (lf 8121098337))) (node (node (lf 10773348927599370608674) (lf 112163273179212) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412634141899923931268) (lf 8265006130714777223212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 96767425511446) (lf 7986864231) (lf 7986864231)) (node (lf 3375405) (lf 1062963868517138454) (lf 3375405) (lf 3375405))) (node (node (lf 130303739125901) (lf 9150404794865009737744) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 900818889037381684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 1098975076504469552) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3195235) (lf 9076861061328427384936) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169894) (lf 9150548910053085855760) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388905489) (lf 9298059833138968330294) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584194665) (lf 891820488761327684) (lf 7584194665) (lf 7584194665))) (node (node (lf 7526974222789667537028) (lf 918841536836894748) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152566751396) (lf 8264916051025648255006) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843401) (lf 85221680726024) (lf 1843401) (lf 1843401)) (node (lf 2039929) (lf 127550328307720) (lf 2039929) (lf 2039929))) (node (node (lf 1286299) (lf 1008901980485435427) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 1008911880922333248) (lf 16980091037) (lf 16980091037)) (node (lf 843843) (lf 85221681070094) (lf 843843) (lf 843843)) (node (lf 3260681) (lf 78069083848718) (lf 3260681) (lf 3260681))) (node (node (lf 10847144912192639614982) (lf 7084252365015470014480) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 7084360467899201519662) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 882795697320525860) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359035) (lf 9076861025044543668262) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 92369446633500) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206673) (lf 954868681635692608) (lf 15101206673) (lf 15101206673)) (node (lf 16577880275) (lf 1044943975603830854) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671497359) (lf 109962437656611) (lf 10671497359) (lf 10671497359)) (node (lf 135252212596902) (lf 8265042151815214858270) (lf 135252212596902) (lf 135252212596902)) (node (lf 2056415) (lf 138001997414408) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 114354578456584) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399822) (lf 1008906383028650038) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 1008922876038611028) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 1107970730014720014) (lf 1990819) (lf 1990819)) (node (lf 3162391) (lf 936838887815544852) (lf 3162391) (lf 3162391))) (node (node (lf 128104447402149) (lf 918826692624613392) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328511995280900106) (lf 9150449847353957941294) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1117020815994978472) (lf 891803996086911014) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211591) (lf 1108015258624950328) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 783715955024183312) (lf 2617434119) (lf 2617434119)) (node (lf 97318524526737) (lf 8264961085922410414108) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443416773) (lf 9298167929425630068808) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028069) (lf 1098992668690514000) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389090457605750796) (lf 138549740724348) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1548467) (lf 783720904437121068) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 85221546573836) (lf 6241755165) (lf 6241755165)) (node (lf 1024065) (lf 1062963868517138440) (lf 1024065) (lf 1024065))) (node (node (lf 303139) (lf 107215269527616) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 7527055302971760164908) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 138004279394324) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 936845484885409814) (lf 3178789) (lf 3178789))) (node (node (lf 26941055131685) (lf 8264925050528321617936) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 1135002771931398190) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 882802294390292528) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408215) (lf 9076734941847163109446) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9597722763) (lf 79172353941520) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 963856089681149980) (lf 16308953267) (lf 16308953267)) (node (lf 15101255893) (lf 1008922872280514644) (lf 15101255893) (lf 15101255893)) (node (lf 8121147479) (lf 1108015261108060268) (lf 8121147479) (lf 8121147479))) (node (node (lf 115460667555987) (lf 1008913530458210348) (lf 115460667555987) (lf 115460667555987)) (node (lf 4362575917) (lf 900818892795478068) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 1062934733606715404) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 792710503989641228) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 123152819290147) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 7822320301741961707564) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 138001863180310) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 7674593222366639472676) (lf 3359023) (lf 3359023))) (node (node (lf 130303739076749) (lf 8265006115321614434320) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 918833287546896436) (lf 14027382927) (lf 14027382927)) (node (lf 7584210991) (lf 107762541953080) (lf 7584210991) (lf 7584210991)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 8265042144118633463824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040648847) (lf 9150593965840568942644) (lf 16040648847) (lf 16040648847)) (node (lf 131407344877742) (lf 138002668585016) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 42333143965709) (lf 1134986279256612880) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 1134992876326748188) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843415) (lf 9298276022413756923988) (lf 1843415) (lf 1843415)) (node (lf 113038991888536552793096246) (lf 1130538762373087342) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10182836931262867980292) (lf 1135001672419401772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094009373) (lf 864791195288076342) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 1130537656284774412) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 1062926485121597452) (lf 3285391) (lf 3285391))) (node (node (lf 125905424130181) (lf 1135030262339436640) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490512007) (lf 918828889500385324) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 138004279394326) (lf 15638257831) (lf 15638257831)) (node (lf 3211569) (lf 8560181053094384680996) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3211639) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 1134986279256981520) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750363153) (lf 1008906379606097974) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722499121) (lf 1130531062973005892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 774708756708950046) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 7822203200455068467230) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 16844505096) (lf 761931) (lf 761931)) (node (lf 8121147449) (lf 114354578178056) (lf 8121147449) (lf 8121147449))) (node (node (lf 33537050976269) (lf 107214061568046) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309039) (lf 954873083440300104) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1130512367651176462) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 1071934784021905422) (lf 3244301) (lf 3244301))) (node (node (lf 100616656707719) (lf 9150287701274697891856) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512069) (lf 7379517380278345973806) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860028488) (lf 1130517866685792292) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3350935) (lf 9002947953457562779696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688721) (lf 774704905331245084) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430150867) (lf 9150548936441364922432) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867061) (lf 1130534361642156102) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 112161461657676) (lf 1187857) (lf 1187857)) (node (lf 66524816023607) (lf 918821192918990878) (lf 66524816023607) (lf 66524816023607)) (node (lf 1663131) (lf 129752774836232) (lf 1663131) (lf 1663131)) (node (lf 14020088509751603462204) (lf 1044942872669356040) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1302673) (lf 900825483422752832) (lf 1302673) (lf 1302673)) (node (lf 12953559217) (lf 1117010366607327318) (lf 12953559217) (lf 12953559217)) (node (lf 7047258181) (lf 96767425511444) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 1044949469739221012) (lf 3391773) (lf 3391773))) (node (node (lf 127554691580068) (lf 7084324422609508073488) (lf 127554691580068) (lf 127554691580068)) (node (lf 42336231399437) (lf 7896125293534955274286) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1130531060959739942) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 9076689904751377694788) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 864770297789153296) (lf 13356032135) (lf 13356032135)) (node (lf 97318390276241) (lf 900805694897848348) (lf 97318390276241) (lf 97318390276241)) (node (lf 65427317907479) (lf 954875278705459276) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664461525) (lf 1130533264412213352) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11879456911) (lf 878297596391964716) (lf 11879456911) (lf 11879456911)) (node (lf 1564843) (lf 1008900885806055468) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1130500272888872972) (lf 14832804045) (lf 14832804045)) (node (lf 925761) (lf 1108013059601661960) (lf 925761) (lf 925761))) (node (node (lf 1368227) (lf 918844280247222307) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 7527082324569524437036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 134150821412884) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 1044942872669356054) (lf 3326245) (lf 3326245))) (node (node (lf 33538124849165) (lf 7379508356586416799760) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 7822284277342989189172) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 1130517867491098672) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539291) (lf 8707908152260916215888) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (node (lf 61026184060967) (lf 918813496337596432) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071971074081079438) (lf 9298276004821570879540) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856946225) (lf 138004547862584) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81000834017446539126980612) (lf 783712100156727324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 918826693564137502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101239497) (lf 1135024762163953750) (lf 15101239497) (lf 15101239497)) (node (lf 136905775308983) (lf 1062926485121237000) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830836371475) (lf 900815587817930787) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559213) (lf 963870387090407478) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 85221680791566) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8560226075896518934540) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113757855906) (lf 136347495825475) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 954857686519414828) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 138004682096662) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 9002947946860493013028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3342711) (lf 1089541) (lf 1089541)) (node (lf 7010555477762724118670) (lf 711654510547943452) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716473473078722576) (lf 8265042170506912530496) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7583965233) (lf 1130534361507938372) (lf 7583965233) (lf 7583965233))) (node (node (lf 25840603750411) (lf 1134993975838007326) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633159703) (lf 8264952079822667284510) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287955020955674) (lf 96767425511432) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 66528306077753) (lf 891803990382395400) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020038606860) (lf 864790088998453300) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516143) (lf 1135017068535447624) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1130531059349127182) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 8560027918612425900046) (lf 3375377) (lf 3375377))) (node (node (lf 127005875364007) (lf 8264852992934283558928) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 819750797209681966) (lf 15638012103) (lf 15638012103)) (node (lf 128108474212521) (lf 1098968479434702884) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178821) (lf 1044942872669356088) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 711647908310794256) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446929) (lf 7822203199355556839452) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135043605) (lf 9298167925027583557696) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582258228) (lf 1130538759688732742) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 26939175854089) (lf 123156577935456) (lf 26939175854089) (lf 26939175854089)) (node (lf 1405189058262908980) (lf 963857189192777758) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6510321741) (lf 134150821412872) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 936857579513495560) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1581213) (lf 954868679756505152) (lf 1581213) (lf 1581213)) (node (lf 614467) (lf 136350717116528) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 107762541953044) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 1108015258624950292) (lf 3522845) (lf 3522845))) (node (node (lf 3154485291) (lf 8264916043329066860560) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 954858786031042606) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 1130534359494672422) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178833) (lf 9076734940747651481668) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205138888510980100) (lf 918813493921341456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 864788446912544912) (lf 918820093407363100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672278) (lf 1008918474234003532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513076) (lf 1130537662458789992) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 114910844559501) (lf 864785697394393132) (lf 114910844559501) (lf 114910844559501)) (node (lf 1466523) (lf 864786797241565230) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 1130511268005314572) (lf 16980353181) (lf 16980353181)) (node (lf 8389533793) (lf 6493893502061884063756) (lf 8389533793) (lf 8389533793))) (node (node (lf 29140078338053) (lf 1135017065582231619) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289221) (lf 7527091331768779194412) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 90170355646486) (lf 7986815079) (lf 7986815079)) (node (lf 3260711) (lf 1071965570347876374) (lf 3260711) (lf 3260711))) (node (node (lf 90673421184014633310388236) (lf 7527091316375616405520) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707800064226900869260) (lf 9298023803242437673012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598572) (lf 1130533260654116912) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3473761) (lf 9076861048134287851600) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 34637770711055) (lf 954842293356625936) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 9150449851752004452406) (lf 1712209) (lf 1712209)) (node (lf 7584211025) (lf 138005084799032) (lf 7584211025) (lf 7584211025))) (node (node (lf 112711552835717) (lf 819744752848519196) (lf 112711552835717) (lf 112711552835717)) (node (lf 103366241173668) (lf 7379472335485979164702) (lf 103366241173668) (lf 103366241173668)) (node (lf 1745097) (lf 9298276029010826690656) (lf 1745097) (lf 1745097)) (node (lf 9150697582724241866934) (lf 3758260232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 918829986596020270) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 1135007172930797622) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 1130494775464869902) (lf 827427) (lf 827427)) (node (lf 3178761) (lf 738668406630432782) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 1135043453861691459) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 9298167914032467279916) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 792723704772952100) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 7674737338654227218470) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715618958) (lf 900812294920405020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 918839884616663104) (lf 14027432081) (lf 14027432081)) (node (lf 13651122103080490516530) (lf 1130538759554515012) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 9961448974183116652550) (lf 98967322124340) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 104465887019174) (lf 7822284265248361283614) (lf 104465887019174) (lf 104465887019174)) (node (lf 2056413) (lf 107762541953032) (lf 2056413) (lf 2056413)) (node (lf 16712130793) (lf 891809487940616200) (lf 16712130793) (lf 16712130793))) (node (node (lf 34636696838159) (lf 878307492667850806) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575583) (lf 112161461239884) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1130534357884059662) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 9076734911060837531662) (lf 3195157) (lf 3195157))) (node (node (lf 8486322021408760414342) (lf 783718703803252752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638077641) (lf 7822284274044454305838) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 137999849816102) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293509) (lf 1044949469739221048) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543626759) (lf 774708755769425936) (lf 1543626759) (lf 1543626759)) (node (lf 11216124835161333661712) (lf 9297942725255005323292) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762974726246480931749908) (lf 918844282663174216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641320629) (lf 1130533262801600592) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44531361882121) (lf 11275624560) (lf 44531361882121) (lf 44531361882121)) (node (lf 417835) (lf 1116979577060458526) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 698136016963354636) (lf 8389369941) (lf 8389369941)) (node (lf 1024121) (lf 1098987168514752520) (lf 1024121) (lf 1024121))) (node (node (lf 1843393) (lf 1008913531800387648) (lf 1843393) (lf 1843393)) (node (lf 1663171) (lf 6715398563727063498796) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 114359611818004) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 936839987327189014) (lf 3473695) (lf 3473695))) (node (node (lf 15772000427) (lf 7379481334988652527632) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114897932) (lf 9150593962542034059310) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1130538757541249062) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391829) (lf 8560226107782356140102) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188989885118226436) (lf 1008885487811190800) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12282405043) (lf 954848890426392604) (lf 12282405043) (lf 12282405043)) (node (lf 16577650887) (lf 1135019264605814860) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 1130534364192292972) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 918841537910636588) (lf 1543675923) (lf 1543675923)) (node (lf 2056347) (lf 1008901985317683246) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 1130517865075179532) (lf 778327) (lf 778327)) (node (lf 8121098305) (lf 6493992581253686394892) (lf 8121098305) (lf 8121098305))) (node (node (lf 10773348923200854310916) (lf 1117004870861127756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 864785693971841068) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 138000520839190) (lf 7449927751) (lf 7449927751)) (node (lf 3391789) (lf 1071971067906097174) (lf 3391789) (lf 3391789))) (node (node (lf 97318390243469) (lf 7379562399781945344016) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027415751) (lf 9150485879449511854132) (lf 14027415751) (lf 14027415751)) (node (lf 1135037413527748780) (lf 1130537658700693552) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3342691) (lf 9076870070726705397868) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 1008885488885170192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 918834387058524214) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 1130512371275055172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7527046280383705464964) (lf 1008892084880957468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098981675319574692) (lf 774706004842872862) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040033) (lf 137998238859272) (lf 2040033) (lf 2040033)) (node (lf 8121147509) (lf 129749619998728) (lf 8121147509) (lf 8121147509))) (node (node (lf 1302683) (lf 1008901984982138926) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 105564391473216) (lf 1564735) (lf 1564735)) (node (lf 843811) (lf 137998239203342) (lf 843811) (lf 843811)) (node (lf 3293449) (lf 882783596853772302) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952352403462) (lf 7379400270195359711248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 7527082325669036064814) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860044900) (lf 891802896575283236) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391803) (lf 936845484885475376) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 26941189365777) (lf 7379472334386467536924) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724066449) (lf 9150539929242110165056) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224480056519836713138) (lf 1130531063107223622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 109962438402120) (lf 11745239183) (lf 11745239183)) (node (lf 135252682399910) (lf 900806794409476126) (lf 135252682399910) (lf 135252682399910)) (node (lf 1826971) (lf 114359611817992) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 127550328602632) (lf 2056435) (lf 2056435))) (node (node (lf 86441664369572064459407374) (lf 107214598438966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 116559507750996) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 16844505108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277079) (lf 96760781733908) (lf 3277079) (lf 3277079))) (node (node (lf 128104984289447) (lf 1008898685172187152) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679563) (lf 7527172397661583638574) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 1130512369261789222) (lf 7449976939) (lf 7449976939)) (node (lf 3227975) (lf 7674737355146901635140) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 810737552788455440) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783081) (lf 819740901605031964) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 1117002666804641864) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 1130537660848177232) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035389090457605734408) (lf 138551552704636) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1548459) (lf 810742502201393196) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 738675560435449868) (lf 8389369885) (lf 8389369885)) (node (lf 991345) (lf 1098992666072973320) (lf 991345) (lf 991345))) (node (node (lf 319523) (lf 1116998271643877440) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 7895990184446622285868) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 129752774836244) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 108856349229078) (lf 3195173) (lf 3195173))) (node (node (lf 24741897609229) (lf 783705507516235792) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 9298276001523035996206) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630434348) (lf 1130511270421233712) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3424599) (lf 8707908146763358076998) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155085) (lf 107212048302096) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1008892085954936860) (lf 1482805) (lf 1482805)) (node (lf 14430150857) (lf 9150593983432754987092) (lf 14430150857) (lf 14430150857)) (node (lf 8121147447) (lf 1130538762238869612) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 94568939651116) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575901) (lf 918833291304992820) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 1130533258238197772) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 8781442889593360089100) (lf 3187075) (lf 3187075))) (node (node (lf 95119098552453) (lf 123156241973344) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736542807803314182) (lf 900814490990870572) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 108862053597206) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 7674638258362913259556) (lf 3408175) (lf 3408175))) (node (node (lf 6936768500368374268044) (lf 864770300809052176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730767) (lf 8265096207105371308084) (lf 16040730767) (lf 16040730767)) (node (lf 7449927727) (lf 138001863180344) (lf 7449927727) (lf 7449927727)) (lf 3260777))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 8707709976289488437388) (lf 900799097828081680) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845455) (lf 9298167918430513791028) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946281) (lf 127553751547960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217707533) (lf 92369916755996) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 774711505488019486) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711868617) (lf 1008923971792142422) (lf 16711868617) (lf 16711868617)) (node (lf 136905775538359) (lf 1130538762775740532) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10182981059645083369476) (lf 810743601377476654) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107757) (lf 900819992307105846) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 1107970729880502284) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 1071933684510556172) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 1135030259721961539) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 9150503889449974857772) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 129752774836246) (lf 16577847527) (lf 16577847527)) (node (lf 3244337) (lf 8560226089090658467876) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 105015105872015) (lf 6420178592157042720796) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843385361) (lf 9298167919530025418806) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584161873) (lf 1062957274601717828) (lf 7584161873) (lf 7584161873))) (node (node (lf 17043571204107) (lf 783713199668355102) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424767508503) (lf 8264925058224903012382) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 90170355646472) (lf 778323) (lf 778323)) (node (lf 66528440295481) (lf 127550328324104) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51129237020685) (lf 1116988376039227438) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309023) (lf 1008916278968844360) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 936833944174329870) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 1098956382188781582) (lf 3162383) (lf 3162383))) (node (node (lf 127005875314855) (lf 9297861653864642740240) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147973) (lf 7527091332868290822190) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 1044925283906158628) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375425) (lf 9076861030542101807152) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605713) (lf 9150359765465805717532) (lf 35737416605713) (lf 35737416605713)) (node (lf 8929188018558074372242) (lf 9298122889031309770816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 1098987171132375110) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 112163273637964) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023605) (lf 8265096195010743402526) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956932425629850) (lf 138004547862536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 1062957271447273480) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1581215) (lf 900827140743299136) (lf 1581215) (lf 1581215)) (node (lf 106115624304816) (lf 123156577517664) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258149) (lf 138000520839188) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 1062963868517138452) (lf 3440925) (lf 3440925))) (node (node (lf 127555161366694) (lf 7379472327789397770256) (lf 127555161366694) (lf 127555161366694)) (node (lf 59928820162629) (lf 8265060175009817395246) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1062940781927301158) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375437) (lf 8560226106682844512324) (lf 3375437) (lf 3375437)))) (node (node (node (lf 108862792384647) (lf 900799095143424016) (lf 108862792384647) (lf 108862792384647)) (node (lf 106114751766673) (lf 7822338307344378200092) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 8265105227498765598796) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 1071984265065775208) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14026940559) (lf 810742501865848876) (lf 14026940559) (lf 14026940559)) (node (lf 1564827) (lf 94569275195436) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 85221546852364) (lf 16980353237) (lf 16980353237)) (node (lf 794689) (lf 1071986461069115400) (lf 794689) (lf 794689))) (node (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 8264952087519248678956) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 138005084798996) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 936857579513495574) (lf 3162407) (lf 3162407))) (node (node (lf 59926403915789) (lf 8264952072126085890064) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 8265006135112823734324) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 1044931880975925296) (lf 139104127590573) (lf 139104127590573)) (node (lf 3318163) (lf 9003056057440805912656) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 286739) (lf 286739)) (node (lf 61026184060943) (lf 9150503874056812068880) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978771065159822) (lf 7896071254737473241142) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584211049) (lf 130852286480440) (lf 7584211049) (lf 7584211049))) (node (node (lf 95117487743109) (lf 783715955829489692) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025196665124454420) (lf 1008898686111711262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711950549) (lf 9298276023513268551766) (lf 16711950549) (lf 16711950549)) (node (lf 1117028513516142806) (lf 1107962482066030600) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 47832447049751) (lf 900815593925050414) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 1008906383364194358) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 137998238924814) (lf 876645) (lf 876645)) (node (lf 3449251) (lf 8707800028486463782924) (lf 3449251) (lf 3449251))) (node (node (lf 8412490009117514285188) (lf 136352529055856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 963864885774172204) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 138005084798998) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 9076734923155465437220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651750) (lf 9150296715071022415900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 900825486107148352) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111225344864161882050265136) (lf 1098986071620747332) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 25840603750407) (lf 94569275613228) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104730989123407855654) (lf 810734801861902366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 138000520839176) (lf 1827037) (lf 1827037)) (node (lf 8121032761) (lf 936839987327189000) (lf 8121032761) (lf 8121032761))) (node (node (lf 85837127663780156267462668) (lf 98963563241524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516127) (lf 954875282463555660) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 1062934733740933134) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 792711603501269006) (lf 3408145) (lf 3408145))) (node (node (lf 6715398561535624495238) (lf 711647913478176784) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027399365) (lf 9150404811357684154414) (lf 14027399365) (lf 14027399365)) (node (lf 136904835670185) (lf 1107975678689460260) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195205) (lf 1062957271447273528) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 734173610343907344) (lf 1543577607) (lf 1543577607)) (node (lf 11215908654132681342992) (lf 7895990175650529263644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308438262509879364) (lf 1116998268758130752) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 112434528969722038816768052) (lf 1044949473161969744) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44531361898505) (lf 123156577386563) (lf 44531361898505) (lf 44531361898505)) (node (lf 1405189058732695606) (lf 1008893185466564638) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8389402717) (lf 138005084798984) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 1044943972181000200) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843357) (lf 963875879145463872) (lf 1843357) (lf 1843357)) (node (lf 680003) (lf 138549740404848) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 138001863180308) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 891802890870751254) (lf 3359007) (lf 3359007))) (node (node (lf 3020251147) (lf 774698308261478416) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114947140) (lf 8265105211006091182126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 1098969578946330662) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211601) (lf 8707908145663846449220) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 918841536031588368) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 864788446912512144) (lf 9150503880653881835548) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 103367511432038389123694614) (lf 9150593979034708475980) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298276040563618382004) (lf 1108013062084804712) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14027202705) (lf 900827139401121836) (lf 14027202705) (lf 14027202705)) (node (lf 2056371) (lf 900815594260594734) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 891797947766325260) (lf 6510338135) (lf 6510338135)) (node (lf 8389533761) (lf 738667307118788620) (lf 8389533761) (lf 8389533761))) (node (node (lf 55528894341157) (lf 112161125695564) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 8264961094718503436332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 91269867290646) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 1107994367903711254) (lf 3309863) (lf 3309863))) (node (node (lf 90673421238059478307651596) (lf 8264961079325340647440) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 7527172400960118521908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 1071953478740197424) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3514795) (lf 9076870055333542608976) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 8265105194513416765456) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210993) (lf 135250333057080) (lf 7584210993) (lf 7584210993))) (node (node (lf 112711552966797) (lf 864780749122306076) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675319574692) (lf 7527046288075924013086) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040021) (lf 1135043453861691504) (lf 2040021) (lf 2040021)) (node (lf 1117028512710705334) (lf 108856348934152) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 237595) (lf 918841538044854318) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 900825489865244736) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 792718756098211854) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 747675606019391502) (lf 3211529) (lf 3211529))) (node (node (lf 10846928735012479320070) (lf 1135043458626453624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 1116987273641852972) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454227529) (lf 1130500274499485732) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309881) (lf 8707800042780114944038) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 918826693429919772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 9150503900445091135552) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 936857584546742342) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387275) (lf 100066832859171) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974220161190) (lf 8265006123018195828766) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 138001863180296) (lf 1810587) (lf 1810587)) (node (lf 16712114409) (lf 107756703383560) (lf 16712114409) (lf 16712114409))) (node (node (lf 10551816850382935736334) (lf 900827140072210486) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292335) (lf 1117004869049188428) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1098963530759962638) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 9076861011850404134926) (lf 3277077) (lf 3277077))) (node (node (lf 8486322024707295297670) (lf 864783497096069136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747652) (lf 8265006131814288850990) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150634525732254580904) (lf 882796796832153638) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 1062963868517138488) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 774698305241579536) (lf 2617368583) (lf 2617368583)) (node (lf 97318524526761) (lf 810733702350274588) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916741) (lf 1008916275210747976) (lf 14295916741) (lf 14295916741)) (node (lf 139104664576213) (lf 1071971070926241872) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44533509398541) (lf 13087604848) (lf 44533509398541) (lf 44533509398541)) (node (lf 11584834534455200006170) (lf 1134993975838375966) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820701) (lf 85221546557452) (lf 6241820701) (lf 6241820701)) (node (lf 1024113) (lf 1107994367903711240) (lf 1024113) (lf 1024113))) (node (node (lf 15101075601) (lf 105564055928896) (lf 15101075601) (lf 15101075601)) (node (lf 1728707) (lf 7084333445201925619756) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 138002668584980) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 882802288551657494) (lf 3490079) (lf 3490079))) (node (node (lf 15772016811) (lf 7527055287578597376016) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 9298167915131978907694) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630988) (lf 96767425577008) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424597) (lf 8707800060372300988486) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1006739467) (lf 1008913528579162128) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 9298113862040845713436) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 9298276018015710412876) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147507) (lf 1099008061853302892) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422740499) (lf 954857689941966892) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150015983770) (lf 95668786823214) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 1044920335097200652) (lf 6376054815) (lf 6376054815)) (node (lf 8120967233) (lf 738667308461096972) (lf 8120967233) (lf 8120967233))) (node (node (lf 10773348927598900822020) (lf 116555749425219) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 9150449846254446313516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 16844783638) (lf 7449927719) (lf 7449927719)) (node (lf 3457325) (lf 1098992666072973334) (lf 3457325) (lf 3457325))) (node (node (lf 130304007577765) (lf 7527136352371890192400) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966988999) (lf 7822338320538517733428) (lf 14966988999) (lf 14966988999)) (node (lf 1957999) (lf 1107982275759226928) (lf 1957999) (lf 1957999)) (node (lf 3178857) (lf 9076897092324469669996) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 9150593946049359642640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750395921) (lf 954863184077553718) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695729) (lf 936856485035114564) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7527046286980976582794) (lf 85769423708188) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134153036538020) (lf 9150359766565317345310) (lf 134153036538020) (lf 134153036538020)) (node (lf 2040009) (lf 10402037768) (lf 2040009) (lf 2040009)) (node (lf 66528440393833) (lf 91262015422472) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269907) (lf 1008901980485607470) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 1116998271979421760) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 882790748645785614) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 891790796242731022) (lf 3326217) (lf 3326217))) (node (node (lf 100617059377319) (lf 7822122127965194256400) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 8264952088618760306734) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 1130512369127571492) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473723) (lf 1071953475719856176) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688749) (lf 7527046286976412385308) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229187940496) (lf 9298113881832055013440) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 1062958374113345606) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 109962437656643) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161190) (lf 9150485867354883948574) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 138002668584968) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 129749620293640) (lf 2056427) (lf 2056427))) (node (node (lf 999903581552459918) (lf 1116992774085738550) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362543153) (lf 1135023665605214292) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 90170355646484) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 114354578456596) (lf 3293463) (lf 3293463))) (node (node (lf 128104984289445) (lf 92368641327120) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772262603) (lf 8265042160611307880494) (lf 15772262603) (lf 15772262603)) (node (lf 7315742795) (lf 936839992360697894) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 8560181070686570725444) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 819734300642795536) (lf 4765048839) (lf 4765048839)) (node (lf 97318524493969) (lf 8265006121918684200988) (lf 97318524493969) (lf 97318524493969)) (node (lf 1098999269653364932) (lf 1135017065582559304) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028021) (lf 1107999867945271376) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956877) (lf 783720896249823267) (lf 9731956877) (lf 9731956877)) (node (lf 1548443) (lf 864785697729937452) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 747682759690207244) (lf 15101305045) (lf 15101305045)) (node (lf 991329) (lf 1107999865461932040) (lf 991329) (lf 991329))) (node (node (lf 352291) (lf 1116998268757762112) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 138004547862548) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 114354578456598) (lf 3227941) (lf 3227941))) (node (node (lf 26941055082509) (lf 9297942718657935556624) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 7379517383576880857140) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623227781164) (lf 891809493645049904) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3359067) (lf 9003056051943247773766) (lf 3359067) (lf 3359067)))) (node (node (node (lf 15944059559947) (lf 1116982327450206224) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638579237) (lf 9150593952646429409308) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711868629) (lf 9298167936022699835476) (lf 16711868629) (lf 16711868629)) (node (lf 66528440148023) (lf 1099009161364930670) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46731190509587) (lf 107213927350316) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 954862088324022324) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 1071941932861472780) (lf 1826975) (lf 1826975)) (node (lf 3195139) (lf 882782497342423052) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 123152819290179) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 7822338316140471222316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 138001997414422) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 936838887815708708) (lf 3457327) (lf 3457327))) (node (node (lf 8707709976289488486564) (lf 9150449830861283524624) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040681671) (lf 954862084565925940) (lf 16040681671) (lf 16040681671)) (node (lf 13503521126143666995246) (lf 108862053597240) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p36169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27234bc6370ce11a4e349852d0d2d42661a884df09c20dda3d1c2d70f561e8a3c7c82f0f1d425e03d809aa12b048408d809aa12720cc40e5091a10e3dd4039508f80a64142846c2a50335422e010853ca11315f4843c34b06f942161a5805f06fd207e408881ea1070b7c17881fca10305942c5853ca0ff066c83ec7f10e293d6e1cb8f5a9d1f035c06c8e8ea0f701bc3aec75d20f320cc38b50778ff61e1e4138786a0eb167c839c19920e31fc43fb4f6f90621e0a7adcf5b1ede01ba837cf390f9941461a5837d00de3dd63dc8f6f90621c527b6c3a1072a32ea3ebc82f0fad3d7629e86bd0c76131a7adc34b02ba1d9c3dc819b0cfe0dfa7acc3b30b613d562bf85b29e9f0d241b04f3990621ee2794c4b7098a0faa792c15b02e93c8e1a4854507360d823c8c2850a8e00f40bb40a3859a1d9c4188790813f19a43654015813e00540514665883e036a252c4e506ce0faa1eac6650cae14f21e8c3d1094a0f52790c46d1e3f1c3c3a94f1b8dae1b546484f198dae2b3a78bcf1718921b5c6264f178dca1b6c64946cd89d21b3278ac6bb0d961b3431b855d0a791c0600887010dfd1d962ac836e8e0b156c0dd85b48a13184c2b585a2835f151c0ba400b81aa013c029804d0a123d9c78f800b07fa3db2005c04f0a12014c02580511ea6034c7ac804d1e3e08848358f6900161abc7ae400b809e1424029804b00a23d4c0698f59009a3c7c110906b1ed215ac0b2800b0366163c3688f6e8017013c2848053009601447a980d31eb2013478f822120d63da40d78069018a002c00081b91e9e1c147ae450981a60354034804f00a2013402585091eb63c847aa905102ca164483581b31ee206e47a88f5f0d5e1d942028f748ecb3dc42b585471ebe002c00085a10ff21c043ae8177050a3ce2284c04f00a2013478b8509009e01341fd83f91e4914262c8804f009a012c78c850920d61d941fd8f288ecb3c6402581650b2214240d981b920d606bc03480c5009e0134005800107f63c8c78a8f1b0ad61c162a385a10ff21ff438087050eba1e540ba82cf03b20cf413645099e321644027804d00960884284869b0eca067c8368f299e463ca478d506d875616e2794c3530d4e3ca41d48f2788ea0e2a3b2c69b0b2205940da81bd1e463c9c78d45099e3208842c88069009614240cf835307520e2c2458b2a8a133c642c8816501a601a4062804f009a012c28481b5037a06e479187651e293c660698f18a0d705942c281bd036541a62b5860f0b45419e34285110b4141861a983ab0b060e2a826d0570f253dae1448f8c9e3b07641364d0f90221e520d7c2a101a60354034804f00a2014c026804b001600048268d0f1ece3c7c7b08f591ea608840b281b7035e148429585690b1e16140dc8f6f1ed23d3c7ae85470d4e16843fc87010eba05d40ec81e720c23daa687c2a1009e0144026804b1a1e3d6c7aa90512081343e15080c5009e01440268f170a130d4c027804d009616448208f1d07460e2c1fa83fb07ee343c68685091eaf11c42634f1d9e3a3d5a832c35102c6011c0155063888a131a830c3dd0bdd417e2af83e306dd417627284c6904320cc39a480d90622032384c7091041416e69a8d33098d142628483db087d416682b87f8a0ab159c02383728f6b1f9c3da504da09a0a8406a804f00a2014c02590551ece41047aa5055a09a0a840698069009e0144029804b20b23d647a98165036e06bc2c7858b0b0a06e47b78f6d1ed23d3c82a8f5ca0b30a84826804f00a2013402590411e2f0fec78b505790661d7282ac6a70ec9414e31b8694a09b0a8406a8069009e0144029804d00964134828905307f60fe478b8f2502ca16440da81bd03723c8c78a8f1b0eca1a6c793c6a70d5a3ca47938637204f11d434a47658ad615140058001204e1684043880102ea1c363868764a09b034c06a804f00a6013482650539e3e08847a950519e4208847aa4f2d844206e40de8f2ca09f13841de843307d5412e37186d9173141161fd904a8e9f41143a74f19809e013478c904ea07f0ccc81f504f809e014c7ac504d9eb63d6478cc3fb1e31412e1fc82329e3b088478e504982ca06da823c30d04c60d1a822c83f0fd1410e6f183fb1bbd41060b28591036d40fe1868346a07b1ec4392c8270e49409e2b590268e6f1cdc083503b90221cda403c827100d40e664985e9172140de2719035862e40ce35d86cca06320cc3d7502f8b2206d2006c00d0002152c2ed8361100e209c3d8502d8e8a1faa3bac8370ee91c3e38787dca05709741a350298f6a1f9c3b15027801a00042a283610b4240963d788330ff1408e0e9822e8b7716042d845b98b7214842dd48178b0e1a42388c711102d408615f82eb046d407e0b3816905ed40760528236a00f401c503824716f9406e35d83190bd21b3a80cc7110e62036a80bc7a90e8b20dc3a2501582f60c4c0fe501386aa0d5c263486990d621a40155011860e13747fe500f888211b2806c5d103dd402e13a81d306260bda804c11709ba04aa803c249049a271a802c56306e9400e3ad87f190621d9a37ec6fd0fe2147a3bfc8190efd1dee41f877a906b20dc41a50018f4e3ffe41f874e8fdf21143abc7ef0ead20f641f883c8e970c4c0ff47138e261d2a7fec117010604b406d8745106e1cba7fdc3bf07d13fe62e382f1098d) (ReplayFast.packedGroup 6 0x6dc88acf8f0a93014c2a487b98f7220c438a910ba20a43ee02980708a9315e484341b7a21606dc2c085490aaa451c87d41b79efa06dc885510f86a6155402283a706fb0f9c1b941b7a20a43ec7bf80cd1e561524029807102ca014c1a585810e3e1e943e1910f036e08a47c5857506f9443e38e87e70f2e1c5c41987af06960a8488a910ea257156489545498a92442a8a6c4fd098d452e1518f508a93152487dcf7b00a243ec88650efa1de42228a0c44d1f1915262a4910b9f063c9e1a98581075a3c9a2a4c1651f12160402985490366442c886d10500e1442e10480530e3e1e943e188151b4a3df40668f2b04523e2c2de860d20bf15d42ff4da5a1ee3e2c325c575210d152606281bd1efa03340698f2b1df244140de8f7d1efe3e242c08da50a9218dc7c686ab0c460cfc3618c4f192e0c4436445498d22014c150819f1ea2426c09980710e2a20c439d910b022101ce7c3864b0a2a14348a58f8f0a9201ca6d1c76710621c5403a45498b0a15247c49141221a3e0c1a98da51b460eb435b838b1f1a13f4238847f0a9e3e043b2905f07b2131a8a5c6b52281452602990868a9345042a486b71f1901ce7bd805100e61c743f3876f03360a947bf46398c720bda8a2c33f059d450629f91452281451e0de85b2a28b160c1d685b0a287143484751419f06014c2869090a21b1434886513f874e16d289ed0f7103944ee3d2882ca27320cc3f9851e90571f9c415513782ca06d289ac48b071544ce38b806ca263160c1d385590b6d444e00180b4a20f1eec844464b9f0e441c889864aa25f0574028908d8af64232896c5c10bdd01d6039800100e944ae1d385b0a2530cfc1685117869200d41b151138b060d4c1d6838b091615542d8481d8da23e2a325c64b1ef63dfc7c1857d00a641fc7a8464b9f0e192c7c191050d6a444a325cf7f1f0e16140b29107222e3e0c029834b0aaa441403787170e3a20cc3f387af103a1e2489582a1036a06dc0de8f7d1eb23e041b083c12226082415091291f1a1a4429986310bde17ac0ec86c1049e0b04325512b9f06014c882806f0e3a1f9c3cb871710661ebc88b834b221e444a894c6370d21443e8828555059a09f48878f8d22470a2479d510f8c6e443a88bcf83222e3dfa88dc57d211d445e029910500de1c7c3d287c3222e014c882806f0e3a1f9c3c487970e2e20cc3d7869b069615540b28585222a0a8416281b5036e06f41048f7d049e094c0ec8f591f020d841e085ef0b82185c7c55115a236445286dd0db0bd5446e2aa869b0b0a16cc0de8f7d220a0d2c88d51079f0e448c88351278e8a1d42892c1d705ed41e683c87aea2473d44027807322431c54418873b0b060d4c1d6838b08ea3e3c7a8911f054e3dfa88fc58306a60eb41c58f51009e118488ec113221703d479d51079f123e0c7bf8f8700a64414037871d0fce1dbc88582a122323dec88387970e3e1e943e1871710661ebc1a58f5121963e3c88685751f1643dc7be911b8d361aac19f8f8d0592155c31b827d221f19c4224845b221d44660ae857d0335442e029910500de1c743f387890e3e1e943e1910b222f42247bd51158d4a3e3a889cf8f222315e484749ff867e27fa887c3631f01441e8838f7b00a64414037871d0fce1e243cb910b05423dfc167910d0aea3e2c87b833f1ef94436882908ea21716140b281b5036e06f41048f7d1efe188c884c33f04a5441e029910521f601ba882c0311e7541fe0ae82a320fe01ca881c20b033144061a5815d0afa066c1bf82a108c21a5287fc7c121d2066287ec05300e643ee38f87a50f86422287cc2291f1543de111906aa1eb43842cd50d1a1a21dc285bc2a30d5a0a2405190b6a1e7004c011856308b60dd2878d0d900e143be3dc883121db1c5403850eba0621eea874c7e70edd439e2998604a1cb15042d050e38b42438684390df9e721fda86ec20d0331436e299866aa1b31c7c3d287c3210d430614481069e5b0d2c1bd42cb9ea23e3c15384611d52013c0b283531b4a368c27e90d9005a011479d8ef901ea11c42458481090a044c39e873f10221f9c38d87970596158c1b783bd098e13a42f890c104fa0a5416c82b9205e01ac16680c701a61a9c7968f7c85973cec7c6829b0d420a2460286e7059543667a88f8f054e11841a9848106ea14fc2b185590abe3e347c38f890c661a842b68685105220443fe90d78c36167286ac6370ac614f23dfd0cb0f7e044a802c351200900160278113000a01c2869c2ad216d43463d288010b39433e1c683a50b4215147c050cd806600bc77c47bf853e1efa865c57908ce0dfa864d0af00a6431e3ff90c580e20af63f3871c85770aec17182bca187155c35b85b68f23056c3c850c18cd609dc2f850b782ba42da85fc15d054a066c83885a2a17b1dac395c8270e5542ee0ae8199217341f403850b78ae2016c0cd50b582ba03d4151819b2167044c3b6829f90221cf214dc29f05b60a6a817c065205d19ce1d885590b6119be37386db1695062e0b18043031517d61de840a8be319cc292866e8a4717d429185f0907320e43bbc8190eed42c63228647187d42be2b785a0a15b159c0c950ab80f60262854c3370569429e29d802aa14b1484851c5230c0942860438a6aa13f1e94400509d90621ee4843417582b600e40f38174a13701ec061409d80f6)) (q (ReplayFast.packedGroup 6 0x1e94400871710661ebc07a83791b4219d42c69105223e3dec7958165205e430403281b3019a0a841d28209022604447c084f7069215141b180b50882112c03c87dd88d212b43ee882f0fc5441603985710e3e1c743d287e710021dbc88f9104a27b15c488151358d5e01ca891c48908ea2cac3538f8ea23f018c1a9807307160e942028f811f16444e2a2856b0c26167a882d1031e55089e1138f82a1f3150c35490aea1d315bc87042279d52014c03983990ade089a860c0730d5e2caa84fd025215d3e1e039856d0d46433a77cc71f213e167a402c23900e616540e447f3a13e1c7a3cac61f0b3d1d9e03581e30e3a09443f387888e6b1d9c41885738e2a01aa201c403098d1046889806a86f70334035437580b642d2039c0731ef63dfc7c38ea906ea0dec7c780510d6e10447c6437b9f0e1ad41bac37b06e9104637f8f3a86f73e1c2aa8f890aae3e347bf8f510d561b0c1bd8f3a80ff01442bd86a121f101ce208807f1f0e160c039838d06a6019489a44119d523e1c039838d08223df40de85b888233e1c03f80651ea2013c7bf8f271f1e0a9c2c18073071a0d4c1c5910508c20dd429f85590aae15547c08f8d1f120d2431986a1001e3e2c2028f2b019a1042007c573001d104619f806b0fe60b3a1bac073071a3e1c03f85830b6101fe754807f0822004c0118f8300e60e347c383931f02156424b83748dff0a2435080a2897320cc402441180fe1a6c7c18f870d6a1adc37f8ea8881b103425c84108dff3e347c78f7f00e60e347c38053072644147c085591e760a2437f8f7d01461cd47bd40a3854a028c3dc47359f1e44f47c346ff867e0b443c987951066204439a876d0e361ee40358f7b019a034c0b28f2b0dfe3be2859c0b51ed720c4393480f904e203a5d9c1e30a960f348ad470980a603d43844739903a0942384c2ad08ce42cc88c425382ba094a03fc07f1d510dee29f912306f60a2439c87090ca120562ff87710f4a205237fc351008a01ec1ba802b0892116c0798f6b020d01fe7c190c11ef63d447c3807307263e042ac83511efe44142be805f02ba0d2c1c6911d0ed21d9c41988310dfe1cd438a8bb300d60dd40228f3b1df242d407a846108ce00447c7807f0b02447c7b5810490471dc432787a5104520960f183cd01190dee2ab8f8d0ab23e04891803f06f51e6e41f879b05ad1fce8748794801f16f43428825105a20cc3d287f30e82147c0078112a2a31cf4874c8110e3543067c3858500e63aa41c98f811eb315647ac4bb38892116c79d8f8d06f703d486040739f0e01cc1bd80651ef63aa40258f7f1766441435a80711f1e1c7487487b897673dec7bf8f51176615ec8a88f8ea257160c89551518b060eb423a85b10a4a1a3a5d9c2a302ba2ecc0cd514b82ba0334105807520fa065a1bdc07306f63e1a881c15d2205450631b868ea24715642ab91411f012fd62aa912c8f7f143484347378e3e1e943e18f2c86f73aa47c18f5106f63dfc02591050766127c24484951f022fd48828f7f0696012c2c28f3b01ea1cdc7c78467054e1efa39bcf3b1efe448c88f87b31f1a2044144844d0e6d448e79d911f1f1a153c2268362a23f155c31b86710cd61a545f8c275062e0a521bdcf511d523e0c1bd8f7f009644145f88bf59ef601c483e911c97e33dfc2c290c31f1a3cec14d828917ea1ad42458f8f08ce2fc25fac6ab17e90dee7a88ea91efe012c88280710e3a1f9c3b7911d1ef601840de8f2b1efa03341bd511d854644621bdc04b1ea20d2c754910500e21c7c3d287c321963e3c35a871d0fce1dbc38b88330e6a3dfc79d80f5223a041c224837b00961184250814902a626a408789eb223206947bd511d8d6a16041448f8d0aae16c2039c0731d5144560b2902ea20f42f405a50f98f7218cc342913b0ee142e61a88374a11b421c7b7c0b50e561ef26d2c7af1066017c88342538332094c40ecf6f0ecd06d6418873a80e73e1c0398f7f103a06d2415c2a303352076882858306a60eb4793838b1f1e3d44230804f054e01c438a88310e7644721bec351008a0df2289c5130a22143423390cb054e1f044158684836b3e0c0da80530a1a089e88290f0836f0ef420741b5844e06dc0da8f7e836f014402691571ef506d688281b700e21c743f3876f0d6a3e3c3dc81b51ef51ee60ae908c836b1ee47c1910500e21c54418873b0b0642e40b281b50542447a3dcc1b70d6a3e3c3dc881d1ef51ee611380530f72369285cc227036e06f47bd815d00a2452c88280710e3a1f9c3b7819b0af61ad47c74bb3a20a42e240ec051054a454488c4227836e1ad47c7881d041244145d982271ef52ece028857b2175089e5d98f830b06089c0b281b5054244147a8804f00e21c54418873b223d2ece0db86b5222920760db82270d6a3e3c7bf8f7d0d363d4402782a7220a01c438e87e70f2e0b3c2a4c24d04822bda113c1b70b5e3df40698ef9019a3cac0628f7f03822ecc1138f8f0a923e0c202881c844f07042d786b11f1a43e47bf8f7d044e08a41a38f8b0616185c8918bf2a1f3051c84d4bb3867e30bc122861721f22eca8adc5bd0bb545463b887a50f8645428acc0f5022506de0db9121809e3d420dbd10500e206dc8908f82a2af3cac8aac22120d5454e2978531005545460299088a29f0d2c15690cb2232451e87487c0836f) (ReplayFast.packedGroup 6 0x3ce43b2516d8a8218742cf516b8b821f8a837c62d20de10aa8b4c5430d5a168286ac03b21a9459e2a78362a2cb40941ae480f905e1dac287880ea2c7150c313859ea27b44f405a5161841642d28afc7f70b39441e8838196a2bb421c86f85a2a2af0a8c87f51558b021ac48a0514f93e2043c50c514782ca00aa8a2c50d1e9d44f63958010a2770ef41f545a58fa21ec22d1c5a50a1a168a41fc6a7107d367e6ce8d9f098d408619b90208e0f1c1c3b7513587923d3a3dfc7bf1e9d448e35b845ea2431bec3d6511f883a2ca288ed025220941c68389104a23344142a2803f0ff240c41b1510d80ae44f2885c571033144162a2859ea20316241c550ff8eca43768a3907484a70cfc12950d587923c8a867c0592175432e8568764a193150c35685a4a18316ac85fc6b50d6e42f631e853ca1771d942be820b215942d605a90bd033142b63e18771033140361118ffd8b1606ca7adc4af1eb5203e40785fe9ff316441c54f8f8b060e2a7bdc0ad0e013d6e259840a9e77017c8804bb38af63d6a41fc571217d20de02890ba90670e648644831860a3ff2417c5711e751e562a0879486c30d241b048298ae23dea39fc5710e7d209e2ba90c081470144051451380ba144a40dc6bf1ff12066183900c90230d447c747f5809a44f203fc2a500fd1bfe02886fe8fcf18345d947e580a2440a3f1c35121a91f8602f914e8f570d2c86547a580be44720d7c15b035d027e35d809e8257045c0954137823204da09dc119027505ce0ad817282f3056c0bc417182b605c20bbc15b02ed04b608b812c825f045c0974129822e04a21aec34906b90d7e1a4835e86cb0d241b2413d823204f209cc119027106760ae819c832f05740cb437f86960dfa0ccc15d03310e061a583808eb31eac3ac474d8f561d32385c7a50e151e663d287988e3f1e9438f47078fce1c1a3e0c7e70f811f2e40c87ca8e632064398478b905e1e2a3cfc8370f3d1c0e41b87028f9320dc3e44635907e18d23d0c83f0f411e3641f878c8fbf204441447d1904e1f42391c8330e450eee41883ba8df720c437d4635903618d228fc7f50a3d12b63f284ac8f8b1f8c25647a18fbe12b23cfc7e109590eee3e283ba85af1e8416b479d8f3e0b5a381c79d05ad004638180108df71bec00847078e0e0042385c70b0021422602c864aa0eb017c88c507382c642b20bac54d02e91d9602f90888d9b1aec366470586a21d92365c5850e0903ee08f80fa8c7b1af431e41b382ca06ca0d8c165036104c608d81308327058c0c9419182c606420c6c1630319063e0b1818e86e30d441b8437786a20dda2e3c6bf0b8d1b2635d86ca8d8f1aec36444478d761b1a1c5c35307150d5e1ab8446827f047409f46cf8d761b3a1b9c35106e50dbe1a8836ea0ab01848aa504180ca410280dc35120a9402e274901a9f1f0f7c1b9473d85d60b9415b42078a1e17fa0cdc57102ba1cf40cd420184020b741034f8d8c0e166a7c1c07701693e062b6873d21a50df62af837c9eff0cdc80547718f4a1dc21b0c03b010e0d827bdc15d0a1208348394f51877a0fba3a0c63308ce0ab43a04f3b82ba083430990749d5341c42cf482d8f821f9c3ff87978c52167a3a0c1130d0a44ec3a0473f8d4e1ee439ed0710b411c9e870859e88cb437c2cf4463877a1022039cea9224201ca225c60f0b3901ce7bf8ea91e7601e41c68073073e3e041cc8f831f1a3d4407a844b08c211d47c7856d054e044c39e87410e7e20443d287e70ffa20b43cb8685059e1444372859c889701e41c680731d520e647c18f7f1e760e7c7c08f5108960d442ca838b0ad216342c88f8f05763dec0e282a70dfe42d4393846308ca127424b8b0f1616132c281844f0fd61f5641b87d49f1b0d4403986ad0d4e3e347c790f308ea16341c5501781ca030a7c3c03500e136860998158900b405c1a040799d5201cc7c3807908c211d47c78f511efe1a9c15388050ada36827c5c15d042e06627c4c44d06c70d241b14f7d8c1e167a03cc07922423aa203ccf7f00f2443475440799d52448403c471d82ba066a03cc71d0fce1dbc38f87a510023e1c1a980731ea244d44158f7b00ca164403c838b1f1e15b4867482b82ba15c441540799f0e163489a871f0f4a20041a980791efa01cc032838b219e14342b585a51f16088c30285c10c363e22860c15d0c96085c87f4f879f0e3e0a833c56f21b13e1e75480531f0e1e9438f910aa05f031c0374f878f8601cc795c56f210d3686400882d20cd20163d2871f0e8200123d7c03100e10b2e165871c8e770a848a2422782ba437203cc0790916089a165c7e70f2e4512113c079044e20147548f3b093e00c47bf869b06a601cc7a8804f05960e7c7c0844b071616342c885891f1e0aec7c582a70c262c42165c35300e601c438f871d0f4a1f9c400876f0a120b2c7c5858907150b2e039806500c63dec89e8f2a80f33aa40398079073e3e041c68227100a3dfc39d84751f1e3d4435382a711b22c4c15d80650b220b2c0d9473b9d5201cc03c839f1f020e3411388051e761c9e7bf835300e63d44225838b0b1a16447c782bb0d4e0a9c589444b80e601948798f7b216e3e3203ccea9100a089c79d8f7f00e6448c7a8803100e6013c038871f0f4a200403c8f8f0d4e3e1c5954079806201cc02780710e2a20c439d87270e3e))) (q (q (ReplayFast.packedGroup 6 0x3e9c7fa910907f63fb430c80630b063bac73e8e7b1e9a00c403587150e321fc40da8787044e3e6c22e838d07e60e742308fd308e215647bc840301ea044c22c82a121724124022804704123c4c7c881df04a111767fa83611f4e3bac7a6803100d61c543f882271f361c643e8871720ae44241fd8fed0c32018c73e8e7b08ba3f4c8ec8f1323da3e440218f7ea3db154c8df8fba88bb1c643e8871720ae0fec7f680631cfa39ec2ac83a71f1e100421583c10e0a406c8e884451f22011422e8f131fee15448e04f7f83763dfa201c4010805089e2bb8226a2133cdc8848fbaa3d710ac8f4c7d10e3144267759109234b00c47a6506d850e41b2884c3611f4e3fd41078eeb019a013420887190f0e1cce30b9108882301ac77543619fea10447898361037e06f47c88fbb1f3615dc775802f234a3d3439991eb00d51cce14291e91dd600bc399875b02e2020c08291e781ea3de28f2c3c123bb154c7a751cb8aee00bc06391dca0db15440bb436186c241b47c88eeb08223c4c01785b90d6e3eec7fb82870aa205dc3b08d0f2395478e2ba91d38726421a8e5cfbb1f223fdc143869b05362c0c168849d0df22c0289ac71f00e10d868368f91226a0d847f65135871a3bac2088f13005e46947fa80d500de1c5c818913123963f4a898c55322690d861c6906d1f223bac2088f13005e46947fa83b107563f4c7f185530aea474c84e875b0f5a0d84792506d9dd61044789802f20da44c42b485831fc646948ead0f11dd544c62ad85b522623fb48368eeb08223c4c01791a51fea0eac7f1857521e1474e7fa85751dd6104478991b1805e423a898d1311fa610447898ff5082a0f241f68615166944c6836855b08223c4c7fa8eeb226246c47f685b523970e9c8e68fe2a3630ec42da5131a0da10447898eeb0ad2160c2c28fe31f3641447f683b123c941b62ad838d20da3f4c02390b9092e16e21dfc3bf0b8d41b61c68eeb0726475278ec3c901ca26ea208ceeb22621044016803323963e42208cfbb082244c407691a51fea3bac8368f9b0aee46c438a8071071a41ac7f1858307f616d479b855b042e3e4478e8198a3633fd42bb8411234a1fc479c8199042e3cdc1fd8fe320d6421a836cfbb082244c48d28ff51dd6161482a8f37236201c438a871b1e72343c8448fe3075641b488a86cb0b6a1a6c1508f910aae0b341438ff6a36316141c6906b0b721b2c2da8fe30d363e4429f8557222a3fdc150828702ee413682682cca34b3bac028804d1f36415479b4107a34a041a898cff5037a3e6c2bb8eeb00a206fc7c880331f7610440768f1d0332085c79b83fb1fc641ac8774f1d9dd600cc3b4876f20ae0af4038838d1e3941ae77591b1072601147e94f1d8a1610fc1ef8fd30aa646fc7a644119fea3bac7f68411037e06f47c88fbb1f3600cc2bb8f1d071a0e747e980450ab242e47a684491ef203d414291bd020e40ec3b64f1d9fea10440de8f9b0aee3bac02881bf1f2200cc8f68fba96573c740b844119fda3bac2088f9b20aa3cdc06791311dd6415479b804d0b0a3fd48e98fd3006a01bc38a8f3921123f8c03283ad1f1e41ac4dc826109162caa8e9c0450ab20ecc85c84970b6d44c6775838d073a0e5c7e98fe3008a156485c913100ca478a208cff51dd601442bb91d31e6e033c10b81990ed61dbc39582bd0821474e7fa85771dd601447dd91d323ca479c7f183a71fa600d48f6c07123d71c548f4c7f1237a3de28f3d1571ef147960ca8fbb1ef20aec1518b06a3a73bac1c6839d072e3f4c7f180450ab242e48e9806323c711fc7c751e18ab23f4a8efc57700a2033c8eec21723b701bc83e819896572c5c3708b2aa3b33bac0698619079210aa8ebc3fb1e6d42ce85987149f133e247fb51d59fc6160c2da51d39dd644c48368fd3073a3fb28e8c3a706e5473e2c881b2a39b15d4828c053005e035482851b19dd60e341cb83932361472e0fa91b6a39318ac1ca859ea38f035c1e490d50c5645f28e2c7d1085543ae1e0908721d63d3a8b7d16f1f35470e3578ff2a38300e40ef8f24a37f00fc1428176a37b016c151871ca37715940c851b984ea0cdc15c507784a241dc2d151b78ab6063a8a6d0570ff2167a222c445229946d63db870d02ed46ce3159171a2e2167a8d3c62b0c26469c7f651b19fda3f4c2ac88109eff16142ad9137036606447bf818ea35f159c0c851ad85ca080a008c725002146ae2b3818ea35307d40c751a787f23fd28d2d03b0ec1468e35785a0a3430f7c21f50718ae241c28cfc38d074a0ea47e98fed0c2244121f9c38d07423e3c7f943ed87da12cc1f9519d8afa017c10690caa13f151484f90d4a33744ec1de84af08113ff61148ffca23b447486a411181ea04428ccc6530a79465e316842aa32b0f042f5519386620d1a3dfc03b07921efa3e6c7770f391efe21587cf0f9a40c479c87bea323143c8c54f6f80b242241078f6e8ffb1a143ef87fca31f075c29e40fb81f600aa8c6c4bd098a102a8c5c20f0bfd438e2b7854521c5462627f813ea30f43541e4917ca30b0f0c3d05183a04a166a81ec54b00ee00ec0f1808d207a3d3a8c0c57f0aaa16ca8bfc3c71e4545f62d2842aa2f70ef41f451798c4210aa8bbc4e3088d45d602d882a9f0315147c05071a21a18ac8385173821a1c02232d0870c2211928b8c7f722df) (ReplayFast.packedGroup 6 0x3bac7dd8f37009a1c543f8882b1ef1278e1628fed23423e9c7a68eeb00623cdc20887170e2a415c3f889e304123d52208ceeb009a03cc2088071018e3c4c8358ff49eab0d847cd8eeb1e6e01340798f55033146867a68eeb06c23e6c0188f37009a03cc066806b0e2a1fc48818f558afa3fd2162ceeb1e9a00c41b08f9b1f763cdc02680cf00d61c543f882c51f4e082c7aa42c5858a3fcc7758f4d00620d847cd8fbb1e6e0134067806b0e2a1fc438b905713c608247aac19705463de24f1c26f04da06fc0ec8f251f210b167758f4d00620d847cd8fbb1e6e0134067806b057a1ffc38a87f10e2e415c2b887911eaa0e84885871d1f223e9c2d0820904de09b416182c502f6278a8cfcda51e9d43661d791a09eaf159c7ab4f5586c23e6c77580311e6e013406687352219117615e806a87cb1544145806b0eba05da1b0c3e51fe63cdc1b08fa701e6162c7aa8fd31f7611747c883b30d9511768f0845c9eab0f947f98eeb1e6e0d847d380cd009a3d547fb8fbb1dd600d407984110e2e415c8368f910ab61b2c0dd919e9eab0f947f98f3706c23e9c079858b1f763d540dd8f9108ba0f947f98f5503763e448f08fba9eab03cc2c585571eaa127c2da4f8983760642239c6b70b6111767758033019a0134035871720ae41b47fb85570e36343c38a8f3902ee14342a98fd308ba16c434d912888bb3bac02683a7071a117222cc459237e3e4222cc53f0ace15947c48fd287cb03cc86c8fe307f243647f184731dd63cdc02683611f4e03341f28fd3006a01bc15e87ff1fda18ac22c85a29cfb13bc22087dc88d31f6c23444598d5e3eea1f2c0f321b23f8c03284731dd63cdc1b08fa7019a39f473d91a7074a3fe450383f907fe119407883e508b2480e0228370a403033484751ff819a476286cceeb073215bc79b804d06c23e9c06690d900ea3baa239c0f308e63baa8fec547238147ee2b3804706ed47861428f4ca1230e642b79090a2e715bc1cc80332147151c1fa505180da1c5c38a8f391ed6421c79680b30a3a45ca1b0c0f30446162c1b08ff3037a4144851919f893e3d52851d0a301e54146079858b044606f485185b487af3bac1c6839323c216d21b0c0f31e6e3bac1b083d707420e647f68ff587f23f8a1ebceeb009a40bc78983d71f2200cc03843d79dd606e40fa8043031e159c7c38fd286c303cc111858b1dd63cdc02687151e720f5c7c881b906c111ce1d083f91fd90f5e38b90571f761e447a64361836601947f183991e5503ce1b08ff31fea0f5c8288f910a8e15ac7be83d701e63c4c77587ff057a002c77580f31e260f5c3ff82bd205e3cdc3fb8ff506c23fcc8288f910a8e0fdc2398feca323151c2b58613229a4702817c02f009a40ba828cff506c23fcc30791fb057a1ffc1eb80f31e263fd41b08ff30ad63bac882859f23223f4c29f85431fda011c7fb905108b63f8c8cf90b8a3f70f5c0798f131dd647ec005c00b00e947ee1eb8eeb01e63c4c01783611fe63fd403780d5018e3fb479b860f08e61fdc8c851d788b642e28c8c3d71fea0d847f9856b0b3e441429f85431fa63fdc1d790f188b63d5e02390b888e73ce41eb8ff506c23fcc2b583fb08bb421c7f143f7805e15ac06a861107eb3be403743dba04a3d3a1ebc3611fe63de41eb8f910a8e0fd21ebceeb071a0d847f983a11fda0e647f1839f1fa639f473d85672036011c1eb83db2172115c1fb84c687eb03cc78983611fe63bac1d08fed07323f8c22e802f009e01ac77583611fe60e7c7e983991fc60e847f6838d01e63c4c0178e7d1cf61c5c38a90570fe205dc2398f5721e20fd423250f187b611641b785631e9a0a2c7fb447386c23fcc7fa806500c611ca7abceeb06c23fcc1cc8fe307423fb41c68ff51ff20fec239cf9b23f23cda232c4731ead117677580c723ad03ce1b08ff31dd603cc1c683a107320e7c7f68fe31fa601141ef91f720360dc429f85631f2211247fb80331e9a3de414580f5020f041c0bb40f39dd611741b08ff301e63e442a390f11fea15ac775846500e144261e08f4e88cb0af43ff8f7c81e743c477580f31e6e013403880f31e6e3fd41b08ff30ad61c5415e9109101a1ffc7d386132322167a079c0df008611947f1835302c6018c03d802b01e63d348788eeb07f610048fd8fa703ea0274855812309d60fa4839827d1ef2013c038810520761c6a8fdcff506c23fcc1fd8fed0c2215ac77580d9140e47cc8cf51099dd6013402183611fe63fd438a82bd0fe21ffc8848f9b23f3085c88551f7874647ba8fac59f23e71ffc15e8074a2133fd41b08ff30ad607d40dc818f0a7e15947dd85a10d5a3fda878d1a51dd5119677591a521e23baa1f9c56b08c90d8677583611f4e0fcc06c8fed01a63c4c7bf8fd3006a44241fd8fe320d643c67fa857500a643c28f8c5531e9e3c941e081d9013947b684e875a9eff15641d891ee87e744241b08fa71fea3bac73e8e7b07e63f8c02991ed20d60e4c7898fd3005e3d348f887170e2a415c3f882271f3601847bf8f9103be05c41428fbaa3e33bac789802f00d547b67fa83f31fc60d847d391ed233a3e6a8f6d1ed1fa63fd41f98fe30aea3bac8848e7d1cf601847bf8f910066423a7bfc0471efd47be0228810a3db3fd41f98fe30aea3bac8ecc035211d0fce77583f308bb013c7bc43f386c2)) (q (ReplayFast.packedGroup 6 0x14c037521f896e13141a883f1243e486a8a6d14d035d487e0f0862311fd48760298f78a437149c1a983512436078c47a83cd1b36063c0dd8e230c3e23fa90dcceb19de33742a5818f0376326467b8035073e014c30f856f218e167a472c11f02422394470802aa433078466e52178242047c8328ceb0ad6059490a802b06a633bc1c8914919314856090811f20ca33ac0168c99073e167c3ff82bd055701c41bd805319aa0fec677426f839a07bc1378773107a1dec36982ab0435027e2738317013d484e044812ca423067c0e3520f89e2045c268879ea41b0d441aa83e88ccf1964333853ca41714b4290867083e3134490441ed83e20b4c0f65209860a020c0965207877a0fc27e3cfc71db20e4c7ea5205871e0e7475c51e786361b228cfc4ed233d478617d823b23c108d62b28192846308d41728230a3c307340f751d7833e0aea39ec19f0e7a08ba8eac6490519470e1889032827b13e41978683027946f613f879aa34f15840c750e78a5a439a3f7c63b06ad04f608786d30fde04f23c0c781043946962b0818c8f031d5c3c051a1839a08fc0f744d98baa1364362519f863640ca8b7c65f0d91459e0ca8675057544fe0bd8294a1e316142d850d98abe42e2835c4e30d91403e27b810f0cfe403a7fec195055d3fde3c787529feb162c0d847d98e9a1f627f9c1fd0ac206427f6c17b052d3f8e2c3868e9f7719f43418c8a9f4f0bac0ff44a989520f4a7cdc7d7089d3dee0448f7a9f231a0c08782b09ef70d6c7c88f7b07a13e4617f84d30112040c0974f7b8f961d227bac56503193d4e0cf822c9d5b156c0c64665810e02ac11e813b0cca1cc43aa4e9f9ea63ab402f805d1d3d3ab67a98ead00b63a8a7a9c04f00a2014c7a94f4d80e23dd41bf4f138aa64702775c559227d0f5e836828720990dee026837a821346fc3ae807481e73bac8d283d701e604242028fe31dd60ff47f683971e263dea1ebc0f3021210147f18eeb07fa3fb41cb8f131e9a0f5c38b871520ae3ce43b290871f3614340dd8f911f7600cc8f081769ef701bc7bd80d91f4d3f4e2be81989ef73d3408490551f363c4c0798eeb080a43bc7f14f79a382034c83d4f558a1a0662789c0f302123c4c7754f4d821203cc7758f4d1e27014c7894f4d821203cc7898eeb234a3bac7f983990ade4752595c54700661c5c38a90570fe206bc0bb910b05fe0734192479d8066034c83d91fc8017002c03843258ae2014488583250e390f5e08480f3080a0f5a192c273064a08743bf879c905715c42a3862b0b3d0f5e1eb8eeb16563e4401980f3021210447cd805121da20ac7f14f378842467a415c82b07af04240798eeb080a3f8c1cc8ff301e615fc1eb4b2b821203cc7758b2b071a10147f183991fe615fc2ad85b4965703cc0848b2b1e2710147f14b2b9dd63d3401880f3021210447cd805121dd214e2269166905703cc084841122dd11662b383af23dd10460308ffc86c30a8c16442d180ee065c05882c582161c0210ac547006615c402687170e2a415c3f881af02ee1fd4885871d04e60bfc108821504df1e6c3b981ee849f0fe41f7410986c23e6c7758f37009a3d340188fbb0212031412741099e6e3bac02683611f363d340188fbb02123fb4067824f80d63de4088c715036a1fc438b815d237a0a8c07a851b032e3dec0884109849e09bc7a68eeb1f7600c479b804d23423e9c16280c71e26042403884111fe60e7c7fa42c5a3423e9c7a6824f04de0cf47758fbb06c23e6c018815d1e6e013403587150e36343c0848f1300ee0b147c882d11fa60d248f386fa85a3159c0239073031e09f40df82d11fe61ab47fb83af23ad0b1638d8d0f0e2e415c775803101e60a143c8817705a23fcc2a9869b0afe19cc7e941098e2e415c775803102123e44142879102ee3fcc2a98f7f1fa5042638b88211dd600c402182c51fa6159c1ef9073002a0ddc13e812308920422162c71720ae40c47758031058a14fc2ad8459073e3fca162c0430e36343c19e8193031e09f40df91c305a1093e137833d1e9a3bac7dd83611f3600c40ae8f37009a07641278fed23423e9c13182c500d626fc42987170e2a1c6c39190571a1e278c7c881f51e2601dc0aa808b0df626f407e86f305a10b160ec833d1dd600c40638f1303ea3e4414289e30ec21d8c68782bd05a210448e1424f83b209bc19e8f4d1dd60d847cd80311e6e0134067806b0e321e1c1628fa70416093a162cf4d1dd600c47dd81d91e6e0134067806b0e2e415c415426f9e9a3bac7dd83611f3600c479b804d058a14341378fed019e01ac38b871520ae1fc488181991f4e082413681d9105720ac4f18f9090573bac7a6803106c23e6c79b804d019e01ac38a8f390e2e1c8c0ec81f51e2601dc04683c107923f4c80d838d0eca0e947f1426f858a14347a68eeb1f760d847cd80311e6e01348d08fa7105601c441b871704121c8c82b826f04da07644f18f91037e07d47f98f130a8a01dc0638fd3011a0f041d7901a93c70a140b8482ba3423e9c7a682c50a7e3bac7dd80311e6e03cc1c6882b1fe615fc20885b50e2e1c540df90570fe23e447aa828504122caa415c38d0a7e15142a385431fa63e448788ff6858b3d3477580311e6e01341628fed13c63fcc415806b00e2031c1cf8f131feb3f4c28590d890570d847cd89e31fe6) (q (ReplayFast.packedGroup 6 0x4864090811d02ea1d7c40387870bb6222c1e58b5b197a18c464d4b5b8bfa093c405881d0b7a4864306854d02ea1d7c40387870bb2034c36d8254922f0af4035804f1b0118c607380c28bfb0b7c1788203049e202c40e9219096e12f426284c1103600b466e8c990a9a3c943ad87f10bfa337c02882268bfb16f43068cdd0a9a00b4792875f100e176c82b87f90ec60af43ad81b502b6006400d82df05da245c67b858519ce17f4675922b06922d6c37e86310a7a155c6818297050e2da25adc57519de0fec474c37b19a917f66738cdd02b6006400d82df05da156466b82950a7a0a1431888e916a617f437e49178ad6167c1c6839919de3fe48208cd719b61184150804f22b1222e10780c904a1207690c8dab19fe00b40ba875f0ec61c9415e8cc901a6216472b83cb1039216626284bd096e13041bd806b20b6014c1fd8e42903b0234003806a9017093c16f82f10406131408f811b096e048483283f1101638ac67f8cc91ac20f340f180d3147e2724571818116ca040c5bf8151092e2dc45c382c71c1d202e25b84c50242047c83283f1049e0b7c17882030b7a1834405881d19d632642a5885919be06cc2b485910b0a33bc67b839300a648541f98cf2903b078c3068ae690171834090811f20ca00b40c0888b03c6202c65a80d3122e36dc106857700a2094440e8198922f048408f90650376388c2b588e50f2a23d63f9800a91cb0b9c176838d0732386c44dd0411ff2224623a82b89017078c08d83cd0a961f9c5ad8a3f16ca202c10687b51e9e0d940818d41193e06ec1cf8d58911718342de8121023e41940168ceb1932152c42c8cdf037633dc1cf856b242a1e5467987f9206245fa42cc20d0aee014440ac8150331093e16f82f10406131408f82e7096e048412788f502c605ac832922d113600ac1f888591116078c90d8cff19be08bc306820d1249222e1a984b7098a0fc4178811b05ce33ec7398e271c7e222c1178dc7041a245c0448890911715d401d81bb198a398c069839300a601bc30987f32209216616f82f1040623d4090811f02c600ac25b84c520ca0fc444d824f02360b9c479888b228e33ec7398e27010a0f2442c8e53243a23940738232a43b083c0738d2ea28f0b7c1788203096e1314090811f11ea41941f881630056226c0b5824f05ce486c1179147244123d612782df05e2080c08f82e7024223d4914921911e648c4119822f02ca00ac1a8921d245648cc67f860d11fd48ce08d888b010a039c42c521d99f648746d45231a432047c09088e52442451c7398da9041a371c0b2921d0055451e47288f3098a047c25e812107960f3491992311cae10241068353228e36fa919c4c5023e12f4090921f02ca00ac1a98412a463047c090811d018610e4919802b0a5223f41b99230a4670d4447f92318c1a38aa910c8e5023e048467d8cff0c1a083466f816511fe00aa90cd221243233ea914c8f5049e0b7c1788203098a047c17384b702420fbc1f8835100560594117909d243e2394910923319f548860ef81e31b51487e90f820f0416372a90fc4c5097a12dc2608d13041a416a84ec121023a427247ac24f05be0bc410184c5023e0b9c25b8121023a37ac6718def1b2a23d40f383ef07e20d440158165045e36c447282171a2e427621a80c2849f0b7c1788203098a047c25b8121213a37ac671889b1b2a079c47a83ef07e20d4401581650a5236c4457824f02ea377c3ad857d00be1fc40cc811d114a0ff421a8d170156215247acd9503ce047c09088f307960f346f18ddb06a200ac0b2852906e60ec40e188ae9137338c6f582df05e2080c262811f023612dc090816320ca00ac1f88ddb06a60f342a5803b1bbe23d444d808321763d3c3db8cad0e3e488285dc3931959427616f82f10406131408f82e7096e048490f9229213a08b4918816320ca00ac1f88353246a337c66a8ceb19de015c85d8393193148d60f1923511c948c617382df05e2080c90f909d045a48a4262811f096e048491981e324622394015835107e248d647983cd1b6e082c68f523399be335466e820b03c22392918c2df05e2080c91481e30c4623f2916c11f024248b284ed22905be0bc4101921f098a12dc1fe83ef080a0ff408f81212462078c479922b07960d448328dbf1c6e00ac039857d00be14a40ba83730eb60e3484e523187fa047c0908cf30c4a48c466e81e111e648ac1a888fd005548c61fe811f0242058c832802b245625ca917d07d00dd48b60c781630a4e00aa479c11f024223cc47a802aa45748ac1e583c719d548ae67983cd1c3d48a616f82f10406487c08f812119f6371c914802b02c614a46d481df115e48ac713824f1c7e15f467d81631b52077c08d8889007214a491688f306e602141c6908f198948b667d81631b52077c26284b707de10d41fe8855019234ba127c4c5096e48b41278372a45b0e9c0e1522b85be0bc41018dc702c636a467d81df098a12dc1ac8f1307e21d6c47987f10792394c91583f91c7d48ae2be805f245548a616f82f10406487c9148cfaa457440c1fe8d2ea453371c1a98e3f0afa0d44713803b198a034c913c393211d487e08f812102ca00ac1a883530a4e487c67d8e271c7e00ec90e8da9031e06ec6628e6301a648961cf92238ade423a90ec3511c4e154c01d83531c7e33141c9921ca443) (ReplayFast.packedGroup 6 0x28fc5bf8103052a2d92165c07701920232006c2df05e2080c127800d059632640f1802d098a12dc1b283ef197a18941e580d7139203c41dd8631196a15342218b79080a1ac465c875f072a201c66085df0e0a116c3618ccc888715341d983a5198232e42b791c920b205d21ddc1e30796035c312854b07760e3441243bb96f210141c78cb886cb0b2c16f82f10406093c0068c9903c600b42628115023612dc08e841508e60d641a4854b079a0fc44788a3f152e142c1fe8b83193613cc268850300ee03243f4808d0e421c941fc87b119720d9447486fb08861e842df83ba88e7093c00682cb193200b4318815b0d620fe465c834b11d20ff464d807708e523a602c83fd19351ac62a691c088e7327c3ad86fb01ea328a1fac55708e50b2e00682cb07ea33bc127802d023e04841fc8cf30c4a0364358906519d648ac2a5839d104b45f47a746b185960fd4677800d049e00b466e854d0d621d8c15e840511d10fd6165800d049e00b416f82f1040612dc77c8cd5019a0fd467b857f104a0e4c67580471eb2486435b86cf170e340a412c02d019a0fd467b805300de1c5c38a903120ae1fc482f88250376337c2be9102a0bf33742a686b0904b00b408f812120ca33ac66b854b1e9e214c91588251a053be6016845d07ea33dc1fe8cf3072e014c037908f0e2e14342be905719be10440dd86b1a4323c9466e445d81b20ff467942cb801a093c01680d305961ac482f845d07ea0ff469543f580a6187c2a083990ade0fd222ec05301a600b477c90771c46011c6d3817508ba1d8a83bc0d307261d9a77cc61f0a820e642b78ef9205d417e01683f91c76417c38b83fd06f6348a82fc541098a047c25e84b709820484818905702ea367c8328e1b0dd70f341cf8f4e8d630b2c006824f005a1ac437583cb2456393c71b804700e62e668fe8763057a10141bd8d268dd71ac426284b707de0b2c06981e3001a093c16f82f10406272407886eb03c640f45bc8b99080a0eda81ec3a1080a38ea5ccc047005a10146ce8e3b171347f4401c763057a002a358c4c5096e0fbc16580d303c6093c16f82f104061ac440186251709200e0298379023e0484727861f22e60e640398b7920ca0eda358c05301a60f2c9158e4f008e187c8b980728597034c006824f005a0b2c2a691c10ec60af43588b890a9a47043b182bd0ebe1c9406981e3005a01ac003804d011a0f2c40146b18596003412783f90a9a47043b182bd01a600b43588b8980a601aa5c3c6230d862e62358c2df03c60bc410182e7068e1ac46ff48039a4e1bae2028e368d63188c2fec33f16e90b2e006857f01a6078c127802d05be0bc410184c5023e12dc09082cb0bfa0704832855b03020fc440186eb079a48ac6fd8db700a201ac38a87f10f7238cc3588b6d876a16c2375c2df096e40cc3754813823628fc081849516fd1bae08d8a3f16ca2e24409810316fe124435b8b830dd62e1a409cb6505ce0bb46a486b7170e19b41618637056e2db2401c4b7098a0fc416f811b09821b3c22f880316ca28fc5c48b7f0c92040c6b24803879a37ec7178d4d05122da42e78b6a8fcf3d3c339d07900dd17f60f182df05e2080c2fe42cb83c60b7c1788203059617f63118ae6859700342bf80d303c6093c016801900360bb426081bb0fce34442fe82cb00ee200c38b8723011a0f346cd90c10ce51f9e06991470e320ff420287d100e6367431283cb072e10aa165c7e7001a15fc06981e3049e00b468885fd00ee200c38b8723011a0f346cd8673059618048244803805a0dea165c69b05420b2c8a347e78fce06ec6cc47e7801a034c08f81210822366483286cb071a346c6fd8767879a40f22fec2df05e2080c26284b707de03c403983cb139100362fe8209049e00b400687670fce18c40f0854d1e4a1d6c4068cc9041216f430685ff0aea0bc41738c991972035c8228cbc8fcf0bc4104876705ce33242de860d1932035c3f38cbd10064114406905f19711d9e664876719311e2682b87848ecf18340f182510f0a12e482b87e702ea18c665a8047194d003617882e70bfa08cc104824f005a003490c86310a9a3c943ad875f101a1e1c3b3862304a11d9e17882e7041203640698cf319fe41142de860d0bfe15d4677400d85e20b9c2fe822f0466082412782df0406131408f84b7024241941f8800d01b2034c6798cff101641142de860d19de15d402985ff210e1f04409400d8242047c8328209005a00343c4860d20ee1d9c405cceb0726202a83bc60d0242047c832806f0e2e1c5438c90311e721e1c12881e319d6335c2a588531e9e340c915921719ee06ec2c28825876a430a3c4c20919fe38ac0f183cd15c606040cf81bb16ca2db47078e670586187c1cf9076801b048408f9065000e1e2403a87170e46003467f88251c550036027860d0b7a336c6bc81e3079a00323c4c053000e202c3c48e2b1c860e7440ec3fb1cad202e6758cef073a0fec67947898c1a078c128878509721c8c3f3808d1c360fec9154631805a131425e84b70982486466e8dab01a6183412887850f121c8c15e806b000e014c0468d9f07960fec03945fd901618c42fe8ca701a6093c40e860d243236648a38719242b1e1c19f8254a28f034c016806b009e35b25b8cd9b072636725adc7f300dd18c62a685fd049e202c40e860d0b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x415c1b18f4f23fa11241e08ca702c615842f785eb0d9241dc35985871e2a18dc338901511ad41de66886a320bf0ff48718059193522f664c8175023e04848328ca723fa464482b8cc90ff222f43578cb0917b048408f9065194e151c2d190af11793be61fc8e1a9a771ffc15e82aa970f0f748964b6b805e002a155c2ab16d52db66838daf0f3a4644029804d1d06392c2028d3a96d701d400580d919e528fe51f858b0b0e374a51fce830b1e372a45eccb90c560fe465e46318b8242020f2cddb1bc607762af81e482eb05d46f381dd152e22f40168ce3001a28fc1c68cad073e0e841cc8ddb1bc6377c02383dd1b2a0dbc5b581770ec60af43184a3f82ea379c0ee802d19c632b40058a3f1bad2a5e2a285471bb6011c6ca4a3f857a1ffc38b9057206228fc6ed854521aa378c8d1856b0ade37bc1fc8dde947f011c6ca87911a8922f60ee800d0abe158402441dd83ba05d40068121023e22f451f802a917b00340ee894b1bb605d46f38ce305e20b7c0b181fd117a0e7c65648bd82c6059408d81c3117a22bc44380830112214421e88c4947f379c4a58ddb06a6377c2a28ce3007632b46eb86af106525d608f81210a72429a4a5c55f075e07961ee837283bb05d46f38ce3001a0bc408f811505be04846f1894b0056058c0b285290a6e07f46ca8db10072151c2b88975147e2a5c2cf87f90fee1ffc82b87f1057a3c940bb81e503ba2dac86c83a5195a377c8e6902f06492dae22d8d45051637ca54bc3a1195928fe0ba8de70c4e378a4bac4c5096e23a24a5cde302ea379c67184c5096e0d441a98ddb07d60e6c1e486b1876e259a0bac00d098a047c25b812102ea1ac40158351147e378c1f58ce306a2376c1e485350aaa0b7c17384b70bd625cc36486b712ea1bd41a3894a947f048408f81750d6200ac30a800d06a6377c1a88ddb0a6a155417882df05ce12dc17683b510260fd435a86c91bee375c2f681fd0d9642ec6d882b713930a9449b46b182ea1854006855505e20b7c25b81630a6e07f435883b50bda23c61fa86c88d630b7c178816303fa14dc0ba800d0aaa338c26284b71bc61ac4474c3eb0bdd1ac60b18d9500720b7c08d82ed0766351485c845b1be60a74145889311ce020c0b28db10d6232b2412c65d0d91185608f812122a50eee2aa82ed09820eec6f785c1217e46021ddc6150f7d093e3db871f001505d61278ddb005a338c17882e7077615a42bf85850b0608bc6ef8cad02ea489a401c38d075a0ed46ef91cd1bc50eee1278ddb005a00342aa8ce3023635141dd85c10e120e341d683b51bbe378c7948cad0092014c06a83c90bde01bc0c3817d0e2e2bf451b903102060d7a1ddcd45049e376c016800d0aaa338c6f78803195a1c844098de301aa0e748e68ddf075a16dc1dd81bb1b61204e2aa8b6c8e431c846f748038092093e00685550766093c3848def0b621c8635a86d11bed1c2600c801b0aaa0bb426086cf8b8216c486085b48d630eec6ef857d072e423a2dfc3b305be12dc1ee83f50d92148a1ddc0511f1e3c9c6b984611bee03d42a682ad22a2044a127cd45195a16142c185811b621c246ef41758242047406280c70186345a006c24f001a37ac67183bb1bb6011c6ca81e7195a00b40ba875f0ec61c9415e86b11bce16fc6f183cb01aa0e84046800700dd16fe6f38d9502ea1d8c15e8cad0c62377c1cc85be8d63011c6ca8deb19c605d43b182bd1a8a32b401682df05e2080c36786310d62377c2c285811b621c266fb87091ae51b3e1d98ce31bd636540f38d4505be0bc410184c5096e0bb41f78de30e0a0f2c22d8df3053a0a2c5b246b1876636546f581e71a8a0b7c25b82ed07ea1b3c6f9829d05161b0c5b5463187f635cc68b80c70a9916fe4018174877700346718deb049e0b7c1788203098a12dc1ac854b079a0fc41dd81e71b2a32b401685bf0c623d3c3db871f195a00b4005463185e20b9c176839f07260e746f38ddf1bc63ab41fc8f2707f606ec8228def1bee0afc68b8dd71b62085c1528ba68b7f32b416f82ed030218c41cf83931bce377c2c185bf053118c613e8d45195a00b47a787b30f6e40ec38f86310106041407a8d728c6301b4239c04f1ae50eee25b84c506b20fc40068ce31bd60f3412782df05e2080c1dd8cad08e62d940c08ae28b7f0e3486144739a8a046c51f881302062de45bf839f072612046f38f8f1bbd0eee1ac8049049d003600683bb1989110e052918c8777003416f82f10406093c1dd8e2719f600b406984731cc60e7c2df92251c7e101473986130ad6447422145bf801a0b7c1788203049e0eec713802d19f611cc731839f01a634bc81787170e2a0af481887f10ffe43548868e531b8e444c73985bf07f2423c71f45bf8ada15bc73d8e3f08ea0ea47fc44739c4e034c2398393073a38fc72983f907f639cc6978d8700ee083c02690b30a9911ce71384731b52156c6ae85bf0e2e1c5438d90310fe23ce468788531cee18c43588e3f0eca371c0dd8585031a44dc13e8e0b05930a8419f82c88d63156c2c186b7075a3c9c2db80f30376371c3dc8e0a8c63013c6c345bf81a616fa239cf130ec60af4005837b07260e7423943bb99f600b402392191b5233146ae80d3077616fe6c3854d809e01aa239cd2f1c7e110e1fd8e5287771c5c82b89e31c150d9616f811b05da) (ReplayFast.packedGroup 6 0xb7c17382ed098206cc1c98e3b0afe16d42d886cb0d6a43046dd8dff056e0d1c0458e4a83670e340b182df05ce0bb42608e230afe16d42d886cb0d6a43046db8dfb056e0d1c719808b854a0cfc49a400b801a0bc408f82df0242002c04581b30e4a41940fe889a8e4b0fe432b839f07323be232bccb9072232d20d9c00d01161704005838d02ea0bc408f82df05da1304090824f06a2157c83281fd036632646538cbd03be00e48fe839501ae1d7c65c87250b1210148808c9b01e211d41658855078214f41b785f30cae18f20d9c121023e002c1279065011605d41d0839919e643340398b991c6d022e005811f0242022c0d99065049f093c1cf83a11c3d093e65e839b196906ce045800b071a05d40d98c991992329c65e86130ad6077c2a391fd072a035c3af905719721e1c3fc82510b3a08346548ff908ea1a8c66841b3874245cc67990cd00e647f448b87628117002c1c68175001a0bc416f81b303fa093c1cf8399011633746758cef0066157c1ee836f07f6335c22d907719aa340c02683e4811700bc069845d011636ac8fe8763057a21623c4c28b15b9022e1fd808b0c26366c3c48d1e8117184c1fd82df05da157c1ee836f08b60a740458d3f1a161e260ef91fd0f12222a045c61305e20b9c1fd823301a600bc08d808b03be344403b804d041e294c0448b9d0302022407e8913122a1c02045c61301a600bc424872320ae47f46888077009a083c04588df11c62d4c07e87009093034c01787170f0a15344458d0c88bb034c01784c5097a12dc2608d9f23fa1d8c15e854d1af9093e0d9800b071a05d40068c991992329c309856b03be151c8fe875f20ae1e1c3fc888b0b3a326c1fd8cb9072232d42af83dd06de116c3548ccc8367002c0ba82f1023e0b9c0909065036632646648cb50c260e4465c83fb193608cc064820f0242047c0b183530056046c57b89dd14a605f45b08089086a2f220d9c121023e41940ba82f105ce0e7c1cc8ceb1c56386c069856b07f608cc68f8077009a45844728db683031c5c035400b82ea22f4005824f030200bc06981b31092488c22e4849836622f40ba800b049e0604090811f20ca0bc417383fb208a2dac38a82bd0fe206d43ff83a911ea34cc02687f51b9616447fc8461109123d630991131782083c68f48499a6635846c587f501ea372c08982a120911c9e026804f1a1911760178121023e41947218e1b11ea444a0d9c8bd02ea002c127818101a600bc090811f20ca00342b081630b82117477c83490a8a0ff41fc8d2300ee013481787170e2a40c439187f11ed60d8c7a787f5016a0f046dd82090bde162c0d981d902fa05ec045802b1aa203fc08188490e01117645e81750016093c0c080d322a50606090811f20ca05d4675818108ba33fa0c0c121023e419467580350a8a05d4309856b222606043fb8cef1e72452222ec03508b9093e0058175117a093c309872719ba33fc019845d87f233bc22e9222946b33ac44dc55f170d117622e90768e4f05d41278613001622f401780d3238e05d426284bd096e13041fc889b1b561e7402680e720b5093e0058175117a0034127802f01a61c9c51a82df05e207f408d83f90752226c5328b7d011210d462a47278ade014c8a3806f057a1ffc2cf91050a7e150c6cd8dad075e0f74216c45b06dd093e66e854700660604677856f00a61c9a0c0c17507f233fc2b58d3b0b3d002e0ba88bd001a04548b9800b19e618ac8be919106f233742a3803305561c5c38c82bd20621f443ff859f0ad615b467f8b6d08ea44041d2840519d610b421580f106c6132c1e18e7d1431002e0ba88bd00160604314824e8303131425b8121023e002c83283eb001a15840b188bd02ea45cc1a9802b030217042f7817d0c52429c4df418182ea22f48b9800b171218ac090811f02c60d4c01584c5096e41941f5800d230e38ac8e0856b0a12167c34d85431c5e06044df815302a22d1c37b8b1c830315840c0817d0bde14cc2958671092a12041c54b898242047c8328e571c3e184c8c3400b82ea22f45c48175117a45cc8a98a3505be0bc40fe859500e618ac90b8dab0ad644746cd83a50015485e0ba80730c5622f48b99153146a2dac38b903121aa366c1d290a7140d471e9118a35898a12f425b84c11b3e1e7445fc04f1af9093e0179173023e0484832824f1177488c70d424f805e093c71b856f00a62d6a127c02f049e4352005c02f0236002c69f8d6d03921c5402780f5117e22ec5708a3501021bea8e0c02f11e9461e01788f52226461c72b4b89805e2e228d1cf150be146468be8353023e04840b1856120ca00ac675802d19ae0aac38b82bd20621ffc4299113220a340c67f856d0ae217046838cdf0c6e42028bec11f024233bc8a8856f00a64194675803516b72d6c882517381b2034c6795153805e488a8a8ccdd19de451e029917291370fec1d4817505e20b9c176823320ee275444d921ea0ef03340698cd4917b451c83b8cc902ea184c45e8cb5193245448e38cbca2a30ea41fd8cc905e20b9c64d8233041e2f028a3c17520ee332464c8cb92166326c85d90e385be046c173811d01ce142c85fc34702b142ee26284bd081142ce03b80c91edd429e20280f0a0ef00342e08c99117a32d401d854502ea0bc416f84b70c52471c65e83f9197215bc88287f92062)) (q (ReplayFast.packedGroup 6 0x393c67b8121023e0d4c1038165005600b42c8800d098a12dc00883eb1c460f241ea8da70f0a104407889ba8f0b17042b0908102ca0b7c17384b702fa17cc70383471e2a1b2419f8e6f0ca61a9461b43d5873a27147894011801a1704005804919ee048408f8353040e05940158591016605d417882df096e157c832908103fa369c0ad81df002217cc78a835305da130431e83d5074a0dba008cd59198245cc67b802d02360f041b6840501e234ac4e5899910ae013403b82cb01fe00423c1c6530c790afe027842b23d201b2024c207009206ec21691148093081c15f8121023e0d4c0b2804900550afe00682bf040d16fe820842d85ce0bb479382b8857f0e9c7fc85550b22122c2d84207816605d4178811f05ce048421689cf193232f465480d70b7e08bc664820d0aee186415f9065194e00e40ef82510f0a1e0c82b880d040e3c9215fcca9197a326426282e7096e0bb41f58cb507923c9c66882bf19460ab45d345bf8b7e0e34059842d0b060d4c53288df1e5116fe059842d0b060d4c262811f096e048456e85bf20ca0fac5c345bf801a10b456e85c10166155426282f105be12dc0fe85bf11d12b764e78ca9016632f464c842d02ea0bc408f82df05ce04841178cc9041a186456e9065074e07f465381df16b12b7665e8c99098a12dc1f58cb507922f224e7c175016645cc216858306a6131425b89cf19be014456e88df07d617f403787150fe2089c67f8b87875a29925b6c06f20fa089a56ec9cf016633cc1ce88df19d5273e4e78353085a160c46f838d005e05d40599173098a12dc1f58a6515ba2d4c6df839d1b6d2d4e0288735044d2b7672b839d1c552996006855505e2047c16f81210b8217bc2da81fd02fa058c01549cf82ea02cc8b9842d0b0600342aa8353098a0bc408f82df096e048446f83eb139e17042f785eb03fa058c015853d02fa46044fac6530d91273e0178583139e014403787170e2a40c43f882271c5635844298e7f075a0fd24e7cdbf1b9636dc30c83c923d601d24e2d0292261237e216811f024241942dfc58303823baa216c0b3001605d4178811f05be048467b8cc11c9e370c069842d1cce16fc711906503fa369c0e181df214e26ca2dfc42d1cce0144069802f07920e7403787170e2a40c43f88f4f0a1a1f9446f442d80a2034c017811f0242186410682270ed61dbc3c382bd04a201bc0ef839d1b4e419471142ab87f634aa059c17500160aac660842d01660fec67b8d2b00ee399c107804d01a600bc05a872b0e320dea216c00b055633040ba8cf70166003408f81211c7610b47338e3b0aea3304069802f244e388a216c55f20ca0f742df83af085916fe6ac8da700a6034c01783e51cd50aae2df80b3098a12f4155858308250aae2df82f101660b7c15581fd001a15544e289d29393337c6e58dbb2166344a4e2c163023e04841a983ab005605f42da48e59bfe0e4c6fd48bd91e217aa405c55505be12dc2da85b90a561adc36485ea8bfb00bc01a8cea8b7f048416f82f1055607f405982e7023a039c06188bd045d0aae00680b302ea16fc2fe880b01a641dc6758cff07f600d46778053072615d484387c30e3e0aaa405c0b3001a16fc2fe88e5086205d417882e7139208bc1198a6501ce0fec365843313ea202c5b881df139a271437c89ce93eb401c4fa49c985be0b9c1a389c894cb0b7c173834693a7131425e8412939323940ba84350493092448b89c5047e27f248bc23b0486273a124c9c104922772472c00d05be12dc29188e50d91092612489d2922b391c73f90891a6d244e2ba908e8e671c643c389130e6633fa489c7190f0e1c5c82b81df1e26094430b8e2a91eb339c6ff8dfb1b32014c2a98f7891cb0ed400685550bde14ac1fa45bf8aaa0f742f7852b0b7d17f60598cc9193200340ba82f105ce239429185fd195208bc2bb909d193601dc064805722c117f60ba80b3001a155464c88e50a4617b42958cc9086216d464c8175037617f2472ccc90aaa0bc417388e511ea08bc2aa88f51952083465882df05ce0d1c30b833f177123d616f82ed0b0a06ec2d98ead0cbe0a62472ccc90bfb329c0ef8cb105be0b9c1a386170bf921268018198816702cc424800d0b8215542f6857f11ca0e34478c2df096e23c2477c033005e3372472c00d0aaa44b4218800d0b8215542f688e302ca15fc0ba82df096e16c436485ed05be0b9c32983470a7a23bc4a3824912d5238e2bf888a90930034059889b001605d467b8cc11c4600bc06988491b4e3c4c2a98763057a21647bc902f00a6239242cc39311c5212666085c10ac2212442c8053009a239671d88df880a34aa42cc561225a0f0444d8e2300de1c5c8188f4f0a1a0fe48478e3a816700342e0800b02ea0bc416f81fd0ac2212442c88df016633da471c3f91c7502ce090811f20ca388c1fc8e3b0692034c017805300de1c547b58f390e2e0ff4695908f1e5a01dc059851d0e0204346c148df85be0bc40fe800d0b8215fc44588bd876a1b2a445c2f105ce18141fe822c90b305d4005800d0b820b7c17881fd0ac22124660857f0ac2058c2e082e705da130440983b50d6a16d43658cd119620adc86089c919512126090811f20ca058c16f82e705da13041c683f9036633042bf85b50b621b2c35a90c1195232c415b8347011633420d9c38d02c6) (q (ReplayFast.packedGroup 6 0x326403b80c900960bc408a82df0236047409a81fd194e056c0ef8039024e1054285812515ca26cc5188a87196a13cc26885031e261fa43ad84350df62b8c07c83c50f4104d61bc80a5098a12f420588df195a00dc1078cc904123fd409a8cc10b160de464c80c9024a32d432b8767198a05862e08604826b001c009802305e20b7c8db88bf0405049664c8cad000e004c17882df05da252c1d790f30406331464f8ccd03c646ac653829d0f1100de00380c91932237c65181250356049c0258135006d057e0ec8360826b328c1a58077009610e421a80b50e5204d40af870101ea327a0afc0390076329c80d8cb4826b0de428e815b211a329c80d86cb0cae330201bc34b00ee047464f80f5006e02d4394872b0e021ef428e884d10be043c1c0412786f2110a092c379014a131425e840b082a001c651834b193201dc064804b0a16327c07a8037227a045408d811d02be0584446891b114e049409384f30a0604d43cd87e891bf0de40528067000d22fe2e082e705da15548c090810d0e0ae23e7c5550b690d860ef91a7194d03263e783610192033464c43618f9e031400388bf193233548b9806300c233bc66f8cdb19ce1e943b6876f1a1e0af4673804b023604742858159067a335c1b08031051201c4681838d072643cc67548bf8f9e034c64d87cf01a6035c8718cbc90af0ff466447cf99c61f3c68b80c719591f3e65680d521c6378a346c33f128d14561a98408840f33dc0ef8da68093012467541b38d1a0ae20bac4c5097a12dc2608cef03be367a059cd2b0416370a046cd9304163442036ca01133a02244e3404983be366a008c2f105ce048408e80c3080a08ba005c3792175001e0598007197a004471b805306d205d48b98cf30016081c26284bd0812102c036911b1b7e0234024807280db02cc00880071c6e32f40ba800b040e0034178811f05be04841c6839302e2387c83281fc800f00340ba800b016600441038555098a0bc408f82df097a048400383c100da45cc1b48409081617045fa81fd20ca06cc04685150792386c3c2d11b1b6d1456677911b19bd0da608f812111de41942fe406d800e0f040ba800b01660044103800d098a0bc408f82df097a048464c83c9196a41940fe8784800f00340ba800b0166004410384c5023e12dc090806d193232e406b8369194e41941f58cb521762fd40ec862d000d02360dd8410800f0e3c01d842b0f7e1f3c003872301190da603680110166131425e840905be0bc40b581fd193205d40ef800d001602cc00882070aaa047c09085c10afe2fd42f68f29117e0d441b5836911bd0dae0e085b482e315541b5406d801a05d400580b30022081c2aa82f1023e0b7c090806d071a0e5c1ce8e1b20ca07f40b88e4306d717042bf88f10bd905c626284bd0bee1022036c175016645cc0058011040e01b46778053023e04840b88cdd20ca17f4675836580de1c5c81891431e9d05c6029800d0aaa05d417882df02d600cc0fe806f0e2e1c5438c90311e721f448ee8ceb057e33fc2e08bf50bda22fc3b28cde80db05d400580b30022081c00684c505e20b7c25b802f0a2a05ac1ea81fd00da0fac70d8bf5239a38aa036c0b300da05d428a82df05e205ac0fe9173002205c44798b7906d60d9442b8d5082e30d4416f82f102d607f40ba811f024205c446fc02b0c5a23f20b8c2df05e205ac0fe8175005e02cc8b9801102360da41b68a3d16f6215c6a8810300ea1d740b84857805e014c024451582ea02cc0058011040e003426282f105be12f425b84c10a2a07f46cf8053005e45cc2aa91cd00de36ac38a85c117ea3ce446f451580da00bc0ba80b322e6002c0088207098a047c25b812120ca0fac28a88e9037636ec028806f10ae1c62474c121023e058c08d8ae3164628dc463802b030e354457e8103092a2cba28ac0b302ea45cc837851490af1f448cb451580a602cc090811f20ca00bc0ba917300160044103806f0e2e40c442b81bb0a29215e26280b3096e0fac00889bb01e2131425e8765210e14342048f4f082236da28ac765210e45146db42bf8c3210aa036c06d0e2a3ce43f8871702ea077c0ec802f016600340058011040e155415f8515239a215c6d585c117ea237e2f68f29117e1d946c948bf86a215fc08f82df096e04840b2908100560da44fa85b090af0764262811f097a12dc090906507d61e165fa84088a2b40c40ef81d9098a047c08d84b70242367483283eb1c362fd41a48f4f1c8614541138dbb0376354451b80810f090afe00882be80db004403682bf80a622fa036c175005e02cc8b9806c840f131408f811b096e048467b8cc11c9e38ec0179173072e0d2c0298207057e077c6d3906507d60edc7118a6312ca02046ac91330f0b40c438080ff06bd0afe67b8cc11c9e38ec8b9820700a60e5c01784c5023e046c25b8121057e369c0b1906507d60edc7118a6316f2259c01581871ab22fbc081806d20f20d7a15fc053072e00bc024420780a60e5c017811f02420f2471190651b4e01268a18f78802302cc0058175040e0124660801119ee048408f90651b4e077c1a98165005635648b9802d1b06153438b905713c6381a008c175001602cc0248e4f0022399c30c8cc122e633dc090811f06a6081c0b2802b005a388c1ce83c9057e360a008c1750166002c0248cc122e6) (ReplayFast.packedGroup 6 0xe1c6d480331b0e3574088806a91d3047c090816500ca00aa3dfc3f7097a131420a840a874f0e1c6d48e270aa60e9c0628cc5073a35740848e0a874f105471383f71a5e0e1c6d480f919f60e9c0ec8cc5019e0e74026851b8aa6010483d8f2487ef0e1c6d480f919f61054090811d07ee37ac07083a703b21efc031851b0186389c1048225044201042a98e731b8e15dc66280511093212479247bf81f233ec1fb8deb01c210543df80611b8e38fc66283971b0e455c70547bf898a12f4090811d01860894204451b81f233ec0228351082a0fdc6f580e1074e047c090811d00c6030c0158615044a095c7398eeb1cc6184446a43f7870e03e467d841505e20b7c11c81ff01be0e9e262811b096e048400a8099008a0fa21c3c0f919f61054262811f096e04840b1804307ee371c3df838720ca00ac71383e906a6425471f80c5198a00d488d4387870e105426284bd081603e467d8043023604841d38deb01c207d404c43a7998a0fdc6e383871c7e1efc06c90fc870f012c3df83f71b8e03e467d8043082a131408d84b70242018c6628d2f1b0e033c1c38e2707d200d405081f51bd6082c03787150fe223a40cb43879b0e018c6978cc500961efc1fb8dc701f233ec20a82f105ce04741d3851b03ea37ac116820b15122bbc1c38af3021e452a1d3cd2f019e361c3df83f71b8e0e9c731857120fe382a1d3cd871a5e371c17882e705da0e9c0df8deb045a382c15a820b05462e923dfc3f71b8e1efc0258cc5072e38fc6c380631a5e357406780310a9a0444705481b853206423dfc0f919f6010c0b1811f0242419401583531c4e0e3c71f43f7882a131425e83f700c2251a28dc043098a046c25b8121014246ac1f443f781f233ec0218163082a131408f84bd024200ac1a9840b01f233ec0908043082a12dc262811f20ca0fa41eac0df212903e620a807d0a3634bc1ea83f701f2371c030800d03721efa1fbc3d5198a105426284b700fa0fbc1c6839d2036389a07cc3d5198a035428d8d2f082a131425b807d07de047c09083f71cc603e40069065037e3c7471340f980a2065403180f887ef331406a802f00a201bc38b903107aa105426284b700fa0fbc86a8e27203612548fd43d5998a00bc06a851b022a36a41ea8e630742151c40d8dc700a20fdc037879d1655206e28d8d2f00fa048408e8061001a088480b47bf8442018480687be87ab146c697807d07aa371c82a8061000d0f566d483d51c4e206c178807d05be08144b2481b8ab20d446628415098a12dc03e83ef097a0bb4260838d072e23cc1b987051c7e206c00980190b063c9c22d90bc92cb33140288559005e035428d8d2f082a131425b807d07de046c03787151e7225941b9806d002603940064965874e1d9471f43d5998a00bc06a851b1a5e0e741ea91311bd61edc82a871f1b8e23f6028806e8a3733140528415098a01f425e851b11fa001c4a3c065081523f60528415098a12f42078e0b0a3600bc065807700fa23cc47e81b9037a40bc6d48e630e2e415c3c88d5c91fb088c02686cf1c7e361c1a590508a37371c02680cb00ee01f446f8e7311e640bc83e851a91e7105426284b707de0e341cb83a1073a38fc7318e270ab247443828013220211fc895451b80ee01346e38d8702ba00bc817871711d21c7428d870101ea3572474c2a31c15237e10b8577216922fe0ae8f6b0fe206640cb80b10a36042c37d48a7874215c4851488d8416275a42fc4f90275215e1cb903c8b4b16947a7484d8a82167a3dfc4c5097a1b3c2044789849e2d6c70f47678cde2c6a39ccde31cae089c6df47299bce0e646ef46cf80ca473a221c7a906810f161e28443018e032c65e44439932033c67943c59936335406a8d2686c3046c08e815884a7131425e840e83c70cf40ac4127a2a233da092c397239903e66e38d871c7e382c729857d072e41fa01bc007006e326c0308ca9194632c41518c99195a03e466281e305be0bc410182ed05ce0ad406489c301ce326466281e3098a12dc65e83ef0c4a049a07cccad024a03e430b8cc881f303e400380371936328c0308ca900c632e465882a321fe0e3409a4125800e00dc64d806319720184654857d0192012c658812504a332a46568cc9041a094a092c0f9000e04d41c683b50249057e1068739044d04d62aa802100460bb4260857f0d9d049665e80f9000e00dc64d8ca300c232a40318cb91932032402587e119a2160435a8f590f7e32d207cc007006e326c0318cb900c232a42be8ca3193232b40648021198203e41068cc9024a32f431583950fc244746688cb50b0e04d42e087e3199a150c8d941359982049465e8cad0c56326426282f105be12dc1018cc507de078c093c3cb170904960038037193601846548cad0192326407c820d10ad03e664d8061195a33040e380611952012c0318cb90afa06643b5878701f23314009815f04a2184c3158cc907fa32f201bc037197232b400380651952326403b80c9009632c41058ca30546441a07cc1e30c3e094201bc0a5098a12f41bc840b01f2237c6568037041e33241a58c9900ee001c00982f105be0bb409281bb19623304093856712960ebc87982030532064a093c379196a195c357905e824b001c6518c99195a012c6538c9f0072077c0ad80f50df61d6c4f18cb081f332b40038ca30696)))) (q (q (ReplayFast.packedGroup 6 0x1946978e3f1b0e0db406280ef01d637ac1018cfb005e40bc03b87170e2a3ce41fb81a106f62a8454a823b02a22aca1fbcae1235648621bdc34b00960dec380851d211d0dee0868f2c86db00340c380651c7e0d2c6c380611a5e331401c8e27009603e4729811d07be33ec01780c7205e01dc4d4886713721c5c0d28701021627aa0c3ccc50072389c00680f91ca6371c1b68d2f01ce018c1ef8cfb005e061c1bd436d9b0e02946e38cc5001a012c07c8e5300ce0db406280ef01d637ac67d820b005e40bc03b88bf0e290db666280391c4e003402580f91ca60f7c67d91cb053b0fe47394039801a0db46628035053a37ac0308d2f019a019471f80390096004c17882df0236048403787172062415c1fb850d0ade3d3c73183c10d9636a40ff8f25014248621fbc00d06da019471f80611a5e00e414e8deb23fe33121b6c29d001a0db41bdc0f91ca6438c033436d853a37ac6e38cc5006a00e4006804b01f2394c17882e700c634bc1168d870416033403789d50e2a03ac45f807719f50a766628e0b001a00d407c8e53007203bc1ac804b0026046c25b812100e21c5c82b850b087e481c04c848303ea36a20c3c19501f2394c08e80ef0472003402582df02360b9c25b82ed0a16056470582b51b0e40cc1518c1b182e061c58389eb14b24044376826316f9061e0388e0b0222357201cc00d0026008c17382ed198a0e7c1c980351cc638fc2c188e91b8e361c01c8da907ea382c15a8e7705460f5c34d86a10b6239ec2929026807300346c38023002623a46e380631a5e160c02580391bd6382c036c20b05460dec83e81968073156c0df85b4801b0a7473180391c4e21a44798cfb053a398c00683f70072389c1b689471a5e01dc2a2803b069212dc26283f105e20b7c08d8cc5018e01b44ce8867040a061c6ae89e5020603f41b1804d2241251e07c8e53024204744a3436d8072389c1fb88f3001a0a7473180f91ca6048408e836d128f0fec0618e3f044215bc1c88dc700be25921b6c0391c4e0a747318d2f06da21a61cf8cc486db0fdc4798cfb023e048443480ff818e331201cccc5053a398c090811f06a200e401581651b8e15c41fb88f3001a03e4729805101fe34bc1fd8e3f0732259207fc121023e0d4401c802b02ca371c1fb88f319f60a7473180f91ca60bc417380a5018e21a41cc8e3f07f239cc11b821710b500e64798cfb0242047c8328da900720a7473180f91ca633146ae894706da03fc71f83fb1a5e031c0268e0b00d61d743c840ff853a398c4798cfb0072056c1fb800d02360d2c2b7839900a625946978077018e40bc4ce8a030e2e03fc38049658242047406182090442421c8568dc6928f0fdc07c89671ca50fde1fb88f381f2394c075829d1cc603e472983df1c4e15144798e3f07f239cc4a3802d198a0e7c4b28f4f0782259e285843e92cb15ac07c8e5307be389c2a290310ff23df24a3c29d1cc603e472988f31c7e0fe4739856b06a60f7c7138545023e046c090809911d200ac1fd81d91b8e058c6978da900ae085c020884891e70a7473180f91ca60f7c713854502360484479894712ca0f044b3809903b207d46d48041133347743db870d1e49259e4a380f91ca60f7c7138545005a3d3c66287b700a644d24b2c56f01f2394c1ef8e270a8a046c090809b002a00b402181d9198a36a40298f250f7e1d6a1efc04507bd251e1cc8cc487bf0f7c84a48f3853a398c07c8e53128e0f7c713839101f2394c4a383df1c4e0f0414e8e63198a15142b7803511e63d3a4a3c2f105be046c090809b002a010c0ff48f380a61eb43dfcf3923a50fde006836981f203bc729429d998a03e472983691efe389c08e80350f7e0fdc6e38051053a38fc1c9857d0eca2a2c84787c3018a1dc40cc82090156426c697429d9b8e03e472982f1023e0b7c17382ed02420d4c1fd83f90b0634bc7398237042e22c40158043218636a46ae8e77053a0a2c57443f78f7e03e472983691efe389c16f84b705da13042c283f706a623a402185b51b5235742ab8e77053a117c14588df889a2bfa1fbc7bf02ca03e472983691efe389c71f83f7072637ac07582f1023e0b7c09089b9118200ac02181ff15c2092c59447bf81f2394c1b48f7f1c4e00d43df8deb1aba237c6d485531c1646fc3ad87631e720af41bd8d2f07f60ff471f8e7300a6478a46fc0f91ca63dfc7138035023e04840b18043037600ac6e3835300a238fc1c990ee8f7f03e47298f7f1c4e06f40df8dc71b52382c02884830eb61d8c3f882bd0f7239ec01a807107263c9c71f44838aa646fc6ae436981f2394c67d800d06d238fc1fd83f91a5e39cc03b8cc5018e013424181bd11be371a241c0f91ca6160c830800d098a12dc77585b907e203bc07c8e53074f120c21f436981f2394c0068cfb024204741bc83f71b8e017c2be83690eca1f0c07787710e3e066410480c31a5e40bc6624369801a0de41fb8dc700be33ec66283690726389c2ac83a687ef131425e905521ee104a1d3c121023e41946d48d5d1c160a1416f82ed052a03e4729811b023a0e9c06280c71a5e030c285815904ba2c0c3718b00874f36a416f82ed1c160a5403587170e2a415c3f8906d0f7239dc73d86b30c6e116c33843879b4a477207cce0b074e0d4407c8cfb008a1efc4748dc7198a0fdc697804d019e) (ReplayFast.packedGroup 6 0x48485d83e101fe028407181fb1a6636ac019821500dd04362b88051041a184c4078226816701240068db11b76372c30991471b26019e0e381868093003400380c90026012c059804900c2019c08681751b62337c6dd8dcb005e47340378dbf057a1ffc4a5857282eb001c024806100ce0034059810d02ea06a4017803119ad06a62b880070096032403787150fe2442c0d4820d211e377a0d4c007009615c40648d8b20fe383a0bac007009603246f38cf71b86399c0178b6c821b001c009845d021a0e1471d410d87320432033c04907fa001c0248061016603240ba80671c7633dc6e180b5805e446a033c0b3009205d40648da3016601240ba800d0b82001c030804b0042008c06482df096e019c2b7908f210e17f401787bd0abe338c67980b50fa218ac2c38f15232a10aa033c0b3009205d400685c1000e018402580210046032426284bd096e13046ef8cef1b7635f471b879d21a618ac6cf8e4b0ac2161c033853c82eb215c72783991c6d02d667b8cdb19be341c1cc87e080cf38ec6778dbb1afa38dc01783a100de1c5415e87f10ffe434c2d18e4b0d5218dc72340498166001c02580c9001a01240338e3b1bbe348c6778077021a40bc38a87f11ed644346dd80b50412083c721800d0ac2001c01185c121ce4202086c3a11c6e0e341cf84831c35019e003804b0192424403340b18a8a3d3a033c00d1bce34ac67b800700260e148598e67019202cc033858b016208240b040b1801a004c1c2804b005e01bc38a8f6b1f05012605980070096032400682f105ce047484188ef08ba01bc38b871520ae3ce40ba834b0092082411681ab046606840588de71b4e33dc6958d8302b63de40ef80770e021434543810d06fd02c61a580c9000e012c477806f0e2a3dac79c90830ade0dfc0d48d1119ba35b403b80b1021a043c45b86fa83530324003804b00de1c5479c856f06fe0d2c7b5871702b606a468b8ce31ae601dc380810d016106a68a3856f001a1e7431591d9146a33ca0bace3b1bbe05d40d78d9c8093012406488ef001a02cc22e9223000e070c0d480c9009623bc00680b308ba01bc38a8f390e2e415c0108de71b4e33dc6958d831e263de485987ab1c4615447338e6f0e5345ac735445d800e004c394845d07320e161c283971c9d117671d845d19dd0e161cc83931296388a024c0b30092274a129cd11211236aa103c7291bbe379c6f7856b211d012605988ef019201243948ddf2446379a093c52122590126059918d001a420c44d80c9024e26d456d817500920e4c21c8aee824f420c003804b0192046c1c28207024e2b9c51d8089086a2cd2103c23f0c5238ec6d38e230726146a059c0c9000e0bc4173806500c608b405990830386081c0788253136a0e164d9823f137d081e00380650166070c173806305e208b40258013001a0fe440882071b86364c6d88cdf070a36da408c3a303b9081e003804b040e37bc7338dab19fe38ac1c2c39f0f39081e4779083000e012c06487bf0ede0af40378385042e2b6c3f18049073e081a3f1cde7073e376a3dfc577044e06642dbc2171a2d02ce0038065038e02ca2b9cdc31b96444c6db451d8746120a1c2cd2b073e347a129c00700c60194010800d1b62345c6f38ce31ae6378c2b8802f0742477c8178def0e2e1c5415e85c10b1240c43f887ff21aa434c6ed8df70fc6458c6f940b3800e018c06480b31bce14746f1825307420e1228ecce3000e018c68b80651b62012c006851d23960fe46f7451d871a0e7c6ed848387ba406a059c00700c6019406484830166487c28e838580c60e141fc80f11371147690f83a107f236fc1058d2689070b9c003806305e2019411680c9136a03c421d8af515ee26d40a886f915d90fde218840a87cb1ad42db437b939236c21b6c2f105ce018411981b0830f010c0c34039808e00e21b4c591222a0194448838a853b2dc465341878ac207ec0c740ff87c2425207cc2df096e148c2f7855d0d9103b608f81210a6a14dc015403983ee469a006c0f91ca6003401c83b51cc500e6662800d01f2394c01c83a91c7d00e62b780530072389c01a800d071a43b402980390f7e389a01cc0f91ca60ebc006c0f91ca6003400980391c4e061c0768d2f00c638fc6628d870732398c7bf855921e633ec85c8d5d1cee03fc017844901ea36a4083c5510516041a076c0ed1b0d03fe2ac8f7f05be0bb440d82f105be0bb40df8203053241ca076c0391c4e003400980f91ca603b46628033005e36a467d8567102103b601c8e2701f2394c07680c507be03fc67d40ed81f2394c01c8e2701da0f7c67d8077014a0db46e3800d0096331403383690e2a0a7445f4369801a012c03540ed86d20db46e380391c4e0034025801301f2394c66280ed19f601dc0778deb041622fc2b940ed9efe2044076856703850da666280391c4e03e47298369018a031c1ef8cfa86d30db400680a500ce371c07c8e5305e20b9c1b4837b136a0fe411b437b81f2394c14ec21705390da61b480a506da371c01c8e27001a004c07c8e5305e20b7c1738deb045a082c4da80eb040646ac90c8ada86db061c01c8e27001a012c07c8e5300c201946978e3f198a0e647318f7f0ab216148798cfb1aba39dc01780c70b6a06ec1f28da8830f00e4713800d002603e472982f105be0474662818700c2)) (q (ReplayFast.packedGroup 6 0x487c07c804d0ae6033403745738e2a0af43f887ff221615ca07ccd1301f20e16028882e864b029400880f9018a038c2b586131b7e01443c442078166000c1a9804911d2010c103881d064a0bc41738de307f60e12192c81d018a0d4c4748043001a046c06683250ff21ffc8189057057a219c03880150e4e07641fd81af00e5207620283f91bc6206e0668d268f7b35140668d0a840f000c05991f3040e35146aa911307f23582103c00306a623a4024804323e602cc00680750e2e40c482b886710a6081c2e083f900e6396c0d7855d03b217ba34bc3f91bc5081e1a988e900860bc41738207070b08cc0e486ce864b081c07c91131a2d081e1bc80a501f2444c82140f9898a12f425b84c1103a416a059c003009203e405980450086081c19283850c561a5c202870d0a8a47cc8898dab1ac20424707470d9b36151c715856b23e91a5e3158045064a010c1a9800d0d2e366c6a68d1f0a8e01340378717057a415c3ff81770b3e0a2c2b6856b1c5e38cc3868e2a8d2f0114192804300321a5c37dc7b70e3e01d234bc62b0f7a47cc82b854506c6112400691050b4615b434d86fb1a7e35a40bb827d0c8e35942ae86968df7168c34d91050ada444c2a2836306a6003442986fb1b5636bc6d6870d8b8218dc2ae90808df7415c22485450b220d4c00682df096e05dc084827d1c1e384c70b85c123450e16024800301f202cc0228325008636546ed8a971a8a04246eb4325801a046c06280d9019e376c68b84051bde15ac30891050ff240c482b870d0df60052103c0b30026000c10380c501b2033c0088d16840f01d402480b30086011400c80f9000601f415e87ff040e0e140288324870b0af43ff871720620d4c0068db11b6e15cc6a0862b0b82162442991051b9e15b42ae8dd30c6e14f2192c5470e2e415c0bb81af05fe0af43ff87150fe2045441588a7221618440e682150649081e6cd8d951b26151431585710b3d02ce07c800306a60124006811f024223a405983c107ce215c103881b00de1c5c38a90310fe21c347918d9b1b6e058c3fa802b00c60e1240dc11f0242012c028802b02c6364a103c04901f202cc42b800306a623a40b581c3103601bc026820690af003408d8121018a036404c86fb20521c32103c20700dd206e00683e707821c5c15e90310ffe1c34791882b1b6d081e08f8121009601440158d1301be2142059c00306a623a407c804902360484050909503b2031405981af0ec60af40378051009a037c68940b3a12a03140068121023602840fd81d906a623a46ca8d930c5601442b8815f00de36ac38a82bd0fe21ffc3fa9105016503e60018049001a00d40188d4d074a0df2059c4050709000e024800d0006170405980f9005a00d40198031040e0f9c6a642078236048405081fb1a7d03e6006811b024203e440d8857018a026c07f809910ce07640fd87b7040e01e242bc81b01f2488c42b4867878202c422e4857801a046c0908e3707c203fc07180a11a4607640fd804d1b3a01bc3ae81ae903703e406c881b0e2e01bc0258053101f013440780df1a45206e06c800d098a046c25e84b7098204848189057103622ec79183c1014207640fd81af2446367a40dc0d9001a131408d84bd096e1304090855f07ce0ddc050845b03b207ec0d78d9f1b5a014c2b7854300de1fcc8e440f9801a170400980450086215c07c83c10122206c81880b11c3611746cd80d90c56451a42bc0430026131425e84b709820764047881b20ae06bc6cf9223019a036468883fd00f1206e40787170f7601bc06680d91e56348c1fe8e36901f048408e805300a201346dd8d230452030a07cc043008a046c00a80c501f21ef638b807481f3003482b80f91a9a366c2a381770bde0a2c2ae8e2e81f315149118d511b3a04246ff40b3801a377c02980b303be01bc38b903120ae1bec07c870d87820f841f38de31e46376a37dc00d03b207ec0d78d9483bf046c09081de8167014c006811b02420314059802d006a026c1f38dda81670314006811b024202cc04d80ff01320f041f38de303b207ec6ed8f231b2a1edc103c70d035d02ce062856f0236010c6ca8207008a376c54b856f21d5000e024800d000603140598ddf1bde014c3de802d0df51ef626284bd01fe102237dc56f001a046c0218a971b2a0fcc6f183e1040f00540ec83de81670314006811b01b202cc029856f040e395c1f080ff002a00b402181d91b560f7e8f681ae840f15bc006811b0c26081c22e9095002a00b4022804303b2366c2a3914c840f15bc02990e1222502ce006811b1c8638dc1f080ff07be005401680431c3607646ce911320b206ba001c0490166059410380032446390c2b586130df61e768f991128df7003408f81211c360d44022802b0356012c851448383b2028222ec3e107ce387a001c165001a047c090802d000600d4019803108ba06ac7b7838500c200ac1a88d4c8357131408d84bd096e13040908d9f0356386a22ec11b024238ac0d58daa870b046c0908d1f03563442103c049001a046c090820703bf00b40ef410d9bbe0594030908f023e0484016803500560d446ed40b38092003408d8121016615c40868ddf0352423c0efc0350066376c6ca81ab87ce05d60fd80a0821b02cc2b88049021a390c0ba81a9805a423a0bac10d00a201f400681150236) (q (ReplayFast.packedGroup 6 0x204a04ac013000e01246a280431b2a01146ed802d1bae11cc0d440498026001c0218045005a000c0068049012a06d410a83250212014c1d38523070a01c40d487151e72094a1c2ce2b070a347a291c02d1ac21ef448943a79c1e346c1c2c575240106a60d490c50ec5042670d8d511b3a348c6ff8553019a0422192c00d000601240da8013000e131425e840907c2038c1da8966842b16140098007008a0e340d783e111e2148c0478966836b000c04a85850092003426284bd02c208a420583b50e11025604a80490026001c0218045005a003400182f102360b9c6db8d931b76014c1c982150afe06d40b08dbf045a02f406c806f0a361c5c0ec903123ca005210ac013000e01146db8dbb072600b46e580670aea480468941b58b82238a04ac051032a0124016800d000606d40d982150afe058410480950556392c71b857b01b2476a155c57d219502560068049000606540da82150afe00642aa801b0b82004c003809505be12dc78a4215832a00b40098067042a348c8ce8d32842b0144066806f0e2a1fc479c82270eca390a103c57f0e1106ce009800700860f841da81b2836b004c0038043008a0e340d783e10367070440541af835e0e4c1ce8e36835f386c1cb8e1e80cf0bc4173822f000e048408e90bb01c6030a024c013000e000c00684c5097a160c024819500ce0eb4384840f0227037c00840f9844e06642bd8e82812b17ac04a85ec8093000c00982f105ce03e402490450b7d012607c80490006004c003804300fa044c00641a98aa646fa089c5830026131416f84bd05da3c9c1d68709081e0a5421680a5208202f408980d91aaa01cc72f8d811c06045614282a717bd044e08e811b133a26a44f284f9065e0c0409d87510e8a04b426884d7140a124450140f98092000c2c18013000e010c022802d001a131408d84bd1b6e35046c9855300ce36fc06c80750e2e40c482b836302ee040c1d68709133a037c20740678b06004c00380430756044a024c0030b06004c0038043001a0e34024806701f2044e0e087ce81f3000c009838d1f1e160c0038043005a00342aa82f105ce0bb407c90450b6206cc82040f9873a355403985531b02380c2a6875d237d019e1ce838d1f1e003406280f900ce355207cc58300d315541f083a70b61019e034839d071a3e3c23080731e4e154c72f8d8101ea380c8df82a70eb606d408940498026001c022804901b203341038e1e8093004c00380451a9a000c1c6802d1f1e11847938e331af2013c2a680f50e2a06d408982a71bf5000e00682f102360b9c0248003071a0df43f1806707320e841cf824f08ba386c07c8013005a010c3928d4d1b3638ac1fd82330a8e184c68f804d019a083c529806b16a61c5c38a8db720ae06d47fc904102ee118415080fd022635e207cc353001a046c09088e901fe02846db80e303b207ec2b88d1f1b361f940199003035d019e0018049001a0e341be87e31c460e747278067016703ac07f4067873a393c1c98e3b006a0e3417882e700260aac42c8d591cce0fec6958233009a01ac5a987151b8606d47fc904108c20a848ac8d8280070bc41738121023a000c6f383251b8602cc71d8067002603e406280d9019a393c69583fd045e030a07cc57d0351019e00183251b8601440248de7001a04540338da68167000c1928dc300a201246f380b31c4600d4006811b02420854009806301f20454695806f1b4e1c5c38a81fb20621fc405091030782451210ac3530006012408f8121042a369c0b180430055085602480031bce02cc71182ab04290c9600180491bce0c941c282ab81b203341558e4e870b000c0248de70166388c192835311d2010c6d382158aa608546ac43258166388c01a800d0236048471d8053064a369c0fd8043014203e41e08364864b014c0598e23006a003408d85531ab20c9406280d9019a393c69583e107fa005473381d90aea47b479243258aa608560848e06822b02cc7118553006a003408d812101f201bc28d871703b240c488480a081f3031406c80ff1c9d02ce006811f023604841a8855f008a0f9c1bb80a1212a07640fd80c51b4e00cc0598dc302ca23a40158e3b009601840378d2b1b061c5c38a90571e723c9484487ab0aa2399c7378a3f0e5102ce01980c500a201bc38b90571e4a154422d8e6a80070124006811b0242000c05980f9005a00d4019803108ba3534050821503f601e207cc0b30006012407c81150e4e0d4c1bc88e9008a3be470f41158092000c05980f906a6045447480450086387c6ed8e2b0c261c34066820787f6347a08ac049000602cc07c8115001a047c090820720ca08540398e571bc636fc2a38384840f376c6db832500a2376c68f80cd040e01ba10ac55f23ed081e6ed921f0ae50456006845d00fa045408d81210026012c0328063014242542db81fb018a20446cd806f1b6e085468f40f98166000c024800d023604841ac820701f2004c02580630b6e0f841fc80ff014203140ec81fb00de146c6ca808d0ae516de6f185b71b7d03e610380b3000603e4393c3f91b7e014434b83f9080a16de69380cd245e1fd207cc2070a8a0d64059800306a6012417882e7045e03e46d88de31bde0144393804303860ea41fd85b715dd1c9e00683e1023e046c09080ff00560284062816303b2146c6ca40f9864a) (ReplayFast.packedGroup 6 0x34887816302ea00d403787150fe20b9c178822d0b0602542aa811b024202840ec836b0a360e0c04688b10332065c2d7857b05421a546d74175823604846c981750212146a05fc06d000600348878353009223a404a82f102360b9c090804b00c60c9411681a9243e02fc0fd80a1078206c401a806f0e2e1c5481887f1101a3d3c39c850d0332372c287862d0bfd06c66bc8db71c5637ec2bb907e8353160c0b040bf864a06a405f8e1f0e7200d491741a9823604846d58e2b0066146c03781d90e2e028481891e4817f046c0908619017e076405083c102ea089c8e2876a82eb364c6db80330ce6477205fc15f1b26146c6db406d80da025400580070192012c006800319de00bc03787150fe246340308dbb044e390c2e0857f017d01de00381b1021901b602480950016001c06481a902ea012c011800d0006155417882e711d2018c8e8822d01e217f4037871700ee337c66d8cd500da339a03bc2ed05ce0ad408e82531b6e35bc6898349079201dc43689ab058a27b2129c37b04a635e415f8d0c86f737ec68d82bf87922232129c2e705da0a8c03682b51a3e0f244f641a98096008c71b8cf311d2018c0178dbf1b02349c0368e0282eb0f04003802301920254024800d00060bc417381a902ea160c4748063045a03c44ea8161243d05d6003804b0192002c04a8003001a33bc086802f00de1c643e8817483533ca41d9800282eb0afc721400b801600bc0188cd7001a000c024800b00f200cc01a8379098a12f40ba8d9b07ce0e9c84a4175801a000c024800b006a025408d812103f60b24050809907ce36dc86780df1a3d01e60198035023604840ee85fd1b360f840ba400b80a60124001800d023604840d48079001607741f080ff01c6028406281d903f601bc38a8f3904a6146c68f90891c55002e03c800a859306ec0c3407983520de404a800d0006155425e85c1059217ac2f683c107c20f9c0ec81fb012601e42fa836506f603646df838708b90dee029851b0f090d96090811d04520184061432581b2206a03cc05300f2366c06c8364859301240d4800d05920de426284bd01d60e9a164c11b0242026c2f48098842b008c84541df8afe17044ba810d017e10e407f41a986f201240068003000e08540d485c10afe06c4030888b017d06c62bf85c105e20b9c0d8822d0c0906c600380210aaa15fc01185c10a7a0bb426081b12302077c31e86550ca63e2484185ec83bf00842aa857f0046170416f84b7017e3c5421885ea8363131425e81bb21060fdc5fa41a980a60324037871b1a1e1c5479c87f1012a012400680030aaa0bc417381a90466077c2c2908f0a1a15d467f8f7904a606ec7c481b104fa0b247074215800e0de4001800d021a002c006800306f2001c0868053019201bc38a87f1012a01240ee81a903be1614029806f0e2a3ce436582530e2e415c1bc88f520da0fd448a41df86f20dec90f8fd28353032400380612236423c2ba8dca821b155417882e70b8215fc2da8605017e0ff40d0822c817f131425e80bf0c090256001800d021a0c946f78095026a001a04ac00d021a077c02480951bbe06a410a84c5097a0df46ed8385074f037c2054385801a046c090809b01320f040ec81fb1b2a154c4cc4325801a077c08682151bc6012404a8ddf0352014c08d81210aea4734847908719c6031406787bb06fa026468b903120ae376c0fd91f11b29077e01781df19c5043610a8de3001a012404a8ddf0352000c1d98ddb006a04342c083850c29043619280030766376c01a8215001a012404a8ddf0352131425e83a7021a10240108023001a155416f84b70b8214f478a86370bd617b46f983c103b207ec2a789991b29043600183a70d6a0c941d98ddb006a08540068049012a377c0d48053098a12f44ba83b100de1c543f88f391e7636c42058049012a00346ef81a9042a0ec41dd8def0aea04321ddc121023a08a406f80c28763378c6ef8053098a12f408e80c5019e345c84d8409041208a41558db0874f085404a84c5097a102404a8ddf001a01240d482151bc6000c1d98ddb006a0e141d38df70af20c94847811d018a033c68b822921350e9e1d38df6870b37dc1c280cf1a2e01841d3cdb10fc235ca1c2d1111bed0c9600183b31bb600d410a8de3001a012404a8ddf0352014c2aa84c505e20b7c25b80070192338c1f58023004201bc40183c90e2e1c546f790310fe217042bf8bf51e9e14f41dd81fd0a9e06ec6f98dd71b6218dc3dc8df6817f02fc205421580060ed40068003009207746ed8035012a377c0d48053042a0f041f080c906c9085600680950006079626284bd0a1610fc07580e7000e04d420941dd876207720d4c38d07260e5c0f2409583520e3404a80631a2e0d4c02488e91b620144001800d026a37bc3df82170ed61cac10a80c91f06338a10ac38d06a623a408d8121221e376c1ce8de307c2202c05081b583f607020d4c09500c6345c1a9804911d236c40288003001a0eb409a8def23961efc671876f03be0af48ef806f1bc6031407f409586a601244748db100a2000c2c1800d023e046c0908007005603b40ef910f02c6376c6ca8553012a01c438b903120ae477479281098782120a04ac555071a0e746f183e111790126001800d0026001c02280491bb602541c9839d1bbe378c34b85830e42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3400580670022330404a8cad006e131425e8c9b00d205c4207406999460154006837d196a01042a9835303b2023c79288e90eb632a43f89103044e15ec6648cd1026a3c9a008c00300ce00dc006837d002203ac12740678022000c01b800d06fa002c0348cc100ce093a034c03706a615542c1806911d201e41b540698b0600dc00980431f1e01a47938cd1194e327c65182df05da32f4658842d052a0a9c14289e1084a12145f14011800600dc005800d05be0bb40598cc11946032403180df1e4e004466882c9196210b46538c9f052a0452064c03700ce131425e80c9040e103a064cc9b006e019c6568353098a0bc408f84bd05ce04844748ca9045a082c487802b026a103a059c003001a00dc0338cbd06fa32d4656800b06a6165431580c911d202cc65480df20e2326a064c545002603243fc91130b3e33242b6910108ea3342059c003006e0d4c00688e90165019e16f811b05ce0474033400b80060b7c08d82e7023a00dc00580678a1603ac85f400b8006019c005800d006e0df432b8cb50a8a32e42b78cad098a12f465e91c90fee3ce4204840b0eca037c1b28ca88193415c0218c9f194e02fe3c88cb0816701e40e18b288017002c0018cc080f3046c09081fb013101de02f82aa80cf0e340058003001a00dc6568cb9198201e41db8067008a0f9c6549095219e01da03cc56f000600dc656838d075e32d403c8003012b03ac01b408d90a60a2c8da40798a8a00341f0811b01fe005402181d9194e01b482b87f90f2d01de06f8c9a80cf330465c856f02ca0e34006811f023604841db8351008a0f9c01580a1009607640fd8c9f194e00f41ef400b8006019c1d98cad076a01dc005918d0afe00342e08003076632d41da8cbd006e0e3408d8121011a01e40fd804301be0262046c0370aaa1adc2d981c102c607ec02181930bda023433340778006019c1d98cb5076a32f401b838d001a155426284bd059201dc03c84090c6e1704840808d996232b416f82e7068e18b419f895a80f332c46538041199a41b43b187b510a6327a03bc00319a2003401b82c9076a32f46568077196232b416f82e7068e18b4352833f189d01de6588ca7076a32f416f82ed0b5e1adc14b8ccd0c5a0a1c581406780060b7c17382ed00ce161436588f107ea0a5c6568ccd194e32c41a38287067e2fa436b8bec80cf00342aa808d000632b403380130096000c006811b024200dc6648ca906fa089c65a800b0ed20f8482b80a103b207ec653806d8082154c792406780060034656800706fa019c0d9800a80cf0034003837d0aaa000c076861511e217ac1f080670016377c6f18def1b62376c68b805f071e209a024c11f024222c4459802a801732e465e8cc9196a32a41c7919c80070034024800b00da000c03c8585017e01dc1c680950aaa0b7c17386cb0b6a23c41fa83470166012c03081a101c603244779083049203c40ee829d11ca01ac38b873320ae083c8368d3681c70e341be81af07c20792059c38d000e03b405940bf871a15542e0810d11e2001c059c5eb06fa0f840d74079801a000c005806d071a155403c808d8afe04340b885b5036a001a03cc06d2176002c036800d000601240ee80b3012a01dc03c808d07262d4c6dd40b3818a03fc064408d96a636da03bce4307260e5c715894b1cad01b60248003001a131417884bd05ce0d4c474806d000e018c11681a9081e0d4c02488e900da001c031800d00060b9c178822d0352160c005838d0aaa16c403b8dcb0d6a1b446e94077800602540058353009223a4036800700c6003417382f1045a06a403c85550b060e342d8921f000e012c06486b50e6a03e2036c353009223a40368063022501b60068353009223a4001858305e20b9c1168161098a12f4207800d009202ca005c0950092003400182f1023e0b9c090806d00f2002c1a988e907560fec11683f9243e243c5e0802b009602cc17382f1045a487c4868911019201bc38b87150fe23dac30b84c5097a12dc2608cff1b96416c1688d8a80170034001804900da01e40ee800b012a386c04680070192012c03787150fe201dc0308dbb044e0ff47214077897a002c25b84c509820034001804900da077470d808d19de025403c80c9000e012c037871720ae3c4c6cf871b1a1e1c543f8855500ee390c3df8dbb0b0a06ec7c4836d0b6609f4150869b059a37fa046c00d023604841f080ff01c602840628d2303f6013405f8d9c80db131425e808d08120234005800d000601b408482c91b3a16140b28095009215542e081751c360d440ef853c82eb38dc06c80bf0096203a084c0950016023471b80d900da012400680030aaa0b7c08d82e7024236ec028810902c605ac0fd81ab014200d46ff83c100de1c5c38a90310fe23d3c11387b90a9e390c7258e470b8215fc31b862d067e14f41a3895a821302340058dbb00a2025471b80d900da01240068d9d017e386c1f383d5231902fe019806f0e2e40c408d81210a3604248ee408d80da01241a988e9017e044c1a9804911d20234028804d1a2502361738353009223a4178822d012a0c94090811f017e00ac4ba806d00060034887808d1a3e36dc70f820b0c5a248a046c163000600348878353009223a404a803500de1c5c38a90310fe205d40cb83c123ba3d3c0468f54832f01241a988e90006) (ReplayFast.packedGroup 6 0x2ac39245dd91ca0cb478c85dd04df1b5c53e413791ca0cb42b9882b026e2a045698c930e5e045c18285fb09f202ac06d862104dd04de47281cd065a0c1c78c882b026e1d0c36b85fc91cb2e5436b8b909057091411e8b908aa32f5c5288b5f17a6154426e83090ba2204e3a6882a8f7b204c5eb45dd8bba0e1a397cb9501062a022b9c72d1ffe1ef439787450e5a3ffc1fb857291c71d243bb81ec89b3309c26c8ab10e860cb47ff83f6917f020c77648bd8cfe05c622084f702e11c360e9825703fd087610e85df18921c34426c6dd18951c36426817b0e1a197c14d48bba136004c84b48b7a22a104a459c8070ff522c680083f6914f312c36e8c4885270bac14981fe9137127c21f484d843a2132429c333068d0876189821d04c6214c1a3421d86260874448c333111b09641a3488b8dba2d22436c86717a521a60fc813090b3162c302421d828e087411c870d062603e40a68a3915ea199c5478b4716660214195885910bd219e36e8bd48b6716142d9481b959e1b74568421d951e087440d4859884216da40dc313068e0cc4587421d8e1a0c4c1938af50cce0fdc3a887550e8a1dfc5a3881b0bf6087407c82d3029a0f7242bca7d0bf62942429c31305c644fa426c7bf16351f9636a8bd48e1b1f941718313227e202c38644d38d06134a3f2c7e51e2d20c61c88ecc905720ec36247e58fca0c4c1a34827877a104a40ec4c30825206e1228b4690271b5c5e9480f8dae30923f2c70d0fca202e36b8b46900b2344466837a9007122c62047f58daa312a3f2c2631e2d1f8e13a82b48e1b1c345a5421f81560fdc2fd821f0ea91f260c481128e1b05ec3df8c4d04c60c4c3868346864b154c02083248f7f0cf42ef47bd87ee2b4a2efc5df1e2e13b43d547818bf61e023dacbd507ee2b422efc5df07aa177c78b86e50f12027c08f8b9114fa197c2e480830e6a1c223d5c31722de1e223cbca9b032e2b1a2efcf170f12197c3728721168d177689383f68a1f177c28785dc863f0c7c53e47898dc21b9464847859ffe04e4087876b8916322230acfff0ef60fdc30a8ad28ec7065c63f475d8cea1ce62fb86d28e6b1d24399c7770cae07b2395c65f0e530c5c14c47278cbe06ca392c77301b618848d0472182f60a6a38cc42118cd1c36171829489a71104087817081ff108426980fe863f0bf46128c6d063e201407647099722065c63d4137815604da34bcbbf01562aea333caf501562a3a31ec0c50c7919960f4865782d60a6a31ec13f02b1185619c8121032a08642ffc0a5231104de08c8fff0ef604dc3cd43f789f20fda2fecb91070e29f210fc77f043d16fe51580ab14a116de80c87548aeb1724362457395360e1c515455196be0e1c52844d989b22dba157c0c502b1084e16a8213055d1536195813a8a8f1d443ba87030a4707a4138816b0529146e8f085158eee1d2226cc38714b5131652880ed178d120e241853d039a2482260c66b05310d9e2728366895309041268bd2894b01f408644738dde11da178c2eb05ba0bc4239448391f223ec29e447792fa260429e42a98ba22e0a09bc219055204da030c22f00c208ca239d01f231e0bda22ec241048e2d7a222c043236d10b602190aa80c3018489b43f7815604ea1f9c10f026d0f9e53980ed18c50f965ea80ab15a10f8e29285210d290f7e1aa851487bb2ccc0768a3886cf0d9c1f443d5849a091c5c8436d8baa0db21ddc43109490ec602191a8875b0d9c8bd43ab821e13dc09c43a7830607221c3c4dd24110e1629e837b035a0ada1bec27504a50dee343868b0a790db604381ee86d705ec0e4436589fa103a088c05b02210cee1958664864b109c79b4069872a01a2168c57110990b261ca909e858b0e6c88e40bf8ad602fa046c55101190afe12089168557014c8e9429d862a0a62129c3131fd9094601e89e2849f01448fc420f80ae440a103c3050355047e18b811e821b0c24086410989c204220f2c05f1fa5077e01f885283bb0c1c26c41c380ba1eaa09fc4ff027d038e2b080e2836b011c8d541b389da479a0d8c0651ff106be02390728357136c90941a989b6201490941a1833e42a20ccc2fb048e0d020cbc4d7241103b626d80ec827f0cec060813e82eb163423b838a82e33c8409c4161849620c209ac3371ea5048619c82b4823f197c363411585d60b6c0bd81fe82270c4c7d38296821b13740964109877a10cc1f740ff81b61cb43978fff0f9212a409d40f98bd21b32078cfff0fd2140a076c0850259038e02181fb032503261ec83e3098d02fe2a08f8c816713941de8444812b16041f2408f8aba436a046c28b02ed01a602f83f280cf183c88240379d520662008c2a30335002e1ee85ea8007000c008838d00160e9465a83ad19820d4c03388e9006e327c0218ca7195a0234664806922250236001803700160d4c008806711d200341c683a5196a0eb46608545005a327c0218ca7011a33342ae8cad075232f431585c1210218dc668856d220a01a63fc9057017d019e1d28cb5075a33042a28cad075232f41c68ca920e2326c2028ca9071a32b4664882f00b6328a008c003195a00dc0058353001a047c08d812100ce03140088cc100d2329c0b18043059207ec050802b195205c465883e10096332465e86190aee0942034c00300ce00dc06f806880f30ae482040698006)) (q (ReplayFast.packedGroup 6 0xeb63728c0283cb051c07e81e514fa1b9452f41e583ca0c265db86e517a50796062826d08ba0734196830909d20eb40cb846f03c9128e142828109ed11be24b88e8875b020c08b82ff0e921d143bb87a903de07a42e4844711d219741d68103050a066461c43ad85663cf2184c32d039a020c08b82ff018a005477d82b301da0b7661986e518d90ace17f884283cb30e437287088357468428a81aa839f0cb41948baa825317242e986cd178d040618281170e8a1dd43818129050607a207ec88b018a0564184888b15a62a04397851119262e541d68bd705ba309c09b8c0704e60cbc27c825d06660c1408b898713061b7464a834705be0b8429187510ea61d14381878f0e1e03b43b192090252073c63884a301fa04040598c89021e1a0c23782b300be1c1c0f2452387561daa16ec32f09f20974199819f0a461d5c422834705b60b7415b875d045d0eb612580ab075a3ffc2a84309861209ba291c25d0aa2029409ac8b702690c26472888b0a22229c18443878756148a184c5dd1e323c5c3de825d06660d1c16e880f06120c9c1c38743107a3ffc27c855102720294153873904650c261c387431ffe0eac478865104e61d1c3c583090e661b5c2408c7a91e31b5c64348b785d60682453c88b0a2217743de8f17066e09741a382db034109e613c81a09117051c78b485f892e30e20edc1db0f35210e3a187490f361ddc4214853856e065410d484385aa09fc0f448278daa3012409c0431017156c0c847cd892e31ea3bcc20303961c0a399c10323a904ae18084d7020604aa389c16b0b9207fa1d5c327075519a602391ae89ef1f340f442b1821e13dc1588ff70271194609b86d71805193626e8309102604322efc20303fe010c8dd451190162d2a1c1c0270032026a14ec6510a2219320f5c2fb03d508762098383087d04de10e81370bbe0a740d9865f114d087606288f3026f0a7409b8333062e40ac10e46578052006c04c460389f20cbc09c421d843a17f64458b468aa30cbc42f421d843a053414e83170cbe1b242748669018a0054264811f0b92027c3f285510bfa3c2432b821d1dee07b40da87791dfe3bcc389844d241229ca2fec1370666051c10e814d0aa21f9410e829d062e197c36484e90cd20a6413a82eb099212cc257811f026e180c42187490eaa482452d8a2b065213e442f8139014a0a9c39c85fc8c07172439945fd916e08da2a3c237222a209a1c2c61b198d0a7614e890d053a04dc429825d16950a76478829c862b333c3618cc6853b04dc2fe833704ea03144888159053a177c08d831512aa254430183850a8d244609b885304ba202a2eac5d518d90376210808701b917f62fe8f1691eb156c2ab829a8f0b127c62b45fd8bfa3c6c64a86dd192517f60a3814d043a17f45ca8c2715022b4c47a832709f21e143a145fd828e053478c880f064e087427c86d70bfa1d0c7ff8139121f043c34ac48b190d0f561ea8b7304963122299c5330a561a52429c8531e2d24362ef8c4c91f715842f646618d061b4a1c2c2750cc219541c246038d7e4492300c6010c0614f247ac4970ec523ce0ac88f1827e04da429c13710330c2c42947f580860a6a3f2cae504962d1a39ac31722dd139627290628cd319a45218085170519a604190a08a8f1b6c3fa40ff810e03fa183c7e517ad077614a8565053104de0ee88190bbe04dc0d9865f1032229a0eec1dd028204da0eec21d103204dc334832d0a8e077418385df156d0c1e08c81cd0bbe0a746268271060e136626c83f68cd32064334445d88ba1cd45db41dd903218fc0ee454796e61b6c5ca41dd826e0c5410e85df189a2edc5b983070e6a073419681dd186613ac0a08131156e01f408c854707ed20660a681368e4b02ac39247819e322b4a392c78107ed13663ab82d6826f1c944788725026e136418b86c909d229ac53e821d1486021c36385c9013e29cc528823d065a23cc0a38a2a824f3c1c2e081270c091cd6120823d16e51c9639a88f5026e0c5c26c809f0d8e1b242e484e90e4a206247ac21d0e6a20ac09b831709b2027c36386c90b9213a43928b911706021410e809f17160cb44798147153523ce05580fe8e6b08745af8bd30496020c09b831709b2027c3638bcb0b921cd40cb4725860a020c11e81cd0e4a199628a81ee826f199409b88f08f7f065415b46658f7e136410e8137189a2edc5b98307070e020c11e81cd0e921ddc33241378f7a051c09b452389162f3a26cc4d90a4623c62ef8a5e91d31e244534819843a177c5b946698bbe2eda291c8190cbe136447488f1039a08f404183050cd20c5c08b85df18720cb40cb87430e921e6c3bb852291e308745b988ef8dc22e4a474cbb70dc22f5240cc4d910311d8e1c38762903308742ef8c4d176e2dcc1c3823d039a020c3a487771032312241cc5d31e1d15ce0e285af18ad0db636a8a7e83bb0c1c0ee883906d913660a3857309b118562e486cc8ae715cc30a86690cbe0874196881b0e5a0fdc3a88745032e1c2436e8c7c8e5b29f436e8a7e8e4b0c140cb83e68c2b197c43645738cbe08745c986dd1721154610e8ae489b3051c31f821d026e15421d6c3050e5a1d0c3b980db032e482407691a1082a109c63f84c918e217241d68c5a826f0874415832d11ca04dc2b981cd09b209d42ee8a8115a61854649872f060a) (ReplayFast.packedGroup 6 0x215c08640fd802a029c0e5813701fa2ab45cf832b07ee1d443a28137063203e45fc80ed05a6049e6018101848a040207ec015014e072c0938309154e0c0400a831904c6464c07c84c50e8603f45d5412786320cb409383f70ea21d1407c816f03c5049e093832d0632098c8c980f902de078c3a18fff07ee04f20f1c30102560f9a09ec31902de03e41968301026e03145678ab115862b1c12285fb04e60214076842102061d0c3a48747107a1cc43c580db014a02cc56584fd03de16bc382843f051a1a5a059c4f50cc1029e0e5801501660c1c062813d03c6029a09ec137104e301a053c0a7065a045c1808f1b189a3254569830d04c613e41fb87510ea61d5c3c78845027a464c613413d84e60b0c33e870304261b4a059c1370166194460340b38396005405987bc81fb3ffc1c340b3818a03f40ac80b304de2a02086c13d091629e2059c301065a02cc086812b092e0f9a086c263061a0d1c17283010e861d1c3a68fff0f1620ec1fb8ad3156213741398497158e192408186c50e260a3a059c263061a0d1c17482e705020cb43c083f70eae04344228c93048a02ca086c12b063e0cb43c083f70ea2043423f8302816704ac18f832d0f020fdc3a884f9016604346138c93043e17ec15286d2821b20d418084dd201204341448574816702cc181431f98fe1b5c63d4303865a1e041fb87530f1e02ac1818c27192632242fd813c8607203c47882731f210a0619687431ffe0fdc3c040fd818a03f40ac41cb828e072c108cb1b039f1b945a341cb828e23a40a38309039e072c00a888b063203e409b83ad04821b9461282c1063d073e0e58147002a297c09b8be706023c5c18c80f9186603b43a3878b0e921f2c3988117182209cc0e787430f3605bc61c8103010a136c06281a1189217ec21080db014a084427f828103de16bc3828c2d087e0a361ad8fa083df0c6407c81ef038e07242f180e310b23bf2140c31902de30e407c8c33182209cc14081bd0b5e1c14616843f06b63e4a140c31901f207bc2e481f70bc60f4c0e288590772410420941efa0661b1c259863f051e05ac0e290411136102a0e8c31901f1072e0a38309002a222c18c80f9028e06840e5813708ba1b9417c8a7d18da021407687490e620ce48c480a501b6106c3c241cb867204dc52f8be7189230cc180808501da10843a487310bfe036a0d6c8b30bb5043608b83030e8a0434804807d05021de20d0c4a9048a31220b7c4e71049058616a827110a503f618682632325029e1b68a80802b005431e80a715ca005407e831103c9042e27483e481bb0b0461240a7814e031406e8158815302a40d040dd827e0052054d1d705b61a2c09440a7802a03f418880a703ca28e2053c147002a03f418881e5151e0cbc00a80fd0622051c0f287e5168e2a3c46581371602233c0418305067a06b459983dd09b6174c21087490e8e058439887770f961e2c05380a901ba07bc0f683d107a600d416a81d102de12ac14681cb050e042a146c1030a46120c59d41cb862207945998305051a18fc36484e71676191c7bd8b49093e2c9a0d6ca8f062213a436481ad032e14520d6c31109d21b2431f86cd0b92020c27c813716020c1419987430e921d1c7ff883d0eee1e2c2a8813903de02940e582d50a460a340d68b0f07560a9c5a086d309fa17dc2a341ad9ffe154405283110bfa1b342f285e109d21b2446888cd0ca604a44028601035a4082291c1030a2b2cec32e85fc8907139c36441e5866640aa00ac0fd03ca00545218a9b16be0cac09b8b6706021b041fb87510e8a03b40958b83171613a424190392386111c5b9865d11dd120e36e8b930dca19745b983110d9100560f280c5002a05621f2c5e50cb6111a094c4e90d9a1b242f085e52331049e56786e5156d00560f28129002a28ac528812714f904a6125882b17a500560f28137002a2ab46018b9f024f0734080c32b0e4900560808bd3002a03f41888127032e48245e584c90d92197443341278106045c0f28aa7065e0acc0e882d50e921f2c3bb87310e8603f428a80a9014e247c48d8af506220cf409481ed02d605bc0b68285050e049c5e384db084203741e983d10956042e36e84f9065e1d0c7ff8139021620041f287490e221d0c41e86d30c5e15b41cf85a087cb17e436886350a3d042e3cc870b02160b3a093c86706221b342f285e109d21b2455384f9065e3ffc09c883d123a194c24181270da619d41538bab034e0aea093c5a90c1e1b440e2858f1e9500560808bd303ca2a9c57a80fd0622145400a819724122f2c26486c90cba1b741f2401581062a9c5e9832f062203143a187490e8e3ffc3bb878b0a461b743da85dd002a2f1c2e981271e09177618284e90d9a1b242e4863f0cba07bc5e582d502060a32291c7431ffe2a9c5e9832f010603142918015178e108436e860f1e021ed478185af087d148e27487470f161d243bb87431ffe2a9c1978083060a1b3436485c90c7e07bc16a828d02062f2c32e86dd0f691456041832f09f204ec3a887550e8a1cc40cb80db1796109c24a8bbe89ef160c29e4101839a079419681010ea2020c18280fd06220fdc56784f70f2e139c36e86c90cba1ed227bc3110e921ddc0f785c90ba61b3456141e583ca051c5b986e5172111be32e84468203020c08041e5828e04dc0f2845d97ce))) (q (q (ReplayFast.packedGroup 6 0x196e73a91131c51194e2b085650ca215c46e48dd10c3e4322328c79522d239e231ec56f0ae236f231ace3d1c4a0e4c66145a58a8a150c718442f878e152c2d2842e8417015c10580368c5f15141c890ae8c0315c42d0438180ba119c1c045ff8ab606fc0fb818c806f15c401b45fd8d6a16e22fcc3bd20b9179601a854b06c5177601a856f218e44122eac61902bd174e15087f120e9170e0fa81b4888b07d422245bf8afa42122bac2871f9515ce00a8a208abf0b6416d854d83620ad22a3c547140e105c5064547884a107c62a429786160a5c1a34423884610a4500452381de03a41f64515a05a140a288c3110d8d0f9e26883e7134a1bcc4d143e789a2132c4cf83e701ba1b9c4cd43bf8bc20efa26ec6e70f1107b618c81ec87e70c9c1f9408d807a0232019c03300e5134e02f8740898b017c5d941a9860a06a2260c5570f9112ae182812c85730b6415c44a9893e122c1c544a38976102a241c45b053111fe055854c881f12ec261840e88df164429e40d781ae034406c8e8885c714841c5429785c60b6414b445d80a220fa1f2c16307c9104e3fa909687ef12ec261840887cf133c26889a687cb059c0ff43dd8ac217ca1eac5c900050c7e18f8a0887a7156485c43b9899e132c61f43ad8cfa1a0c622438789a213342658a6686db3a2c75980d71d750a4e1898292856312bc1584365854a1a9c589433989d60fa2194c16302ca0712181c16306050c7e20b8a0e8613133c26884cd14e10c1e26784d1099629da181c16503810be62af836e82731d3c09c42f185460f5a16bc6370ac619aa169c38b0a5a0d5a159c52d0a4219aa158c4b308110abe212841f17790aa614c863703ba1302140c12b224e0eaa137c4e708dd087e04485d311c6081a10dc4f9107a1dec3699167043506ae04485d3035505860a88161002a26f20b0c15104de058400a89e7143a087c36b8a21062205344d689a1050227bc0b78a1302561d0c7ff83ab0916285a06dc5fb09f204641398329047e04040e688410ea2036a10fc335068e0c4410f426f82c200548c9831102a209ba0b0c01504d2051c4d684f90232098c4e6825d13b607341968a1d0bf6279c17f823902c227bc13982d70f461c0c3ab884701b71df436980db043505861348015143a0584140c6dd143d058611c801504d209744ed89e704c6273417f8a1d0bf607340a389ad023213e4198816105020c440b78a13029a04ac4d04161865a1d0c3a281610f350a0600a826f943a087e36b8a20842b09cc080410d8aca19b2053c10d014e301a086c645021900a607c80290a790096012801f018500a610a8029018507b62f3865b0d8d066619382b0825f198c14c4127822e0acc251812e81670ca405940a9865a0fda00ac0150152073a086c64317f9005600a80a9029a2c6a07fc311068d0376188816e815302a43c480fe815303fc09b80a901ba005414080a9024e03fc37281990366194c32d919f067a30940f683d50bc6043423b41ed826e300c13982f9130225f40d986530cb60c8c1a087a71ffe1e340a08acf0aa218040528f9f04621b447fe41998dca095c1918c25172206643d38fff02822b3c1d5869481b70ab409c40a9824e03fc00a82810dca06cc329865b066e046c35d831b203e467c4c080a901b607b42f1837b23ad07b619b819f051a071c1788bf5045d036e63685c9066e067c11c8257172217bc04385c103ae08dc0528141159e15443a887550eea1cc40f680db02d6106c2b9412781fe04dc093821f01bb1b9406e421f802a03fc37284a9064604dc1378c0281bb0374601412781fe0cf400a80c50502087c0d986530cb6467c19e81270dca2f4c15485e3051a11da154c97d233e172418d8323051a2e440948c6d010e47843b98fff07ee0504567426f82820be45e98acf11620d0210fd19f063613b4434826c843b0eac40141a18b1a3d720b0c8410efa1b4c33a81608203073417f870281ff005414082a904de23a455b895112aa467c0d9855d0ca6040407f85e304ae14f4086c5a90346071a07fcab7065e467c0d9855d0ca604040868c11063605bc61c84f9189217240628b7307aa068461985ef01fe17042e180a5043a134c62041a192a225548cf831b09da04a40d185a9026e04c407181c4821b0c6c0b78c390366194c55b895112aa467c2ae819f066e02a40d08601021906866198c490b922dcc1ea85ef01fe17040eb901c82030cbc624895112aa2edc0d08101043e07340ca8b730bc614f42d482ae843b13f410e8364855f071c0fb81c48553050400a428d8b52069c0e342819e2e09be0a680148427084c6388b950ba6324a109c2130b9e0aa2109c5d51721084618c89f483df158c33841e382fe072207ec5610bd503e601380210185029e3238c7e802b03e405380fd0422005418c88908397096481f40fd8a2203e607c80fd055d04f613d82b6824f25543728980821b095c0cf8337204503f609f80a681f3029c00a830d03c9029e00a81370396029c51c8b010cce2a3c18085510ea21d141ee80f903a21d9a07cca39026e2c041808a8f0cce15443a8874507ba005418680f90a21029e07e872d01fa21b407e80a7002a043419683f70ea21d1409b81d1027a03b41698301024d04f663786dd18d904360e5881b01fb029c0e58015018a03f40ac8a2b0b7e0c64131919314b6) (ReplayFast.packedGroup 6 0x1ad411a817f0d0a14f211ac57b02ba08d40c98e6d0a7e15843198e65227216f41fc8e688d6b010c67c80c707f634b234bc6a501451a460df8dc5225e1dbc15e86750d7a1aec2b386670d0a06bc13e80a30d361a263508e6d08b619aa342c1bf1b8a01440fa8cf9005e01ac06380d51a5a39441fd83fd0b2500b600286d1005918f672a850f87f634c21bacdc11b7236f428e8dc8805b001403f801105de0ba415a837500b6143c2a08d89005a3722287c6a70ada16743fb87f10a1e0e84897863d1b99143e353850f00a21cfa287cd71054e30a424f8c1886eb1a9c2b6805b06ea37246b88dcd0a821874027863d0b421fdc3ff8f39057a070c167850e8c7b0e7c1cc850f870236f21bac05b0d4e15b402887b90fe21fdc0168d8d1b12439430e839f07320e046bf405b8d7e1aec1ba402d80a21ee43f887f70ede0af4353856d014609f402d873f00e22dac872853f005a064c0fb81f519f9016e35380a304fa01443dc876f057a0b3c1c683a10732016c1c08e2d1eae116c6b190b71d010e062c486670d2d016e33a84bb097e11e470e8f570892116c3424011837e330c6558ca50ae21a9c008805b06fe332c2c48cbb08ce143a02dd0d30fe21fdc02d86a70ae220fc2ce838d0a8a150c65b8ccf08b63d5a1bfc6bf0d76181c663837583ee23ea008d0d30fe21fdc2b886bf0d7a058c3338cb70a8a3e04317859d073632ec65f83530a7a1584663860707f2332a002c07f037e0bbc17482b50d7a0014008829f19a5004635e80111baa0a7e2c6829e80230144008858d1ce236448ba876f057a0b3c71a8375071a3d5c22d8706859f0e7c7c3401180a20d4c35f86bd02c6199c29e853f0aca0b3c1bf829f1b223a1c356801086ff1af41bf42cf8d7a0b3c1bfc29f1ce10b3e35e839f1c6a0a7e23a8698800b01fc0df82ef05d20ad435e82cf0cce0014397872d0c6a1a6431e84610a1e066e1cc839f1c39001674f86bd053e00146618cab19a632dc15186910a8a1a6c0cd4005853e00141c0429f8d7a36146c88d7f1af618f434c869108c21a6c1bf90df0c5d001615180050f4a45d471e40058d7a1db43b7829f057a00140388461006a1a6471a43818d7a37146de8dd51b721a442a280350d3620ca167ce9f00fe06fc17782e9056a15a41678dc5195636f46ea839907021c5415e8f390ffe0dfc8b484611ba21acc3494381873201c40188d42859f3a7c03f81bf059e161c7388cd31b2239341cc91750ede0af41bac071006235aa167ce9f00fe06fc17782e9056a164c16782a3194a36146bf839906ea1a4c874838086eb35fc1cc85210ad21af435d84610d120dfc3dd87c120621ffc8b48d8f0cd6116c2248d7b0a8a445a167c569037e1c743b787c1059e118435a8d7f06ea354a35ac37f0a1e0e646c283751ab5143e652837519410b3e2b4871d0fe21fdc3b68d0f0ed212e429081bf0d7e1aec349869b0a1e0b3c10482570bda1ad43628cc31996331c384c5410c0e167235ac5690d6a330c8728cc68d6b14842b488370d6a0b32287c69b0a4238f472282cd04fa41a465d838d1eda0e7c71c8e1d008e06bc4a583730d66076472083c11c92181c361850e859f1a4c2b4871d0fe21fdc3b68d0f037e0b3c1c046c587320b3431a827d035d1ad613e802d03250e0634d8ca51b0a36341cc9068859f0b3c1c69156859f1a4c34d86bb07021ad46658e6907320b3c36d8c1a8d6b1aec2fd8c2b07ee1b642858c2487031aec5d686d7176101fe17782e9056a0bcc25d86bb097e071c35a807f0ad216a42bf8583045e11e41c08e191baa37e46c88e85054608345d786d517610e0674f82e905de0ad4362838105e60ba41178de11b7a3914152820d0e110e0617982e9045e0e046b88dcd054e119c38485fb18410e063dc82a50ede1f041c08d8d0e1208346ba4709975e19ec5d446c585e60ba411782ef056a37646da8d771c02384415684670d89022e17082e9068e0bbc15a87091c0101fe0b182ef05d20ad40e3855b0d6a1afc35e82e1097612fc333853d06a611e438986b70b5e0d1c385872d0e5e01fc700808b1bc101fe39283931af637f4718846700fd1c966598ca5054a119c49c4713838e12ec25f835308f20bbc17482b50e261c2c39687250e5f334c72683931c691c9639282a5055a35da396ccab1b7a0e4c6dc471386a60bbc17482b505c20e341da8711068e1c4c6d98d711baa0cfc15389348e2712ec25f835308f21c4c1528725927219ec4a047139bf2364473082a30c5a24f2388cdb51aee38043f08e188e1712ec25f835308f20bbc17482b5126e25a43418e191baa0a8c6c846b58d7a160435a86908e130bcc174822f1bc236f46bf8e450546083419f8ba28e0f35ac85b8e868d0b18f43428d711b7a350c6e882a708ce0a245f046858d4e0a943428d8f1a7a35fc2a182890c66208c83a46858d4e45d43b687df0d0a119c72490b71aa51a1615286bb06ea308c5f086850c82359a362c20d17511a5e1fc8e208d17370402f8e388cdb1afc35e81630cce14f4712856503be39b2333c6bf0d7a058c1a885670a7919862d185090c5639d44088e588ca71afc17982e90ca636d46fe857122264414708862b0b1218148228e048ca70d4c35f84c30d7a0bd425d84b502c6194c0d0853d0ad216243308e2d1c6a1a9c28446618a8a444c2d086a71d09)) (q (ReplayFast.packedGroup 6 0x2c03885690cce058c0c183a3082a1afc35e82e105d215b41d380d90856158429e83531c020edc342442b9c1a0d7473c43a7801600140dc86bf09860bd425d84b502c60e9a1d1c00b000a06e435f84c305ea12ec25a8163074618ac2b683a79bc237e46f683530ac206821d1c00b000a06e40dd86bd1bd238f4732861906a615843188e688307060c312861d1bd1060e2618415096a17241f485690d7e1af41af83c703060e9c29e83530d610d7e6fe8e251bba38c406c835d8d5a06fe8f985a28307130c20a84b50b920fa42868517006a0f1c7a787b10f6640c440387d1103e1fe42eb81bf0ada168c34d81831c923a1c23a87328307190c3228182837f37a406c842a83071464286864f17ee2fbc34d867908fa1ccc73886ad1c3101c60058005037206ec35f84c30d7a12d40b18cc3196632bc65d83530b220194333853d196e14fc2b0856502fe060c6638ccf0c3e1ab42d187f90fee12e4818880d00e2332c1fc8cbf07d20f1c1ae81bf062a175a0dfc6bb037e12a463b41bf8c9217345b24071995e330c663861f196e130c25a86bb0ad616f40388cbf07d20f1c5fd8c750c920d72038c3fb2316327202ec03b0161002e03880050376002c661856f037232bc0df8cb70a8a20b40058ca500e200140dd800b1986017479541bf800a0de435f84c30d7a12ec1a8856721021024034c00503720b8417783af00d101c600281bb0016330c1bc81b905c20bbc1c683911eda32dc65f806980e23d5a005c379000a06e40dd82e105de002c034838d072e18d47ab8e5100e3116c14c845880d300140dd800b00a601a43e1871f00e200c46ad406980d2199c2b4914880d301a400281b90376002c6f48e0900a6389401a80710e2a1c6c79c8d0f037e192c73441bf80a61af42c590871e5a15e42308e710e761a62034c0050376002c029869b00d215a42bc86671ce23894399803508c21cdc03840698d3600140dd800b1c12014c03485650ace39b471286a1006a0d7a034c69b000a06ec0058e0900a601a47128035037e39b4350835f9ce21ccc2308f4c837f00d400281bb0d7e1af435d810d0cd605ec22480710e2e40c42f2835f1cca0f042f940698d3600140dd8e090d7a1aec333858f0d1239c2005c053000a06e435f86bd0ade0e642ee83510ace199c840858f00d20e8c8b4800b0d4e06fc743400b8d7e1aec87285a30e721cfc2848e59001639d239fc6bf0d7637b40058de48e7318ac3088df080d300142ee86670b1e1afc35e856706a242041cc856f00a606e46ec8e111c32184c034915c8e2300d43fc87ff20620af4058806f0782031406980cd19d2027468e45dd8e7200140dc873f0e2237d41cc80530c521772388c545006a014c35e86bb0aca0b3c41987170d3640c433584490e211cfe1cc856f00a6421c3e1871f00e200c46a74739873215bc02990e121f11cce35e858f0d1d1cc606c91f28e4b1afc35d862b0c3e32fc0058cc68e27163423a868e8e2315141cf91168e1707ec2f947079bca4434113870688b311640d747079cb238e42028d2888b3011c17982e108b11bfe2a085431cf2397428e8e488dd7409430046c58b3e1fcc47e45bf8e2a0af479c87ff0b7e168c230869b0d251a4633385930a3a39d222cc4591296080a107ccc31c4a00d46e28de91c7a18d42be86910d8a34b410780cd0ede0af447e46c5806a446c06c83fd1ca11a466e28de9233a39a2306c1d90cce159c0288de90b1239a43488cf903f647dc7328e510c1a03640af46918cce162473481d900a237a417982e100fa034c101815f0a3a1864728468da1ba16fa342c3470d1913de35f86bd06a613da070c04303ea038404e43a38732014c87443818d7e130c17a84bb096a38d470e8353034108d6017803119b106fe2b386bd0d76116c7ab866b075e1a6c7308d6b0c4e00c486385a280ff1a9c868912e80ef199c2b383510d7e130c17a84bb096a058c0d0858900ee3a1430380f280ef199c2c480771cea37342a080510e7e0e347ab845b1ac61bfc740407786b2181c30883751caa0e8c7ab845b1abe1bfc73c40698d761a6c34f8e1508b60aca016c6bf0c0a082403b400585d20bbc15a807f037e00146598db51c1201442b8802d1c320e040348dfd0552151435e91050b421a6c02d8817046a3832154c7ff057a0b3a034ccb3037e38241c080510d7e130c17a84bb096a058c1a885670342380487486670b0e384425d816306a212d435f84c305ea159c0d08e01008e32cc0df8e09070215c435e86bb00d23854154817b03ee0434706869b21c901a62b8854300d2167c702860712963832154c1af05c21aec17786b308b60aa21c0c39f073237f4700858d0ccd00b60028cb31b6a01446bb807f037e382417082ef21a61dbc15e802d07020e341cf8dfd035e15ee2418f5687031ebc6a5402d80fe06fc0028e091b6a35dc86987f10fee15c465981f7005a38341d0916c805b01fc0df80051c1236d46bb90d30fe21fdc3b490310ae232cc0fb81f51c1a33a40168dfd0af60e341cc8f571c02116c1c08e151c221a7c384457b8a8236d46bb90d30fe21fdc33a85710e22167c1c082358c0e3842016c02f0a821baa008c3cd1e9d001603f81bf0d7e1af40b180050cea00440168dc500a244bc3b4876f057a1a447128349006a01c40358635073a0d4c728869704fa) (q (ReplayFast.packedGroup 6 0x1fc4127809d0b7a181c2ed409d86f2001404e8e5500721c1a04ec51d0a1d01ee1ba8dcd0b7a181c0d6870880e3001471080711c6202746dc911503620a841fc846108ea38b471a856b00f618cc3fe409d8ae20fe4716807b0fee1fc412783a280f71674384861300f338a402d8ddc80e30d4c1bc86bf0d7a058c2b283a70a7a0e046fe8db907f215a403f860f1c5901a6007835306f20e3400286bf09860bd417084bb05d212d417781630a7e15041d381a106ea01a41c08e2900b60adc6fe83471bba0a9419f8b0480d33d5c22d86fe80ab003c03a838d000a330c65b86691eae01542a185970b32333c3318b4c80ab058c0078cb70ace0e9c65586670b12332c25d8353096a1afc26182f50342334c002866904fa0e3403a8cc300d232fc02a88091a1e32cc35382a5059901a61c68f570892199c2b480050cd209f4308845b199e1a7c319864f21261fe42ce40558cce1624665901b078200140da81d90ace01d466182f305c214748f78203198e0dfc8ad400f82c61af435f8353001e14f42c48569097612d426182f503420e9c034839b073e151400282f305d232fc6558cd319960e241fd8237193a085c02b8055195e184c8868af30fe219ec8af405586fe016c66385bd1029012e6658cab05e60ba41178071195d003e034839b073e0e3465f85650ac215141a482e905de0fec007804b00ca32946558cc7199e32742b883f9199616f410b805519a60ad4004405582ba18cc156851f0ee20672007c521071611841fc83fb0aca15842a28349198e333c64e8ccb08ea329466980550d3e18cc00782a7196501a603a8069198501d60b1855b09ed01a61ce803500d23942038c20d15d501a61c6800b9c12001435e82e90d760bbc6c2804f06d2371415a82a3001239c4897876f057a01ac35a800b0d361a8433d8e6d161a1594240866a80171aec0028b151626028c24b827d161646ec3248e6c80131af414f400585e60ba41778005037606e4004838d001616440d8866700e201d4661839d00d2394203ac38d03620bcc17482ef073e0e6c0348cbe80e30e340d882f305d20bbc65b8e2507423884034d04508ea01e2005c009001600140dd8cbb1c7a0e841cf8e3900d23872004c00b000a06ec03880751c0238f4004807b013a15941ae8e48813b01ec00481fb000a06ec00580751c7a060c71c81b91bc201c404e879d1c89027635f86bd210221f421c896a80f700240c1800b00ea38e400281b91bc206ec71e86bf0d7a1aec30f86131c8239142b085eb0c6210d4218886a8013060c00580751c7200140dc8de1037638f403886bf0d76034c67880090c3e39042b083e10bd5002603a800b000a06e403881bb1c7a38040fd807b00120dac04e85a30ffe0af422c8d7e813b1af435d869b0d5a0434724400980ea002c0388005037237840698cf10086033469280c503f606ec71e8545006a064c855809d04fa048c1e08d531e9e1ecc3db903b0e3e041400482ce80f701d40058071000a06e46f080d319e2010c0668d25018a07ec0dd8e3d0a8a380401a856502fe392404e86ad07820f6c2d1407583f6060c0388005037206ec17784bf02c60d4c03283a70ac215940bf818500ea03ec6f480d3019a33e403d8d2c81f70d4c0df82a901a6033407d85170a1a381207dc2ef097e341469c807b80f603ea28bc6ad0b461fe43ff9031057a077c69e8459809e0b3a154cdd91bea35d4356804f0552168a0dfc4591bda06fc6f24459819a187c31e407582c600141d385650ac2060c03881b9037601d46f48dd91bea37b46f2835d037f181c1fc8df080eb058c00283a7030a05fc2b2856103f6060c03881bb037e145c22c80748a2f00140dd807103f616441a980351b0a013c0378717206219b46ad407580ea14366bb804f0e22444c1fc8e1080eb0d7403a82bd0ffe444c1fc8e80837f39447028e5d1caa1ab430f81be88b3187c30983f91ce907ee0fd818300e2002c00281b90376058c70e8e211bfa38946ee83a70ac215947148e310c3e1ab42d187ff057a01d406683a387f634820fdc183001600140b18567074e01a471c418380e2002c00281b90376058c0c18565074e380471e8de101b218ac0fd8e1d0cce163c72686a7037d07ee0b18005030615941d3800b074639040dd8e3d0372378403880d90d7e1aec22c83c1079217cc0fd8cf088b3151401a86fb1e9d0e8e00281bb0016058c0c18565074e38f40dc8de10c56105426184b50b920e8c1f483b71c3a0f1c62a43a380e200140dc800b02c6060c2b283a71bc203640dd8e3d0cce15a48f98794830701c400281b90376058c0c183a308b216441d386670a7e11bc30e859f0ff21ffc81882bd0856377406c807488df37a47128d8501b200d41e3804f0fcd11661d185c9030601c40058005037206ec7008e3d08b23782215c03522fd0e8e0c18071001600140dc8163074610ac2b383a71c02378472480d923e645a2215c3a3030601c400281b9085615847068ded08b31cc4328442b8746060c038800b000a06e435f86bb02c60e9c7008de11c9238743159169006a0b143fc8cf120623c8c1e0870b1c810e9e35f86bd06a611ba1d1c00b000a06ec35f86bd02c638f473283530b220e9a0c1c071001600140dc81bb0d7e1af40b185690cce060c1d18e3d1cca0d4c1d3c5610a790e8e00281bb0372) (ReplayFast.packedGroup 6 0x3ca0ddc4490ade189c88c41b98ade187488241ad800a39e40c38d0482bb156c007800502ba061c1d88cc71bda014c01a911701b219ca0cecb39118e2cbc29e86430b4e2cda0cdc6bb0d862cb2008c03b002106561a3833f00ba2c5c24c8b1e8323467473a415d8ab61afc35d85eb19f901e670a8005118e1afc35e82e905de058c2ad853d0b0a160415b8dd11d0e0a94584405980b200046ab8191025e003c00284b5097e112422f856502ba01e46ad4191800a0f1c1e48d5f030e33620aec6b716462cdc23e8b3122aa19ec6b540798d7e1aec2b7807919b20b1430e85eb1abd01e62a2800f000a061c1d88d5f1a8e0f1c8b2879480b300040978d5700b2352c00286bd05c20ba435d80790cd61a6c35b8d5b0c4e0b2466c83b11a8e0d1c19f8b1c80f300046ab8379001e001435f86bd05c21aec17781631ace0a640ce81910036010c29e8ca1076e3364092857f1ac5016600282e1096a1aec17784bf0ac215940ee8d5f1ace117c1e38b2f1672192457e400180b2000400286bb00f21aa45a8808b8dae2d3203cc0010d3601642a1856f001e16843fb8f3900f2014c7954079832a126402c80010c7e001417082e90d7601741a3805b070a0c545a7405d8cde017202cc08b00023824712863f000a0b8425a82ef097e0a6422f8d5b0512237a000c001011639b435d85650d7a016473886b30cd6057473280051c4a003c26184b500f237a41d88cf907e20f3459b86d5167101e611c8e0905c20ba403c415d9c12003c00282e105d2016c6f4807983360d1c246815c8003016400282e105d200042a285a500f238d46fe82390d660d1c357833f163d00060dc87f90fee1ffc8188f39057a00047188ccf0ade0aaa000cf3900b2003c0008d4f196e014c3d740018aca003c35e86bb035a19ac224836300023caa0d6c6b3035a334a0dcc56f001e167c36e85a0835b014c167419d965a2c943248afa833737a470482e105d21aec1a3833f00b9057619f8b1680bb2c6c36c8b2080b31b44045800500b23894734805d1cca05746f4810d1b8a06540cd8dc50cea0ba41778e09056e0a94588419b998600d42a5800f0336173c7a787ad0fe244bc704419b8d761b94371849b0ae6313421e82670425065600786bb032a1b5c371850b18b5065600786bb18be1b642858c5682bb022c712805d1cca003c00286bf0d7a1aec311815d1b8a1044696819512d6317c84086c30aca39b20cac6bb087210dc66180cd144a1b6450e415d8472022c1bc8195041d017600780050d7e1aec0c385610bd633e41e0803b02ba01747a7415d801e382435285131b09017600787ad1e72070c6c240598da215e400780050d7e1aec35180591c5a151402e8e75030e158402d85eb1a0237c41e0803b0c52460c7a7405d8a8a1a8c2bc800f0c36166c3fb8f390386363202cc6a30af2003c1fe80590f761f0481887ff00ba0574314859b0a8206720aec3fd00b21f043ff86a30af2003c03c860102b9017600780050d7e1aec0c3856100b617ac0cd83c10c52339402e8ddc80b3003c795805300b232720cecd311c5201642a290f48337003c00286bf0d76061c2b085eb209e10c462f86d918ad057600780050d7e1aec03c815d1bba346402c8f2b0f761f0481887ff0b36186c6f681870ac217ac67283c100b90576007805b021a34546e480590c3643d2086c6bf0446216203cc5450a8201e2073c2ef0531022e1da800f000a022c073815d00b604342fe843f02aa1aec0cd8c5f0db630ba0cdc6090da203ca0aec0050ab6048c00782f305d21b2c117815c831b1b446fc415d965217ec57740e7811600142ad812301ce37c4007800505e60ba4365822f13722bbc1228b2881cf022c08689668117039c25d8379000a156c091881c80e3169c29e400f800a0e3400780710ab6022c80d80950e5e048c0ae86d11995061635f86bb0bd505761c6808b20360614038800f000a156c091809502ba1cba0c2c38d0116406c0078071000a156c04a872f0246060e3688e4482bb0e4c3688e2c824715fc2da410d800a130c25a805b088a0fc2045c071001e0e340868f57000a156c04a812f0a16057435b869b0e5e1afc26186bd05c212d417781630532202c0c68813003607641f8853d0d9617fc2b4857f0e5a3a7c04581830726048c67680d31bb9060e6508ca5199e03d4269415d897612fc23c84a0825f001426184b507d6061c1f44123872638b46ee861702bd0436038838d000a16e40388005096a12fc08686692245043617082ef025d01c6038800f071a001417082ef0c6a15ec3344071801e0e3400280710cd23d5c03882e105de120a038c19b19760e4465b40558146406a007c00f00a901a61068af6801f003c03a8353000a1afc26182f5097612d40b180691c4a159c33483a7034237140388e7081f701d40b18567074e3714002860d0369028e00284c3096a00e42e183ee80e309f434b8e0880d3003c1c683a100d201c404e8f570d4612ec1a98163096a1afc26182f50ace068422d86a91d0d027634d86bd00f61c4c71a407b8d4e37f2038c07506a60de400286bf09860bd425d84b502c601c40da85670cd2199c80d8f5703b20e9c0d0827d0ad216241e0844900f6027472c8e850d22116c74086330c9e424c3fc90d6813b199c2b4844b00a2406c1e08005036a07643fc87f70972))))) (q (q (q (ReplayFast.packedGroup 6 0x254720818719e20f24591409580023874045800b082a0edc097800f000a0f1c591408b8022000470e803500161054097800f02c6156c01d8e410a960f1c7a787b1100e02540ec80b11c8a188404540b18c16456a04ac0011c3a002c01d8e41078e004401a800f0a963d3c3d687f10ab6001435f86bd02c646dc00d853d0b0216147268dbd225e3802045c6bf0d7a15fc4b9853c8077002c20a812f03f5004601d8001002100ee0058415025e00ec0fd8cc680ff0d4c35f86bd02c638a471685610b1214f202dd00d00870884207403b801610540978005198606b465b400b800200ec0058cc3002301d465d400b80760044000800b1c7a156c0008005076a025409181831c99002e01d80751c4a004403a80350752002a01dc0110076003c00286bb16522d3c36c86d5011612645a3403b8c3600ea01bc051006d00ee00080431c3a390465d8005030e33c401d807f1c7a016c6f08561001e1af406980bf222639140fd810d078236f4058815da0f223f2086c6310862230205fc005030e33c400791c080ff016c6f08005030e33c42b0800f0d7e1aec0c283c111f6076465d807f1b7a10c4365407f81a6014447e87170e2a1c8c3f882cb044e34941fe8e448087003c00286bf0d7a058c1a980750086389473281870ac2016c67c83a70a7a37a401d8dc50ad21624734820d1986019e069805123b5010e1fc82e905de010c02d8e7507521b4407984750a9a0022021c04300cd01ee22c8d8880cf000400781631c5238b46ee8561074e0e046dc807b1052014465b4043801e058c02180670cb615841d3865280cf003c6f8856b00cd010e1a986bf09860bd425d84b502c6010c6f88ded0ac206840c640438fee1fc40b180431cea15841d38dcd221a0fec69a4043801e001430983a91651004635f86bb025e057402181d91c42000471c80751ca215141a48353001e001435f84c305ea12ec25a816300fe397408680111cb216f4303856b017e1fe43fb84b90bb2234c37e86330c8239845818189034100460008e3900ea394403f8e5d021a010c7108545001e1afc2c4818b0c3e18146f281f5044633d46e086eb0021062e0008e3900ea394403f8e5d021a388400785a30ff240c40ef8d5680ff000471c80751ca20d4c71086bf09861af417a84bb096a058c2b283a7034214f42b485891cb2181c7308dc10a8a381403f8cbe808738840008e3900ea39442a2812f001e001435d8163008633d40c58e55079a004481887f9031e39742b283a716722b8c6e085d105a1063e71083cd0d861aec59c418b8d7e1aec1ee410d8d5a3812021c0050086063c0c582e105de077207ecdc50d5e36d203cc4c3094500fe35f86bb0ac207dc2f9402da42a1fea000c001007e04bc35f86bb005a03f4714402d800200fc710800f000a00b4712861d165200b40008379076d00b601f8001025e003c00286bf0d7a1aec0b1855b00f200b471a85810a7a237446385cf11ad01e61bc86bf0d7a230429e80718afe0fda016c55b000200fc710800f000a1afc35e816300e2016430586251c5a37742bf810d005a36e2038c005001e00fc2ad869b0b6619f433d868d1b71016646b8071169900fe000812f0696003c00286bf0d7a1aec0b18059007e01e42a581950ab6066c1e38b231672231c4618f4f0a7a1eb42b485a70afe160459b8b350c16172c74286770df9066e0ca855b00f2152c02c803f000204bc007800502c6066c0ce844906c61edc38f90fb197d067635e86bb0d6e19aa0cdc6bf0d7a12d435d84bf08be39740cd844d033a2cfc2e78b3c832b01e402c803f000204bc0078005096a1aec25f81950aca117c0dd856f037239742268b3f165e173c88c41b9a2fe40940dc41bb9ca239b41e3844d165d065603c854b00b200fc000812f0696003c00286bf0d7a1aec0b181951ca20f1c59c88c711863d3c59a85cb0a7a1eb430585690fe239a437e90810b0e3714738868120e9065603c8001025e00140ca81ad878e187459a41958ade01e42a58059007e0004097834b001e001435f86bd0d76058c0d683b1032a33d430383cd0022396459c88c711861eb481885cb0a7a1fe437e85870c5e19dc73041ad8ade01e402c8001001e001435e82e105d21aec6f2861f16524464224844d1cba19ac24c805d868e01720cac54b0ade167c3fc903122fe004467a4079800204bc35f86bb00f2057607e8e5480f30164000812f037606540df8079035a153c22681fb02ba39920fdc6bf0d7603f203cc00507922cbc22680791cd906fe000812f0376065402c80050ade06fc1e482c5165e18ac2268df500b639e20dfc059000204bc0dd81950b2a0de40078005035a11341db8b24832b003c00286bd05c20ba435d85650cd61a6c35b81bf059207ec7068cfd076206546f641fb801e001435f82e105d21aec0c385f319d207dc0ca8ce4837f003c00286bf05c20ba435d8e651c1217cc0fb81951bd106ee02c8001025e003c00284b5097e117c0dd821303f606fc5918493166d06fe25d84c306f2102425d84c3000a003c1bc821303f6102c20881bf0926123c10741bf800a0ba417781bf168a19d434182b71625084e23e847b1646083e88f8b2683f715941bc80050d7e130c35e84bb05d20bbc0df86750cf6232433e8b0d056e420420441c3a1020fda0dfc5650d7e1aec2f58e6522aa) (ReplayFast.packedGroup 6 0x42540034043915602ac492403f8dc61b9c4ad403b8a6a14bc2938539007611dc36b898880771b8c36c899280731384906402d89f60f7a008c39f1061003e290852b0bdd0026063806a800b1b645a84001800a000433482e105de00241d7857a80130024008800f1cb900460008567000a1af417082e90d76116c3358f5723f61264051805c801f0004002866905c20bbc31f829880171b645a7400980720004333856706a2001435f84c305ea12ec17484b505de058c0088009197632cc1d381a10b1232ac15b8cd3054a012a004c0110072001400081b503b2199c2b38351001e1afc35e8065001216142c890810b1e38f46f08e011c8a1ce472686a7005a1422004c01100ca00e40028001036a0764333800901f638f46f08dbd0afe01442ea8e44801300440328039001200043338569001e001401d8187001633c46f08e011b7a00bc315806700a220fc1068e4d0b0e3912005c59500ca002400086670ad200140da81d90ace011c1a8800f0d7e130c17a84bb096a058c0d085890e72002c11a803f1bb238440458db4807f00fc6d98dd50d4e4704330403f80a220fc6fc815f1d0900ee0028001036a07643338e411bda38346e4858900ee01440af8e748073002420a80010cce001401d80550b86028c01c91fb198e33f401f81251ce900fe70682e905de15fc2c585871cca124c6e482b706ca03ca01dc379082a1afc00083510d7a159c0e180010cce159c01d803f195e1c9430c8cc30afe332a01fc03b0012003c0028065007e18ac30c80431cea37340c380b500b5010e0008667001e00142bf8e651b8a061c05a8cf8807f019400480010cce15a4002800f1bda061c8d88ce4807700240008667000a00ec021803f1bda37a40c3857f19ca04946f8403f801e0004333803b008601940048569000a00fc2bf8e65030e08d4847403f8012001401f8065001200043338567000a003c35f86bd02c6467473a8e69030e160402d8e85005e131402c8b2880870de420a8071198500ee007803b008632bc655919d1995010e2ca83790002199c2c98009000a003c029804300be0194037802f00b6061c0c88dec80cb002400280d901aa37b40c38ce480bf1c542e985be80b733948ce8d0080870024002803f9b9237340c3812519c100ee00480010cce001400785870076014c01f8dc91b6637540c380d9046a01bc15e87ff0b461a9c6da403f8002014c33385870012003c021803f1bf220fc6ec403f80a6003c06c803f11f9010e0028031046a061c6af403f801e419a01dc0010cce161c0078cab19a6017c41f8cb28013105400086670ad2159c0078005098612ec0b18009002200ec661861d0a8200fc65d84090b1645c4655403f995e0bcc17483a70b1232ac665822f00d100ee00084150cce01d40384037883e31ca008c001082a028c8fd849500a9002e67c8ce11a1211746744009882a000400280110012028c8fd848d0c421aec5a786d9168d002600086670016162c00883a50ad2003c004861d0a82167c3fb8f39006e03646f087651b6500de004861d0002001400881b50b920bcc1708203082a0e9403c80df137d002600280010cce002c2c3858b00220e941d98009001e38f46f48dc51ce218945a1868321fd002e0008011074a002a008c2e100023d5c22d800501ce19a2005c41507ed0026000848909023d5a000c0050016105400080090d9e019402d8163000200241d3853f007601d4008800b001e11bc0b1800100120e9c2b28005007600440058415025e003c35d861d006e10ac81887f9007e37d42d186ad1bb100fe1e380350c3a036459c86d9085d00de005803b0c3a058c0008009074e159403a8011001e0d7a004c03b000201d4008800b001e002401b861d0a8200fc6ee8db904160144690882f080a38b201fc00b0076003c008800100ea002401b861d085640c43fc82d10ca636ca01bce251bd2371401a854b078e03640ae8f4e801300ec00080750022002c00780091c4a00d42a583c71e9e1ec43e89179000201d4008800b082a04bc06780d51a5a038467c4009807600440058415025e003c00286bf0c3a150401f8db90ae2014416880370fee08243f8871d00120f2c67683b101c21484690824f0c0a38b2004c2a10002002c20a812f001e00145918009013a38d459b8683090e2cc201fc00f002200ec005861d085640c43fc82d1000201d407e85a28077000403a83530022002c20a812f001e1afc35e8163007e00ec7148e65006a0f242a28cfd008639d42c4853d0aca39e403f8dc900a202546f680e11a62033c03d40958ae2036431586c480ff00ec0b186bd0d7e00041a980431cea162429e85651cf2004471480350016003c0028065201a10446f68d3101b2013403dc06f0e2e40c40ef8d5e808700ec00080751cca0044005800505e60ba42fb861100f6372436780431bda08cc06c80bd137d010e01d800b000201ec6e480050d9e17dc20a804280f700ec005803f1c520f2467e800100ea39942a28011006a1054097800f00a2477c4178d3101c237b201fc00100161054097800505e60ba40b1807b1c5201fc2b0803f0bee0e9c6ee822f1b720834578407b800201d40058415025e01ec0fd8e6481170834033407b802200d40058415025e3c8c3db871f03f601ec0084001801610540978001001e001470e808b076e)) (q (ReplayFast.packedGroup 6 0x3e62aa84c081cf1b8c59e40c38dc62d32024c0fd0219009e37c86f510e6127443f402186320812003c123018a1aec00c8021000e0c6401380c1203e04741b0811b047204bc131825903a2012408088c51146221c04cc0850185009e0628139068604940a680e6800f031400c802701f2026406081390686001a07cc123018a03e4094815f002a04fc13683030df223520afc0f90246057609889508253048c062815d01f3049409780f904ba1b8c46a40f9824a0d0c35d8311203e04a4062812504d6045407c831109d21b241e28329086214c41fa41298d7614dc294812902720c441a1901f096e17bc8e1415d80ba056209cc12f02631b9c3718956825f048c062804681db0c0407641298606001c0264123824612740aa895d0dba255a041c3170105048e24e8122824b059c0b1831103fa001a08ac11d0d760452091c6e10dca262a080c41f085225ba061c095015616da05ac44100bd028608788bc80eb1bb44ab400780ea001c16c808382d2058c14a4075810601d418180a080eb12741818075010502a636b84768107001c19a80830606228a041c00706660084013833502a2030c08c8331063a020c0918155029a04a409780b5015221fc36f8872816b09cc3a881010169048e08c81510106001c1998021004e0cd406183310032053404c8129024623ac4308125112904a600c80270132239c42e8893024b08f405588be8247054408c8007063a09cc09187510152220c42a80dd024a21c2091c00706620c74098810101ba048a041c0070666009c198831d0032058c4708929120e242442d82ff04e604e406e814d1232223c04c81970106040c09441398666249c36f8155123904c64a18903042a24c2097c93f0dbe24ea094c7431dde076c778412584e6046417f81cd02021e6c3a88743015204ac0a8884a8247001c199833511ce229447088f7111204ac3a18fff0152054442a40b592021b7c47c40758db22332003c075000d028636a88d8800f00640b3802102d2009c05a831101820bdc00180070b921b3405040b5816a0c0c45788db0ba2235205ac0b502ca058c0e0815110a102d6001901f016a0c0c457824b11a902d61878019004e031404c830b02c60c0c05a8ef51df6221c45a88db050e193205ac3030169046e0b38169061a0f941ea82f6822b0cd4188901e81fb1b6c07e410d92c21b5c4ab40fd8dca264207dc6830331039e00c8027013207441c140e18a6e14a40b7826f063217ba06fc7030885030608d86bb0636407a05fc285209a1e4205ac8af0106221a058c17d0381026e11980390459007600e80130135028e0eb83be813b10d47a8405d89da017204bc14f184a05343738c12812b13cc23f407f810619940f84061862e1b2202fc4d70206017a026c8b900971b9446a4047802a21ca021c6ab225100fe18c821103da40cc2f1802a805f17042c4802a801301340178008807713cc09c8502800300040944039800218c2016c00106f500ae000853c80530004015401b8a421a3a000c02d008e00fc0a88147003600a412c8000805300b402380290dc62492014c52f0a6a14e42938029005a011c00d803b082a00e4025403b829a00b4023807f11560cac278804302763ffc3f488a100471344281400180360c348c980010a5e0ccc0e981e500c1006e0a68151007610540168047004601fc47f88a109e2020c00d407f805a025a03cc119065e136201dc15100020d4401d8353029a195c8cd403b8a6a149c2f7802d00020d4c01d82b1238501de1ca83a11d8100b6000850b005901d6170834680df197c14b405389e20cea00dc8a1060a134404e400180fe006c1a983550002014c20584fb008e01bc03a8151007d01be000807f06aa0d4c029840b09f6028c0234053803601fc29785350c0a149c1aa8351080e02f403a833900a617b2000c52f0a6a181403f8077000222ac00d835100f2228401c80a5017a1544037875103a2413c3a284a5132500e603c835306aa0d447ad840b07d613ec049806e8003006c29785350c0a01fc104852706a60d5404a80b109f6138401c840b0b9208a4112800320261aec2f681d9016a18b4000835306a237846cb8ddd064a36ca05ac00106a60d446e0868b1c4238e4039857d0082154c42440b1812a031400d807f008e01bc051c14d007d027628a812c812b14d4297860500fe025424e8096812b0d4c1aa8095017a102c27d80978dc6011a04ac6dd1101006e00d8095093a025c36b86dd132d025e4c986d5131d025600d803a8117119c7b8401b8a6a14bc00d84fb008e12bc302803f0a6a149c1998311238622342f7401b8a5e14d4302807f06aa0d4c20580bd0d76089400d901309c608ac029807701fe056203fc50b008e01fc01d83110a5e14d43028333068e097437188d680ff00fc023407b860a06aa03cc35506a213ac04b83ea80ef0d4c1aa84ff0182102a03ac5350a4e0d541a8865707d60fb4038c4e90bd901be1aa8351007613a40e8865707d5012e025887d083e25ca021c04310f9012e20e804a80d7145409540698a8e1074211406787323b0a032c7cb0fd9017e09587d908a5011e4c080470dca255202ec31b0261016e274873480b3095c09a405584e60b0c33f819880a71aec08d84ed2025014608a8252809710a44374047802a054443b40238dc621f200dc0230036) (q (ReplayFast.packedGroup 6 0x2244077818b033604bc0e8819d02fa13c4094813901ba026463c8bd10472058c04a87510e8a04ac600817b00dd04e60e88501027206340538166833b051c0c5419b829a062a0ccc6e31685065636f86e3191506363718c6882cf1b8c5e8413982ce04e4643418b831a06640c5819483331b940c641958dc2322a0c8c31902dd0636621818d031712740c5418f803e0e2a0c6c6dd18890196266835b0a0601941e8418b81de057c00a41898bce178c015415f8dce057a0c2c65f06f902665e88a7b18d202645664183875a303a0b4cfbb1841058e5798245168504be097815502d204be0b1812f191105a60b18c470dc21274647412d860204b204cc41f013103c627980f10129058e0b481550db605a424e816282ff18fc22a417d8dc629ea0b4c6d911e1059e214871880eb01d4380416588ae17e20b1c6d518890096012835682bf1b8c621415d84b2206209cc429083e31a2098c6e3171d04be3718c8c82531b8c56641278dc61b6464640ef824e03bc4fc86e1093a286a093c15501df285c3718a1881c30c640e8836f05f2158c36340df8ac60dba03ac07501c21b7c371898c80eb049c07080df00ea0d3c1a686d9241e04a43a8874d02a203bc0f88905028e072c45680951255049e093874d025301d407084d1022e0d3c1a684f10959049e06f80dd01c2049c3718976824f01d409580df01c2134408b8349069e0d3427886e30f421f1c497811f0e6a17242748971079e107c0a8887a81bf037c07040e984f61e0a072c07d0b920272070c0e101d2054407080e482470ef41dd412188620d9a06fc6e70dc6256203ac12101be01d409186df029a253c245895e82471b9c090c0df01c20534074c9530dca25fa03ac07501bf038444e86e3113d01d60a58123024e13bc03a814d01be03a409086f110c9048608c834d069e133c3cf87eb029a1bc42818425092a2512074c127029a1b9c4b140df81be0534074812680eb049c03a80df029a03a60a086f11151037e0a088ac80eb049c06f8979110a046426584ef06920d3c1a6879f00ea1e843f587d30a06113c212869d12da127c4ca40df823213bc26780e900ea043c33a81210de205344a680df1259048608c834d069e133c2568759029a1bc44328933012a0482093c0e1130e03840a686db12a5037e1a4834f069a135432480de8247038407281b30c7e0d241a784ef029a049c24b81230996113c3ea87eb0dce21944ac84290a05049e09386f90dee2632093c9590de6257a091c94d0df225da077c6d91109039600a887481c3055407780e101c904868dc890a81c30464077812301c2135c090849d12bd048e07781550922253203ac34f069601d2090c48501de253c1a7834b069a13d433d87dc81d30d3c1a580e881df1b840774115808a4012077c6e501dd01d603a846882270dc41b7801305c5041e1b782f90ac6111a077c49d1319017e323805e81d301d43ed846a81cb052445440e1829e055444c40df9f361f12060c137144102a619181cd05f6037a053c08508fe02ac12285b6810709d43944075869a0d3c3cf4071866e1cf2026c0631f1d012e0538c0518fa192464a40498b5205ec3a580f90226075432a802a808f1b8c36b8c5a805f13ec2198462800f001c017403f800e00fa01ec00709ed00060038000805b001c016402b800e00aa014c0070051009e31c86c8803300f4083400780320c0c091800710a2012c45c815711aa1b8c4664021862e19c200cc0270a6e14a401080190bda099c0244019804e1aec00c804702a604a2023c343068a407a00cc019004e039407785370a6212f40db860504be098402640198042011c01385370a5200642f7837306ee0384133848d02610086038802701d2008404e84e90151008603880470a5200641bb802109ce01d2010c071004201d606080748043470c0104071808e009c2948019087642640748f5102420dca023c071004e04bc291802106860d1404191c28043009c074802101de04e4023402182ce058c0104047a33e049c4ab894911da011c08a8838826304c4474413982a6009a097c0490183009c0ab80a9818214dc29885290a7602a44c240758a6e14c4294853b00e901c601380ef004e054c013807104ce04a60ae8127826214a429b85310a761b9423b407580ea2544239898480e3009c07485370a5201c42f741258112146c10340718a6e14a4038913a824312341bb411592ae254420e8948808f23b444b80891291009e0908047004e0452091c8db0dae2352090c027018101d609086f100e904864b086f9132104560aa804881831b643718990810712d425b901e804f001c041887f004e0d0c37088628107009c1a18007093a21cc3738862804f001c43c8083068a218c00380268107020c35d901f022a001c060884b10ba048443881031a910486003887902de21fc37a86f310c605544394115800e21e4060884b02461aec090886304ba0c4408a826310b6407c4278855096e0cac0e683050d92020c093865d10fe0554092412790ba212c08b816310e204ac0818743237a34fa092c6f310e504860608007067a020c431816502d2217416082c710c221fc090849d02b1048e0038850823b05fc386410781ea041a08dc4d70206114a086c5570aaa111a050c327014100461cd8010812f025c52e4101865a086a07ec305024d) (ReplayFast.packedGroup 6 0x1094281407f839a01662e4807e807f073403f4029985a1b6c62d4007800e00a40a880a88053024c2f484e90139001e003802902a23122015c3e30a6617ba014c145000e00a40a88b72805300a4015815100b602a2015c151000e2132014c007007e00a402c8151000e2c6c00380a917ce00ac608814b14be02e442f402b84be13a40cf9211051a07042d581af0326024401580a30b8217141f8402b827a00aa02cc029000e05445f38bb7029608fc0e68a5f01b617ec60881010e8602c201fc151156d00a60a888e8800f1b9405786e5000e30940148c6d09d202ec16080fb190e1b842458c90800f001c09f86e5005231b427487ab0dca2b3c0038c03029629f43708c91092e31ec09587431ffe15440528059168d001e372802918da13a405680e5159e050c53e8117000e00fa072c6e5015a00a463684e902321eac01f40ad8dca02b4057c145159d02b63728b9117a60734074832105f600a463684e90232052c53e80ad06821e243d58497180631ec09587430e921e6c3bb827f01c902b63728b9101d200a46368119039a0c8417d84e90f4e1ea47ff879b0eea154430180f701ca02b4057816b17e22e4417d80e9039a1dd4072897b018a300c141816d04fe060474a40bb8f56300a003d035017613fc21a81b7000e17d2072c1eb01ca07a2075c4e90bc23fec223835902fd00a619e802881d3090c11d8b90817b403c78f83f2816f482c8a040a980520b7202cc25f026900a60148220807f2f4c5c88c0301523092014c1450296016455b803f00522c6a024c10f02e100a652f80bd0052304447480b7009102f612f8a5f09b62dcc0d484ab0e8602f47ff88e9026a0874608403f8296016452f8c49176e01ec5b9803f163501260748be6807f31245db85fb0296297c0a28ab704ca23a40f6803f182203a40248be681d3064461c80b98502200a01fc191187207b41328319028a2adc27c832f0296297c1468185007e2f9c258812b01d21d0c01581891ffe20f40ea813b0da6080c052867501d60aec7ad81a5095102c6095885e80b3073c0a5814500b202c401486e5159e29f461284dd016e02e460140b78cbe1c82058c25f064605140a584dd0dca2e445678a7d011213e426d84ab0e863ffc301813b014a04d44878c2480b3052c0a284dd0162099402c86e5159e29f45e980b7184a02e460180498cbe01241b582530bc616a413b802a8173064463d82810d2902de17e826500b20c641468185180602dc3a187470f16064401f8c7b096212cc08180e9005606240ea86c70b8e07fc31f85f702d60a44147833f05aa040205bc12b0f9902c619186e5172229f45e981cd0476049407e85c9055901662d581e280930994024402984b6067c13c802900b10126024836a805302e405b80b100510ab608f8c02830301d40c041a996e6022452f405f8882017a09ec337033e00b409e40b381660eaa07dc27301f503f626d808901fa06a2054c23b058209cc05442938526177a08ec3190bce0472155c9ed08523072154cc6b0de631a2152c1f513ad0a7e373820c84031b8c10042998dc6268a14bc6df181105c6341817084f71b645424275883e03c2059c757108a02ca124c1db049109be1258b768107197c041426d97fe0374604426b96ba081c5274267875a19ec60a4263941a48245c242578dbe1b8c639424f8dce27f2120c6e70dc62dd211bc6df0dc62e5a11ac6e70dc62ae2119c50109ba0762117c6e31509082e36f820a84131b7c104422d8dbe1b643718c968457107420f89dc84531b643718bda844f1b7c3718bd8844729b43798a6e840b0c2406e838683b7081406281da800f439c003422183ba3c5a037c00500dd03a634380e880ff0c1403f421b899a132c63242178dc6304a109c6e317d108363718c34840b08145dc824b16ad0816122823d16e9076e12682bf048e2d82003d0a5000d0016002848b02531b8c36f8a2280731b8c4d7400583b6072c094803903a2122c0024129891200e40ed814d03a20ef41868263068e0b9c27e82e909ca0c1c0a3848b0252011c21286df01e2084a01cc0390916030a01cc03903b605340a39047063a0b94106848b1176405405286df041613cc09d87510e8a12041048205025603b410ac6e318c9082e3718ad48073076c280830d041a464c01c848b091210fc105840c84271b645ee40058dbe001201cc0390afe122c85284890b6100e60ed830d041a464c24580c303b6053410690a521ce071c2c5803920920074186820305ca411a107c3270075083624581db04c6030e36f80c2819b3cc47ce80cd1d7500de36f8036841741040dc8583038d06e60e381b9038108263718a82840b1b8c60440478a02011c36c8c5e84031b6463a41fd8dc61b64641400b8dc6002a0fdc6d9178507de3718a9083eb10a420f8bc883bf134403541dd8dce1b643718c5083b71b9c24581d98dbe1b8c62741d79772025455c41c38482294a0dfc429083e29b20ddcf57040106e62ad85b0836b09045e641ad87fe11920d5c6e31429031e7888edf018e3cd201bc429006d0686126824117b106760ce8beb18a6192461e419da1622fb43218be4831b10a420f8c3482fb197c80540679f8e00440338fbc82cf10a45fd416398ee31841ad8c8482731b643718ad682531b6436f8ad881331b643718a2480df0654097818b0622)))) (q (q (ReplayFast.packedGroup 6 0x172403780790dce0004106808700ca02ba000c501001604940ee816f01d61784000802d0092064a016c1a7005a0aea03cc00b0dce2c72037c00b0dce04f2035c1330a02002c0c14023801603ac127400b829a01ac0058311004607940be406b80160c4401181e500fa01ac06e8147039601bc03c80fb023605fc3a287eb09e604ec371849f16f901e603e806b0396002c06e831103ca01bc0bf87450fd6051c03c81f709e604ec3718195093e3152034c49f00d101e6035800b01ba0c440f280e680df002c18884e90d9218fc06e80e7016a122c0cc406b80160c440f280c2804701f40058023041203740a3806b099601bc0df86e314a603c4516406f8016008c104814700fa0c440e886cd021617843718a53145a02543aa877f148a02ac19682ff047a073403c827104e6025c10c8331005a1efa035c6e314e9008e03e800b01d6045c26880db01ba051c049802301da040c09587430e8e1d143eb87eb09e21b8c0358a9d01c62b12035c12b0e863ffc268809501d22d84035806e81db13c408c821501da1d0c7ff847f0dc62b22011c0230302066c371848b1599008e0f887431ffe03ac279809501d2008a049c00b01b6037418881d109d21b2431f8093023602d4245813082371b8c5c6409380160c4427486c90c7e1b342e480db01ba01f404981f10e8e1d143eb87eb023202d4091811b0275048e3718bc1090e2f4208cc6e31799036e03e800b0622089c06d825701da1d0c7ff8095020b051c10540db8d9a07442e48093046d01f60a6800b01d604a406e807d028e00e408c84f105320f9c081812b0e861d1c3a287d70fd6036c09a81430309038e0a1806e81b703ac14c800b01d604a406e807d062213a4364863f016a061203ec0eb0355002e0a680a301d602640a3813909e601f40e5904b00160654100400b81d60264116807d0396412c0f887450fd604e4279800b03fa024609d8047893e011a005c0eb013208b40e5904b03e21d143f584d104fa12040938091008e048c06d80e300160974082407d827213cc26880eb013208a423f87511ffe1d143f480ed03e204b40958201209601f40fe806f0122048c023419b89de008a0cac41f004505fe07681f102fd02462778090828711040a141938916062a0c2c48b01dd060e075815880d713bc03541818852107c562417f82562dfa0bec6e3147503ae0a882330916057c28080eb02a20492075c1510dc60774075817d0106027c0a282350dce012609e8049042d05f63738be881d7125c0a58171028a08d437381dd027a0a04075821682e31b9c530416d8dc6295a058c6e30161059e24b812481d7140409284d1022e13bc09e8441025602d408187430e8e1d1431f87a10fae1fac2288503082a0f0c14f84e9021603ac364802d05b60ae20a1c451230a140a09ec6e3187504ee2658090825f0bac14940a78842029a092c23311d100fe13e803e804f1af401341218dc62af208dc4a7023504162d781c882033edc0f08f9c81fb0c1c0a683b88143028460940e588ae0322040c1050102094206dc3bd0241008e072802280f7091c573405986160792029c58f228100fe06d803f02a201ba01fc03b00fe036c02c807b007e03f40298b8e81fb0534279841d00a62904053810080a7014c080403f8076036c02c812f029a03f45348c6917020aa411f811f0b9200fc080c15101dd03f602d819480f70c2c5668151033603bc0978a29048a01bc54c807b007e1854560405981b601640a8807f0076001407e84cd029a122c36f8101024a09d44e841258782122c27984cd00a6081c3a287eb09120c7c28141018202269207ec0fd02a213340a6848b09e21b7c4d88a9f145e081c3a287eb0122122455f410180a6291a07ec1510009016607e80db007605440028059026a053408084d1040a088a080c125020104d63718a0c824b13cc23f87510e8a1b8c13141018dc629b202cc00509e6053402c809908fe412c3a8874503e2028e11786ed04f50166185809d0146016c36681cd047a016410440fd80fe122c10540fb8dc62a7207bc42501e1036e119848b02bd022626884cb14e900ee01d86e3174100ee113807f01b603dc04480fb09a204040a8806f065e08a437189dd024a00ec041810f175903ee11486e30e4e294a044c6d9011103de360822881d308ac1524089811203ec0748b6302a2277c26892090e8a1fac0a889df09e6140c212849f03f503a607d814d02a2047c02d848b0106172424f832f01ee03a407e40f789e603a44e089d701ee2752074c4d109e60abc01d80230fd61d140f880e9021e2d5207dc14d14aa1c9c245808301f6293c5248049865e0122092c1f50852016c5ed408995562a4c393811f01ba016c2788a270b922a94551808900ca127c55041018dc62aa207ec9df01ba276207dca5501ba293206dc6e701b503de0448065882e0192074c26b178901fe03f86e7028e036a072d02d03e1036e3718bb880ff01fc3738147042502ee20f816681731b8c14b40b18db2302a03fc14500fd02b6133818280ff1b9c03f814703b101fe0a386e7015a13c403f81dd0dc6027c08f817d13fa30ec2e4829f031a021403280af893e30ba03fc0ad049207743718241023e01fc4fe40ad828e05043718a60815319ec34189f2814713a439a8128813b13a40e88735046d024e11e803e8123) (ReplayFast.packedGroup 6 0x162411880d3014a02f405d80591f99000e861807b0d2603140c5823903a6000c0308027007600441c58063003a034c06b80c6804f07442f8831300b5000e062800303a20122001c5c9000600ec0478011063206241c58659004e004c00e803680a71274242849100f603a402980c081d3482c2f890c32282038415d81b10021014e19b91b900a61f8a073c1a11776091462740dd94c2091452540c1818a152406040058292039c12681470009036633d80dc80f701ec125824d15bd01ee03d8b1c81a719ec3418b1281a32c641268b3c819b3b8c7f380a91fbd00560aa8014814f029c0668155156903363728ac881832c744db824515d900de17282d9006d00a61cf80288177106c01440b9884e00a2059c39d005102c61cd8028815f0e6401440a9872e00a2051c3950051027e1c98028813b0e3c0144093874200a203cc3b300f100ee901803a80c30b6c097400180c20002005c14b001502467ab801080a3001c0288b74804340cc010844680f31244382406983862982032c065019a01a4759406b80d601e41b640878b221614008406780ce00a201cc419005100060008038810b008c04e8014810702a4077407981b2034c78040678162481475b83971f5100461db8011005100e601c801480b30d6c014401580160052014c05900f200a402c849d013d01660aa815100b100a6033849d0051019e37080668053016419e8001005101e603386e10dba30ba033c07900ce30c203cc155010d016e8bd8f57052901660118084806f3fcc03c4015812600540a38037015d00560518159002a016404880e70bf6030424580ef010602cc05d401582b202e400a833301fe016a02cc6d70129012e606804b0db60672025c1550095015e02b87f101a100de02c803681cf008c04e809481c7002c0ac40dd9f7630a206dc1c921e2070200dc525003500fe27083bd007d035635d804881a315dc7c540cf848a09345da40b19f563ec41c98eba8113138c90586c8800b051400240778dde31da033c6e518b900460448067002201da055c46505a5026e02e86e9186d02260338089073a0e3c76740899d8a0e5c7df405d81360174044409b81361b84639409b893a022204cc153012b02c40aa89fd012a1b84511406189c6018204ac49d016101760aa8c3480770be40dd40158046005404c80c100760a6c02e865f04c2024e04980b080bb098402d403b8046096401d8f75234a098405885110dae024201dc03b04c200e402dc0910dae02c201dc03904c208e40b5830b007602c412c809b0d9a467c055821f012900ee01c82610162016c36b803a80b700e41308259013602c40c3816b0472017404a821f0156016c049c6dd0125026604c801584ba09a40aa8014818713848bd40bd96122cbc54680bd166d02760a8805980020882003c05917d2027424e86e11811000600080068097000402540c18002058205dc00113dd02e600089da8163000450e40af800227ea055c0011415029e0008ac6814700044d6409f800230b204ec0011805026e00089cc8133000457a409580022682049c001143d02460008a2081130004636408780023162042c0011409016600081551805012602c86d5009101fe0008153189901f60dc85b880f30b648d6406f88021192023c04704de313a035ceb31f3a035477d4069819e3cba032c0cd01a203647484029800200a202cc0590db61b5c6274059992e1b9462940498dba1b846284047849a091c5cb403f89f6131a01dc001018100e60008136802b000400a89da8017053c00580378002008c3728a1c8047000400a400b829a053c002c001002a27ea000c0050002002c11a813f00fd002e3738001000a084c280812503ba1c9c0758da0800b008c002803900b6002c01b8147023e1c9c04f86e309e217245168ac9158a0214032849f024100e60058104806f002c07581470071002e0118005006e002c02c815d0106122c3958277023e016c007865f0d32127c3e786b8801703ac002800b004600dc39a84c900b613cc04f8001007e00ec04a87530e1e020c0788429083e31941558441021e1a0c236400b8046001401b805b01d6011c07780690015011e24580368017008c01b80eb000a020c39a84c908c21b8c005403789e60014011809f000203ac094814d0412012411b809d039600dc12b803b014e011a024c00501d604a40a68209000207c43a18fff012a00ec02c80c2808f022407840238046051c09c4023800a008c11680eb01320cf424b80fd0002057401d80f7008d008e075809909e608b48258497029a07f405181970e8a1fac048400b93e2453c1074005800a051c00086e3155d001600080050622002c011804903a202ec0a68001040a03c4448803a80931b8c0058023029a01243a287eb000a000434d84f304da04ec24f8bf2809300040b681f10dc62da2011c0010171002e00080eb0dc627a2002c0b100031b8c373800b03ba03ac0008241000a057c27780230a0204940c8806f03a206340ef817109da08448cf821b03da140c3f4814100ba3ffc11a81d703f207cc2a88049066e029404d40018dc6002c000823500d6008c0f887450fd61b9c278850100160494011807900de04ec05740798a02002c0b3406b828205c2000c6e3000100b62c282ba800313cc280800b024a0774011806b063606cc8cf816f0aba)) (q (ReplayFast.packedGroup 6 0x3d0c0548f448043010404c80931e81001e0038fe91dca02a47f0401d87b20be200cc09500be00a40498f62802b00e4750400d815202bc7b8400b9d763ae40518ebc8013002c004802d003201fc38283d3008a021a005c02d0012002c7688edb01463b82005c00b012602a47ee400b9fca02bc7eb4009805a002401e804d00a50026016803d001601a4004400b998e02cc72a4009801a00f401080091d263b6c1ac805700fa3e3c0058055003a3a341e48014801301f401e800d004202cc7998f73006a0d6402b81b11f1e3e5c0058055003a011c7a38f0f0222002202bc06500da45ea01ec00d00ae00f4031806d010a0ef402c806502ca119404e403d9cca38a42ac803c80c7026c02b8fcf0b060174000405780c63b1c663800d00ae11d40798069035a1b447734057998e003404f81b11d62331c006901b02263aac74e807b08b6115c02c84031dd2131c749808d07fe1d6c02b8ee680c7018c049800d013600b472a80a108e200fa050c00d013600b472a809f813a115c01f409d810e00fc02290b90a4a14840c78356813701fc03e811280c7024c0168fc88083018c74c400780823b5c0498fda800b001400380b301523f1204cc0af01463a6204bc57f000102567528ea101623a9a00ac0cb002902160618084812340dc042407980f20212047d06b010900fe01f8084805f00bc0424089a2ee0212043c109010901fe248808480fb1214042407b89be021203bc49b010901c60aa808480df0524042406d88660212034c50701090196270808480bb127404240598a0a0212028c0e521b1010e02180511dbe02c47724051805202cc7f440439fa23b2c0498fcc8083028c0578ede8077021421984fb0bea0894017402d8a160212001c003005a0052000c5b9000216c201cc09d1d4500b601c80030129009e2dc8001003600b42d8401b8b7200042dd4015802a27dc3728094803301940344003817202ec02e4001810a142c01385590aaa155c2d68003010a45dc06180011f6e3ee47d586230d86017402c8491190500062ab85550ab6009c00180850ab214fc2d68155047201cc0008feb00a20a1c3b08d0f0085000611c807303c201b43af8787067e188c00082548007156c01380730ab215542ab80190006021200ccfb71f923fac7d180410d5606f47cb82f11ee5000e2ac85570ab6009c03980031f723eac7af80191e7d000e2aa85590186155c8bb855b004e01cc2d685ab0a7e01bc0de803b000641b400d8176800715542ac855722ee156c01380730b56000c7e586c3050e1aac14d8c0c80071d842ad802700e6155c001828700370a147a440039a1e15542ac80c30aae45dc01385ad0b56000c03886c31f323ddc15182cc8007009c2ac85570b5a16ac35586a500063fc423a801a80e312440b1406f9f423e9403686ab0d860a1c3b08163103e112414e406d80da01bc0f08fa080d701ac757406f80da05cc2ba8faa80a301b47d58fc91f423f2c31181e1067e0a1c028406d808201b4080906d1f4a07847f5406980d23f22035cf93013e3e5200cc44d003101a67eb809f1db5009e04285550aae45dc20a85590b5a16ac061806b00d2105404280c3017200e4508802702ae01fa035c5ab0b5a15542ac8415010a030c03580b900721bbc374809b02ae283a035c5ad0aaa15640428415018601a602e80bb01310196032809d01523b1a032cfc101663b42031ce9b01463a5a030c06300c202cc0588ebc80c73eac75d80291f69018675b80931f59017e7b880b31ec9016e04f8f6680ab054c042400380063f6476e809f1f95014e7f280b31dc1013605880291db5011e7db8ebf01663eba01dc07300660104761400380063f0c0548ec8800702cc001403781b205a2013c6f500ed008e31b81ee804301bc026400f801e126c011400f8046055400040079d96027476b40059f9a3f6c04f8ede80073b5404e8edc8003009c24e80010472000c002805503b605ec1b580f901b500160008003018a009c242818b029e12742488005047200ec003850b11ea16c406d857f0b0a05ec1248047046210b4035833f0d4a00dc74786171fdd001e1f185ba8007009c00082390006009c24e80070b62141c0868048800f08e40008027093a12440a780c5090a062c003805500a600040d182390afe08c4290852d004e12740a78491018a036c0d7842d209e141c0078021009101560cf921100fa16042bf8070800f039c003824d048a033c06e805f1735001e003806900be06d461d4053818a009c242818b029e1274248800500a60934003805b014e320402a8c1e80b7016c6148a8305022b5202dc05f012e01545164053818a009c242818b029e12742488005006e014c12280cf1736037402f80e680a7009c24e8491000200ec024811d063202242d8403b804e000411c8002806f2ae461d80a1189d000e24284910a16071c0e481b10121000601b8027029e127424880030a16141c14d8f570002031411c803b067e01940358413030e45ea01dcb1f0daa2c8201bc027029e12742428491006e00ec062818b00a6093406880b51475014e58c80b5146500ee01b803b1632191c58f403b849a03443238b4c806f2be412680068007000c013c0c5000a038a001c005018a08e42488485093a053c0c5850b0a0e014c34980c100060acc03d80e103a216e40688011010e) (q (ReplayFast.packedGroup 4 0xc004807d00ee01c402e802d0002000c0d882bb0032018415386a5009630a2004c1b100ba3d5c01c4003800201c403e8055031600b402c806f00ee017406a807f0016004400680210d4a3d5c23382a701ea003c00480031d9e3e14027803102b60a141eb82cd006a1e4c08a882120ae01d40408f0a8007000c04986d119723ad476985f5007e00ec8738024801301fc03b80111eae00f40044001805a015403b807100ba01f40138001012e01142c28083006e02b405c8015005300bc03c401580ce005403586f50546012a004c05300fe01dc008836f00fa01740268fe907c60be40048f5700e6480c78681e71db214fc150802101be3f9c145803302f21d846878fb500520b32026c0551faa01c403e804c80a701f402e8e511c9e00fc01780530c763f8a029cfd500fa01c47f48055009b022c0c5401f82ea007c3f7404b8dca3052023c0b70d9101162c1800080830a24025403d817e01ca01cc1c50576034a01ac0cd006a02bc0518edc806b3b540498fd8801f017400789fe8053037c382801d80161abc35580cc8027019404e80c921b2007400b80130155003600680291d4500360068f6901263d9a00ac0151ec6016c7524015802a02a40598f608017002c01a8fb101263eca01ac0af01523ed2014cea701463a92010c0410042) (ReplayFast.packedGroup 3 0x2e807d00ee01c406a80690002000c03f801f009216340029141011e0b7c18c855f007e00aa002c58d206602242af9052800701dc02e8001003600b402c806900e2035403f807d0022000c0028009000e041a004c0890122008a003c0510192005c3f7400580223d5c010800505ae0a6a002c0050015000e03f8077005a0174000801b00223d5c17682df052a000a002c5f1006a00740204003800201a403f807d00ba01c40238048800300b403b807100ba035403f807d0002000c04b804500520012001c02d00b2010c0038113002639bc72f809319a10006038807d00aa062c03b807f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36169 : (runProg 6 (evenMask 217) (s36169,get4 s36169 0) p36169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h103 h108 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1144,Z4859,Z1144,Z1144⟩,⟨(R u103 Z2016 103),(R Z5639 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),(R Z6500 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z255,Z4040,Z255,Z255⟩,⟨Z1310,Z5185,Z1310,Z1310⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5847 u120 120),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u63 Z3012 63),Z6692,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z476,Z4358,Z476,Z476⟩,⟨(R u29 Z1506 29),(R Z5347 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6088,Z2435,Z2435⟩,⟨Z3320,(R Z6984 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z923,(R Z4696 u120 120),Z923,Z923⟩,⟨(R Z1791 u39 39),Z5475,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6262 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3542,Z7523,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,Z4896,Z1180,Z1180⟩,⟨Z2046,(R Z5694 u120 120),Z2046,Z2046⟩,⟨(R u64 Z2854 64),Z6540,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z298,(R Z4176 u120 120),Z298,Z298⟩,⟨Z1360,Z5225,Z1360,Z1360⟩,⟨(R u108 Z2289 108),(R (R Z5964 u68 68) u74 74),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3056,(R (R Z6769 u68 68) u75 75),Z3056,Z3056⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4404,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5371 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6132,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,(R Z7060 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z968,Z4763,Z968,Z968⟩,⟨Z1837,(R Z5517 u120 120),Z1837,Z1837⟩,⟨(R Z2652 u20 20),Z6369,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3595,Z7644,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1209,Z5096,Z1209,Z1209⟩,⟨(R u45 Z2084 45),Z5738,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,Z6584,Z2953,Z2953⟩⟩,⟨⟨(R u103 Z346 103),(R Z4276 u20 20),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1414,Z5279,Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R Z6006 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R Z6839 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4504,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1627 u16 16),(R Z5403 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2523 49),(R Z6182 u74 74),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3430,(R Z7257 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4799,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1924,(R Z5547 u120 120),Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6420,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3649,Z7736,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z5144 u120 120),Z1235,Z1235⟩,⟨Z2189,Z5786,Z2189,Z2189⟩,⟨Z2987,Z6624,Z2987,Z2987⟩⟩,⟨⟨Z382,Z4314,Z382,Z382⟩,⟨(R u93 Z1488 93),(R Z5317 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6052,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z6869 u68 68),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4546,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,(R Z5427 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2555 113),(R Z6218 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R Z7353 u75 75),Z3493,Z3493⟩⟩,⟨⟨Z1108,Z4826,Z1108,Z1108⟩,⟨Z1966,Z5592,Z1966,Z1966⟩,⟨Z2768,Z6460,Z2768,Z2768⟩,⟨Z3735,Z7785,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,Z4865,Z1148,Z1148⟩,⟨(R u103 Z2024 103),(R Z5647 u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u64 Z2842 64),(R Z6512 u92 92),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z267,Z4130,Z267,Z267⟩,⟨Z1323,(R Z5194 u20 20),Z1323,Z1323⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5855,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3033,(R Z6713 u68 68),Z3033,Z3033⟩⟩,⟨⟨(R Z485 u12 12),Z4374,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1510 29),(R Z5354 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2476 80),Z6096,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3326,(R Z6989 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z927,Z4704,Z927,Z927⟩,⟨(R u103 Z1808 103),Z5479,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),(R Z6276 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3550,Z7541,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3855,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,Z5067,Z1193,Z1193⟩,⟨Z2050,(R Z5702 u120 120),Z2050,Z2050⟩,⟨(R u64 Z2858 64),Z6552,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z305,Z4211,Z305,Z305⟩,⟨Z1374,(R Z5231 u120 120),Z1374,Z1374⟩,⟨(R u45 Z2303 45),(R Z5978 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3063 64),(R Z6798 u68 68),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4414,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5378 u20 20) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),Z6140,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,(R Z7066 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z972,Z4774,Z972,Z972⟩,⟨(R u108 Z1849 108),Z5526,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2663,Z6382,Z2663,Z2663⟩,⟨Z3615,(R Z7688 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3922,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1216,Z5103,Z1216,Z1216⟩,⟨Z2136,(R Z5743 u120 120),Z2136,Z2136⟩,⟨Z2965,Z6592,Z2965,Z2965⟩⟩,⟨⟨Z356,(R Z4292 u20 20),Z356,Z356⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5294 u120 120),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2329,(R Z6014 u68 68),Z2329,Z2329⟩,⟨(R Z3206 u128 128),(R Z6845 u68 68),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4518,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5409 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z6190 u74 74) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3455,(R Z7269 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4804,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1937,(R Z5555 u120 120),Z1937,Z1937⟩,⟨Z2734,Z6432,Z2734,Z2734⟩,⟨Z3672,Z7743,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z148,Z4010,Z148,Z148⟩,⟨Z1244,Z5159,Z1244,Z1244⟩,⟨(R Z2210 u44 44),(R Z5803 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2991,Z6660,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z393 80),Z4319,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u93 Z1492 93),(R Z5327 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R Z6060 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3275 64),(R Z6875 u68 68),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4568,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,(R Z5439 u120 120),Z1751,Z1751⟩,⟨Z2575,(R Z6226 u74 74),Z2575,Z2575⟩,⟨Z3500,(R Z7364 u75 75),Z3500,Z3500⟩⟩,⟨⟨Z1116,(R Z4834 u120 120),Z1116,Z1116⟩,⟨Z1971,(R Z5604 u120 120),Z1971,Z1971⟩,⟨Z2780,Z6472,Z2780,Z2780⟩,⟨Z3758,Z7806,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,Z4874,Z1160,Z1160⟩,⟨(R u103 Z2028 103),Z5658,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2846,(R Z6520 u92 92),Z2846,Z2846⟩⟩,⟨⟨Z286,Z4136,Z286,Z286⟩,⟨Z1333,(R (R Z5204 u20 20) u120 120),Z1333,Z1333⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5863 u120 120),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3047 u127 127),(R (R Z6737 u68 68) u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z533 u12 12),Z4383,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1530 93),(R (R Z5359 u20 20) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z6114,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,Z7014,Z3335,Z3335⟩⟩,⟨⟨Z933,(R Z4714 u120 120),Z933,Z933⟩,⟨Z1821,(R Z5499 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z6288 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3581,Z7559,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,(R Z5073 u20 20),Z1197,Z1197⟩,⟨(R u103 Z2057 103),Z5714,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2893,Z6560,Z2893,Z2893⟩⟩,⟨⟨Z321,(R Z4258 u20 20),Z321,Z321⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨(R u109 Z2314 109),(R (R Z5986 u68 68) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,(R Z6813 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R Z722 u74 74),Z4462,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u93 Z1580 93),(R Z5384 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6152,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3395,(R Z7120 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z984,Z4781,Z984,Z984⟩,⟨Z1856,Z5530,Z1856,Z1856⟩,⟨(R Z2675 u120 120),Z6402,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3635,(R Z7697 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1224 u20 20),Z5110,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2158 u44 44),(R Z5748 u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2972,Z6608,Z2972,Z2972⟩⟩,⟨⟨Z363,(R Z4296 u20 20),Z363,Z363⟩,⟨(R (R Z1439 u12 12) u20 20),Z5304,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2333 45),(R Z6022 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z6851 u68 68),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4534,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5415 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6198 u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,(R Z7312 u75 75),Z3462,Z3462⟩⟩,⟨⟨(R u29 Z1051 29),Z4810,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1947,(R Z5573 u120 120),Z1947,Z1947⟩,⟨Z2749,Z6440,Z2749,Z2749⟩,⟨Z3691,Z7757,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4022,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1254,Z5163,Z1254,Z1254⟩,⟨(R u108 Z2217 108),Z5809,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2996,Z6668,Z2996,Z2996⟩⟩,⟨⟨(R Z402 u68 68),Z4333,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u93 Z1496 93),(R Z5331 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6068,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 Z3280 64),(R Z6905 u74 74),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4607 u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R u49 Z2579 49),(R Z6244 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3506,(R Z7371 u75 75),Z3506,Z3506⟩⟩,⟨⟨Z1121,(R Z4845 u120 120),Z1121,Z1121⟩,⟨Z1975,Z5611,Z1975,Z1975⟩,⟨(R Z2784 u120 120),Z6480,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3765,Z7815,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1169,(R Z4890 u120 120),Z1169,Z1169⟩,⟨Z2042,(R Z5668 u120 120),Z2042,Z2042⟩,⟨Z2850,(R Z6528 u92 92),Z2850,Z2850⟩⟩,⟨⟨Z294,Z4147,Z294,Z294⟩,⟨(R (R Z1356 u74 74) u92 92),Z5216,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2285 108),(R Z5954 u68 68),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3051 u127 127),(R (R Z6756 u68 68) u74 74),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4394,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5366 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),Z6124,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,(R Z7056 u75 75),Z3353,Z3353⟩⟩,⟨⟨(R Z959 u20 20),Z4753,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1828,(R Z5504 u120 120),Z1828,Z1828⟩,⟨Z2642,(R Z6358 u92 92),Z2642,Z2642⟩,⟨Z3587,Z7609,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R Z5083 u20 20),Z1201,Z1201⟩,⟨(R u103 Z2063 103),Z5733,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u113 Z2928 113),Z6572,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z332,(R Z4270 u20 20),Z332,Z332⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5264 u120 120),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2319 109),(R Z5994 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z6830 u68 68) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4492,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5388 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z6160,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3418,(R (R Z7180 u74 74) u75 75),Z3418,Z3418⟩⟩,⟨⟨Z1016,(R Z4789 u20 20),Z1016,Z1016⟩,⟨Z1871,(R Z5538 u120 120),Z1871,Z1871⟩,⟨(R Z2679 u120 120),Z6412,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3642,(R Z7709 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3992,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1229,Z5128,Z1229,Z1229⟩,⟨(R u108 Z2173 108),Z5780,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2979,Z6616,Z2979,Z2979⟩⟩,⟨⟨Z372,(R Z4302 u20 20),Z372,Z372⟩,⟨(R u93 Z1484 93),Z5310,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),(R Z6036 u74 74),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R Z6857 u68 68),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u80 Z827 80),(R Z4539 u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1712,Z5421,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z6210 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,(R Z7334 u75 75),Z3467,Z3467⟩⟩,⟨⟨Z1095,Z4819,Z1095,Z1095⟩,⟨Z1956,(R Z5581 u120 120),Z1956,Z1956⟩,⟨Z2756,(R Z6452 u92 92),Z2756,Z2756⟩,⟨Z3715,Z7773,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4034 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1292 93),Z5178,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2241 u75 75),(R Z5839 u120 120),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u63 Z3004 63),Z6680,(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4350,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1501 29),(R Z5341 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6080,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u64 Z3284 64),Z6951,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z908,Z4667,Z908,Z908⟩,⟨Z1765,Z5464,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z6254 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3533,(R Z7390 u75 75),Z3533,Z3533⟩⟩,⟨⟨Z1137,Z4853,Z1137,Z1137⟩,⟨(R u103 Z2009 103),Z5620,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u63 Z2792 63),Z6488,(R u63 Z2792 63),(R u63 Z2792 63)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1145,Z4861,Z1145,Z1145⟩,⟨(R u103 Z2021 103),(R Z5643 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),(R Z6502 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z261,Z4042,Z261,Z261⟩,⟨Z1315,(R Z5187 u120 120),Z1315,Z1315⟩,⟨(R u108 Z2274 108),(R Z5848 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3018 63),Z6694,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z478,Z4362,Z478,Z478⟩,⟨(R u29 Z1507 29),(R (R Z5348 u20 20) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6090,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3321,(R Z6986 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z924,Z4701,Z924,Z924⟩,⟨(R u103 Z1796 103),Z5476,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),(R Z6270 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3545,Z7531,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,(R Z4898 u120 120),Z1181,Z1181⟩,⟨Z2047,Z5696,Z2047,Z2047⟩,⟨(R u64 Z2855 64),Z6546,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z299,(R Z4190 u20 20),Z299,Z299⟩,⟨Z1368,Z5226,Z1368,Z1368⟩,⟨(R u45 Z2298 45),(R (R Z5966 u68 68) u75 75),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3057 64),(R (R Z6770 u68 68) u75 75),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z671,(R Z4406 u120 120),Z671,Z671⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5373 u20 20),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2507 113),Z6134,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R Z7062 u75 75),Z3373,Z3373⟩⟩,⟨⟨Z969,(R Z4764 u120 120),Z969,Z969⟩,⟨Z1845,Z5521,Z1845,Z1845⟩,⟨(R Z2653 u20 20),Z6370,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3596,Z7662,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1210,Z5097,Z1210,Z1210⟩,⟨(R u45 Z2090 45),(R Z5739 u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2958,Z6586,Z2958,Z2958⟩⟩,⟨⟨Z347,(R Z4277 u20 20),Z347,Z347⟩,⟨Z1417,Z5280,Z1417,Z1417⟩,⟨(R u109 Z2325 109),(R Z6008 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3169 64),(R Z6840 u68 68),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z805 80),Z4506,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u80 Z1640 80),(R (R Z5404 u20 20) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2524 49),(R Z6184 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R Z7259 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R Z1038 u68 68),Z4801,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1925,Z5549,Z1925,Z1925⟩,⟨(R u113 Z2713 113),Z6426,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3651,Z7738,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1238,Z5148,Z1238,Z1238⟩,⟨Z2205,Z5797,Z2205,Z2205⟩,⟨Z2988,Z6654,Z2988,Z2988⟩⟩,⟨⟨Z383,Z4315,Z383,Z383⟩,⟨(R u93 Z1489 93),(R Z5318 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6054,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u63 Z3272 63) 64),(R Z6871 u68 68),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4547,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5429,Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R Z6220 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R Z7354 u75 75),Z3495,Z3495⟩⟩,⟨⟨Z1111,Z4827,Z1111,Z1111⟩,⟨Z1967,Z5593,Z1967,Z1967⟩,⟨Z2769,Z6462,Z2769,Z2769⟩,⟨Z3737,Z7789,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3816,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1154,Z4871,Z1154,Z1154⟩,⟨(R u103 Z2025 103),(R Z5648 u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2843,(R Z6514 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z268,Z4132,Z268,Z268⟩,⟨Z1327,(R Z5198 u20 20),Z1327,Z1327⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5857 u120 120),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3034,(R (R Z6720 u68 68) u92 92),Z3034,Z3034⟩⟩,⟨⟨Z524,Z4379,Z524,Z524⟩,⟨(R u93 Z1527 93),(R Z5356 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6102 u74 74),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3327,Z7003,Z3327,Z3327⟩⟩,⟨⟨Z930,(R Z4710 u120 120),Z930,Z930⟩,⟨Z1815,Z5489,Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R Z6278 u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3566,Z7542,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3856,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1194,Z5068,Z1194,Z1194⟩,⟨(R Z2053 u39 39),(R Z5703 u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2859,Z6554,Z2859,Z2859⟩⟩,⟨⟨Z308,(R Z4240 u120 120),Z308,Z308⟩,⟨Z1375,Z5233,Z1375,Z1375⟩,⟨(R u45 Z2306 45),(R Z5980 u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3065 64),(R Z6801 u68 68),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4415,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5379 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6146,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z7087,Z3385,Z3385⟩⟩,⟨⟨Z979,Z4775,Z979,Z979⟩,⟨Z1850,Z5527,Z1850,Z1850⟩,⟨Z2669,Z6386,Z2669,Z2669⟩,⟨Z3620,(R Z7689 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3978,Z88,Z88⟩,⟨Z1217,Z5104,Z1217,Z1217⟩,⟨Z2154,Z5744,Z2154,Z2154⟩,⟨Z2968,Z6594,Z2968,Z2968⟩⟩,⟨⟨Z357,(R Z4293 u20 20),Z357,Z357⟩,⟨(R Z1436 u12 12),Z5298,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2330 45),(R Z6016 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3207 u128 128),(R Z6846 u68 68),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4520,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5410 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6192 u74 74) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3456,(R Z7281 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1042,Z4806,Z1042,Z1042⟩,⟨Z1940,Z5567,Z1940,Z1940⟩,⟨Z2736,Z6434,Z2736,Z2736⟩,⟨Z3675,Z7745,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4012,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1250 u120 120),Z5160,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2211 u44 44),Z5804,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2993,Z6662,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z394 80),Z4322,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1493 93),(R Z5328 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6062,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3276 64),(R Z6876 u68 68),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z883,(R Z4576 u120 120),Z883,Z883⟩,⟨Z1753,Z5441,Z1753,Z1753⟩,⟨(R u49 Z2576 49),(R Z6228 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,(R Z7365 u75 75),Z3501,Z3501⟩⟩,⟨⟨Z1117,Z4839,Z1117,Z1117⟩,⟨Z1972,Z5605,Z1972,Z1972⟩,⟨(R Z2781 u120 120),Z6474,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3759,Z7809,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1161,Z4884,Z1161,Z1161⟩,⟨(R u103 Z2029 103),(R Z5659 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2847,(R Z6522 u92 92),Z2847,Z2847⟩⟩,⟨⟨Z289,Z4138,Z289,Z289⟩,⟨Z1342,Z5208,Z1342,Z1342⟩,⟨(R u108 Z2282 108),(R Z5864 u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3048 u127 127),(R Z6743 u68 68),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4385,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),(R Z5360 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z6118,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3337,Z7029,Z3337,Z3337⟩⟩,⟨⟨Z934,(R Z4716 u120 120),Z934,Z934⟩,⟨Z1822,Z5500,Z1822,Z1822⟩,⟨Z2626,Z6350,Z2626,Z2626⟩,⟨Z3582,Z7589,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1198,(R Z5077 u20 20),Z1198,Z1198⟩,⟨(R u103 Z2058 103),Z5720,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u49 Z2895 49),Z6562,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4260 u20 20),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1386,Z5258,Z1386,Z1386⟩,⟨(R u109 Z2315 109),(R (R Z5988 u68 68) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u108 Z3081 108),(R (R Z6818 u68 68) u92 92),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z724,Z4471,Z724,Z724⟩,⟨(R u93 Z1581 93),(R Z5385 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6154,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3412,Z7147,Z3412,Z3412⟩⟩,⟨⟨Z985,(R Z4784 u20 20),Z985,Z985⟩,⟨(R u108 Z1858 108),Z5532,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2676 u120 120),Z6404,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3637,(R Z7699 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3987 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1226 u20 20),(R Z5111 u120 120),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2159 u44 44),Z5750,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2973,Z6610,Z2973,Z2973⟩⟩,⟨⟨Z365,(R (R Z4297 u20 20) u120 120),Z365,Z365⟩,⟨(R u29 Z1470 29),Z5305,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),(R Z6024 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6852 u68 68),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4535,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6200 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,(R Z7323 u75 75),Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1070 93),Z4815,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R Z5577 u120 120),Z1948,Z1948⟩,⟨Z2750,Z6442,Z2750,Z2750⟩,⟨Z3707,Z7761,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4030,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u29 Z1255 29),Z5173,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2220 108),(R Z5811 u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2998,Z6674,Z2998,Z2998⟩⟩,⟨⟨Z406,Z4334,Z406,Z406⟩,⟨(R u93 Z1497 93),(R Z5334 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6070,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3281 64),(R (R Z6906 u74 74) u92 92),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4608 u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1761,Z5459,Z1761,Z1761⟩,⟨(R u49 Z2586 49),(R Z6246 u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3527,(R Z7372 u75 75),Z3527,Z3527⟩⟩,⟨⟨Z1131,Z4846,Z1131,Z1131⟩,⟨Z1976,(R Z5613 u120 120),Z1976,Z1976⟩,⟨Z2785,Z6482,Z2785,Z2785⟩,⟨Z3767,Z7835,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1170,Z4891,Z1170,Z1170⟩,⟨Z2043,Z5670,Z2043,Z2043⟩,⟨(R u64 Z2851 64),Z6534,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z295,Z4156,Z295,Z295⟩,⟨(R (R Z1357 u74 74) u92 92),Z5217,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5958 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3052,(R (R Z6758 u68 68) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4401,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5368 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2497 49),(R Z6126 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3355,(R (R Z7057 u75 75) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z960 u20 20),Z4757,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,Z5510,Z1830,Z1830⟩,⟨Z2649,Z6362,Z2649,Z2649⟩,⟨Z3589,Z7625,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,(R (R Z5084 u20 20) u120 120),Z1203,Z1203⟩,⟨(R u103 Z2065 103),(R Z5734 u120 120),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u113 Z2933 113),Z6578,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4273 u20 20),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5272,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2320 109),(R Z5996 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6831 u68 68) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4494,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5398 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6162,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3422,(R Z7207 u74 74),Z3422,Z3422⟩⟩,⟨⟨Z1019,(R Z4790 u20 20),Z1019,Z1019⟩,⟨(R Z1894 u39 39),Z5539,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2680 u120 120),Z6414,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3644,(R Z7725 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3994,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1230,Z5133,Z1230,Z1230⟩,⟨(R u108 Z2176 108),Z5781,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2983,Z6618,Z2983,Z2983⟩⟩,⟨⟨(R Z377 u16 16),(R Z4306 u20 20),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5313 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),(R Z6038 u75 75),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R u63 Z3268 63) 64),(R Z6858 u68 68),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4540 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5422,Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R Z6212 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,(R Z7335 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1096,Z4821,Z1096,Z1096⟩,⟨Z1961,(R Z5582 u120 120),Z1961,Z1961⟩,⟨Z2757,Z6454,Z2757,Z2757⟩,⟨Z3718,Z7774,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4035 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R Z5179 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2269 108),(R Z5843 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3005 63),Z6682,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4352,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1502 29),(R Z5342 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6082,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3317,(R Z6971 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z920,(R Z4693 u120 120),Z920,Z920⟩,⟨(R Z1787 u39 39),Z5466,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6256 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3536,Z7493,Z3536,Z3536⟩⟩,⟨⟨Z1140,Z4854,Z1140,Z1140⟩,⟨(R u103 Z2010 103),(R Z5621 u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u63 Z2796 63),(R Z6494 u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1146,Z4863,Z1146,Z1146⟩,⟨(R u103 Z2022 103),Z5644,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6504 u92 92),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z262,Z4043,Z262,Z262⟩,⟨Z1321,(R Z5188 u120 120),Z1321,Z1321⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5850,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3023,Z6696,Z3023,Z3023⟩⟩,⟨⟨(R Z480 u12 12),Z4363,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1508 29),(R Z5352 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6092,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3324,(R Z6987 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z925,Z4702,Z925,Z925⟩,⟨(R u103 Z1798 103),(R Z5477 u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2605 113),(R Z6272 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3546,Z7533,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3852,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,(R Z4899 u120 120),Z1184,Z1184⟩,⟨Z2048,(R Z5698 u120 120),Z2048,Z2048⟩,⟨Z2856,Z6548,Z2856,Z2856⟩⟩,⟨⟨Z300,Z4194,Z300,Z300⟩,⟨Z1369,Z5228,Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R (R Z5968 u68 68) u75 75),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3059 64),(R (R Z6771 u68 68) u75 75),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z688,(R Z4408 u120 120),Z688,Z688⟩,⟨(R u29 Z1564 29),(R Z5375 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6136,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R Z7064 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z970,Z4765,Z970,Z970⟩,⟨(R u108 Z1846 108),Z5522,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2654 u20 20),Z6372,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3613,Z7664,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1211,(R Z5098 u120 120),Z1211,Z1211⟩,⟨(R u109 Z2110 109),Z5740,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2959,Z6588,Z2959,Z2959⟩⟩,⟨⟨Z353,(R Z4278 u20 20),Z353,Z353⟩,⟨Z1420,(R Z5281 u120 120),Z1420,Z1420⟩,⟨(R u109 Z2326 109),(R Z6010 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3183 u61 61),(R Z6842 u68 68),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4515,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u80 Z1646 80),(R Z5405 u20 20),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2525 49),(R Z6186 u74 74),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3452,(R Z7266 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4802,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1931,Z5553,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6428,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3661,Z7739,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1239,(R Z5153 u120 120),Z1239,Z1239⟩,⟨Z2208,(R Z5798 u120 120),Z2208,Z2208⟩,⟨Z2989,Z6656,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z387 80),Z4316,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1490 93),(R Z5322 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6056,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u63 Z3273 63) 64),(R Z6872 u68 68),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4553,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5434,Z1737,Z1737⟩,⟨(R u113 Z2557 113),(R Z6222 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R Z7356 u75 75),Z3496,Z3496⟩⟩,⟨⟨Z1112,Z4828,Z1112,Z1112⟩,⟨Z1968,Z5601,Z1968,Z1968⟩,⟨Z2777,Z6464,Z2777,Z2777⟩,⟨Z3741,Z7803,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1155,(R Z4872 u120 120),Z1155,Z1155⟩,⟨(R u103 Z2026 103),Z5650,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2844,(R Z6516 u92 92),Z2844,Z2844⟩⟩,⟨⟨Z270,Z4133,Z270,Z270⟩,⟨Z1330,(R Z5199 u20 20),Z1330,Z1330⟩,⟨(R u108 Z2279 108),(R Z5858 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3035,(R Z6726 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z525,Z4381,Z525,Z525⟩,⟨(R u93 Z1528 93),(R Z5357 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z6106 u75 75),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,Z7010,Z3328,Z3328⟩⟩,⟨⟨Z931,(R Z4711 u120 120),Z931,Z931⟩,⟨Z1818,(R Z5490 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z6280 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3572,Z7543,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3857,Z35,Z35⟩,⟨Z1195,(R Z5069 u120 120),Z1195,Z1195⟩,⟨(R Z2055 u39 39),Z5712,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u64 Z2860 64),Z6556,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z314,Z4247,Z314,Z314⟩,⟨Z1380,Z5242,Z1380,Z1380⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5982 u68 68),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3067,(R Z6809 u68 68),Z3067,Z3067⟩⟩,⟨⟨(R Z695 u16 16),Z4427,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5380 u20 20),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),Z6148,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3392,Z7089,Z3392,Z3392⟩⟩,⟨⟨Z980,Z4779,Z980,Z980⟩,⟨(R u108 Z1852 108),(R Z5528 u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2670,Z6390,Z2670,Z2670⟩,⟨Z3632,(R Z7691 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3981,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1221,Z5108,Z1221,Z1221⟩,⟨Z2156,Z5745,Z2156,Z2156⟩,⟨Z2969,Z6596,Z2969,Z2969⟩⟩,⟨⟨Z359,(R Z4294 u20 20),Z359,Z359⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5299 u120 120),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2331 45),(R Z6018 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3208 u128 128),(R Z6848 u68 68),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4527,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5412 u20 20) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6194 u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,(R Z7285 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u29 Z1044 29),Z4808,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R Z5568 u120 120),Z1943,Z1943⟩,⟨Z2743,Z6436,Z2743,Z2743⟩,⟨Z3689,Z7746,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4013,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1251 u120 120),(R Z5161 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2212 u44 44),(R Z5807 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2994,Z6664,Z2994,Z2994⟩⟩,⟨⟨Z395,Z4326,Z395,Z395⟩,⟨(R u93 Z1494 93),(R Z5329 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z6064,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3278 64),Z6889,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z900,Z4583,Z900,Z900⟩,⟨Z1756,Z5445,Z1756,Z1756⟩,⟨(R u49 Z2577 49),(R Z6238 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3503,(R Z7366 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z1118,Z4840,Z1118,Z1118⟩,⟨Z1973,Z5606,Z1973,Z1973⟩,⟨(R Z2782 u120 120),Z6476,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3761,Z7810,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1165,(R Z4885 u120 120),Z1165,Z1165⟩,⟨Z2030,Z5660,Z2030,Z2030⟩,⟨(R u64 Z2848 64),(R Z6524 u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z292,Z4142,Z292,Z292⟩,⟨(R (R Z1354 u74 74) u92 92),Z5212,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5866,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3049,(R (R (R Z6753 u68 68) u74 74) u92 92),Z3049,Z3049⟩⟩,⟨⟨Z618,Z4387,Z618,Z618⟩,⟨(R u93 Z1532 93),(R Z5361 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),Z6120,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3351,(R Z7054 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z936,Z4723,Z936,Z936⟩,⟨Z1824,Z5501,Z1824,Z1824⟩,⟨Z2628,Z6354,Z2628,Z2628⟩,⟨Z3585,Z7597,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,(R Z5078 u20 20),Z1199,Z1199⟩,⟨(R u103 Z2060 103),(R Z5721 u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2916 u61 61),Z6564,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4262 u20 20),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5261,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2316 109),(R Z5990 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u108 Z3086 108),(R Z6820 u68 68),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z741,Z4472,Z741,Z741⟩,⟨(R u93 Z1582 93),(R (R Z5386 u20 20) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6156,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3413,Z7150,Z3413,Z3413⟩⟩,⟨⟨Z986,(R Z4785 u20 20),Z986,Z986⟩,⟨(R u108 Z1861 108),Z5535,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2677 u120 120),(R Z6408 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3639,(R Z7706 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3990,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1227 u20 20),Z5113,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2161,(R Z5757 u120 120),Z2161,Z2161⟩,⟨Z2976,Z6612,Z2976,Z2976⟩⟩,⟨⟨Z366,(R (R Z4298 u20 20) u120 120),Z366,Z366⟩,⟨(R u29 Z1477 29),(R Z5307 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z6030,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u63 Z3265 63) 64),(R Z6853 u68 68),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4536,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5419,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6202 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3464,(R Z7324 u75 75),Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1077 93),Z4816,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1950,Z5578,Z1950,Z1950⟩,⟨Z2754,Z6444,Z2754,Z2754⟩,⟨Z3708,Z7770,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4031,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1281 93),(R Z5174 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2223 108),(R Z5812 u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2999,Z6676,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),Z4336,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),(R Z5335 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6072,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u64 Z3282 64),Z6947,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4612,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1762,(R Z5460 u120 120),Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R Z6248 u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3528,(R Z7373 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z1133,Z4849,Z1133,Z1133⟩,⟨(R u103 Z2004 103),Z5614,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2786 u120 120),Z6484,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3774,Z7844,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1172,(R Z4894 u120 120),Z1172,Z1172⟩,⟨Z2044,(R Z5676 u120 120),Z2044,Z2044⟩,⟨Z2852,Z6536,Z2852,Z2852⟩⟩,⟨⟨Z296,Z4171,Z296,Z296⟩,⟨(R Z1358 u74 74),(R Z5218 u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5960 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 Z3053 64),(R (R Z6759 u68 68) u74 74),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4402,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R (R Z5369 u20 20) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2498 49),(R Z6128 u92 92),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3357,(R Z7058 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z962,Z4758,Z962,Z962⟩,⟨Z1831,Z5512,Z1831,Z1831⟩,⟨(R Z2650 u20 20),Z6366,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3591,(R Z7635 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1204,Z5092,Z1204,Z1204⟩,⟨Z2069,Z5735,Z2069,Z2069⟩,⟨Z2942,Z6580,Z2942,Z2942⟩⟩,⟨⟨(R u103 Z336 103),(R Z4274 u20 20),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5273 u120 120),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2321 109),(R Z5998 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6833 u68 68) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z750,(R Z4500 u120 120),Z750,Z750⟩,⟨Z1606,(R (R Z5399 u20 20) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R (R Z6172 u74 74) u75 75),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3427,(R (R Z7227 u74 74) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z1022,(R Z4794 u20 20),Z1022,Z1022⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5542,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),Z6416,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3645,Z7733,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3998,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1232,(R Z5134 u120 120),Z1232,Z1232⟩,⟨Z2179,(R Z5783 u120 120),Z2179,Z2179⟩,⟨Z2984,Z6620,Z2984,Z2984⟩⟩,⟨⟨(R Z379 u16 16),(R Z4308 u20 20),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5314 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z6046,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z6860 u68 68),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4542,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z5425,Z1733,Z1733⟩,⟨(R u113 Z2553 113),(R Z6214 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,(R (R Z7344 u75 75) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z1101,(R Z4822 u120 120),Z1101,Z1101⟩,⟨Z1962,Z5584,Z1962,Z1962⟩,⟨Z2758,Z6456,Z2758,Z2758⟩,⟨Z3719,Z7782,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z247,(R Z4036 u120 120),Z247,Z247⟩,⟨Z1307,(R Z5183 u120 120),Z1307,Z1307⟩,⟨(R u108 Z2270 108),Z5844,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u63 Z3006 63),Z6684,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z465,(R Z4354 u120 120),Z465,Z465⟩,⟨(R u29 Z1503 29),(R Z5343 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6084,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3318,Z6978,Z3318,Z3318⟩⟩,⟨⟨Z921,(R Z4694 u120 120),Z921,Z921⟩,⟨(R Z1788 u39 39),(R Z5469 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6258 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3538,Z7504,Z3538,Z3538⟩⟩,⟨⟨Z1142,(R Z4855 u120 120),Z1142,Z1142⟩,⟨(R u103 Z2013 103),Z5633,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u63 Z2805 63),(R Z6496 u92 92),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1147,(R Z4864 u120 120),Z1147,Z1147⟩,⟨(R u103 Z2023 103),Z5645,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2841,(R Z6510 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z263,(R Z4126 u20 20),Z263,Z263⟩,⟨Z1322,(R Z5193 u20 20),Z1322,Z1322⟩,⟨(R u108 Z2276 108),(R Z5853 u120 120),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3029,Z6704,Z3029,Z3029⟩⟩,⟨⟨(R Z483 u12 12),Z4370,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1509 29),(R Z5353 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6094,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3325,(R Z6988 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z926,Z4703,Z926,Z926⟩,⟨Z1800,Z5478,Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R Z6274 u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3547,Z7540,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1191,Z5059,Z1191,Z1191⟩,⟨Z2049,Z5700,Z2049,Z2049⟩,⟨(R u64 Z2857 64),Z6550,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z302,Z4197,Z302,Z302⟩,⟨Z1370,Z5230,Z1370,Z1370⟩,⟨(R u45 Z2302 45),(R Z5974 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3061,(R (R Z6773 u68 68) u75 75),Z3061,Z3061⟩⟩,⟨⟨Z689,Z4410,Z689,Z689⟩,⟨(R u29 Z1565 29),(R Z5377 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6138,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,(R Z7065 u75 75),Z3382,Z3382⟩⟩,⟨⟨Z971,Z4766,Z971,Z971⟩,⟨Z1847,Z5523,Z1847,Z1847⟩,⟨Z2662,Z6378,Z2662,Z2662⟩,⟨Z3614,Z7680,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1215,Z5099,Z1215,Z1215⟩,⟨Z2133,Z5741,Z2133,Z2133⟩,⟨Z2962,Z6590,Z2962,Z2962⟩⟩,⟨⟨Z354,(R Z4280 u20 20),Z354,Z354⟩,⟨Z1426,Z5293,Z1426,Z1426⟩,⟨(R u109 Z2328 109),(R Z6012 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),(R Z6843 u68 68),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4516,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5408 u20 20) u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2526 49),(R Z6188 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3454,(R Z7267 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4803,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1936,Z5554,Z1936,Z1936⟩,⟨Z2731,Z6430,Z2731,Z2731⟩,⟨Z3671,Z7742,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4009,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1241,Z5158,Z1241,Z1241⟩,⟨Z2209,Z5802,Z2209,Z2209⟩,⟨Z2990,Z6658,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z388 80),Z4318,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1491 93),(R (R Z5323 u20 20) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),(R Z6058 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z6874 u68 68),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4556,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,Z5438,Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R Z6224 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7362 u75 75),Z3498,Z3498⟩⟩,⟨⟨Z1114,Z4833,Z1114,Z1114⟩,⟨Z1969,Z5603,Z1969,Z1969⟩,⟨Z2778,Z6470,Z2778,Z2778⟩,⟨Z3756,Z7805,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1158,Z4873,Z1158,Z1158⟩,⟨(R u103 Z2027 103),Z5657,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u64 Z2845 64),(R Z6518 u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z285,Z4134,Z285,Z285⟩,⟨Z1332,(R Z5203 u20 20),Z1332,Z1332⟩,⟨(R u108 Z2280 108),Z5860,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3046 u127 127),(R Z6729 u68 68),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z531,Z4382,Z531,Z531⟩,⟨(R u93 Z1529 93),(R Z5358 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2491 49),(R Z6108 u75 75),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3333,Z7011,Z3333,Z3333⟩⟩,⟨⟨Z932,(R Z4712 u120 120),Z932,Z932⟩,⟨Z1819,(R Z5495 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z6284 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,Z7544,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1196,Z5070,Z1196,Z1196⟩,⟨Z2056,(R Z5713 u120 120),Z2056,Z2056⟩,⟨Z2863,Z6558,Z2863,Z2863⟩⟩,⟨⟨Z317,(R Z4254 u20 20),Z317,Z317⟩,⟨Z1382,(R Z5243 u120 120),Z1382,Z1382⟩,⟨(R u109 Z2313 109),(R Z5984 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3070 64),(R Z6810 u68 68),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z696,(R Z4455 u120 120),Z696,Z696⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5383 u20 20),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),Z6150,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3393,(R Z7107 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z983,(R Z4780 u120 120),Z983,Z983⟩,⟨(R u108 Z1855 108),Z5529,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2674,Z6394,Z2674,Z2674⟩,⟨Z3633,(R Z7692 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3982,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1222 u20 20),Z5109,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2157 u44 44),(R Z5747 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2970,Z6606,Z2970,Z2970⟩⟩,⟨⟨Z360,(R Z4295 u20 20),Z360,Z360⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5303 u120 120),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2332 45),(R Z6020 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,(R Z6850 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4531,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5413 u20 20) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6196 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,(R Z7311 u75 75),Z3460,Z3460⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4809 u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1945,Z5572,Z1945,Z1945⟩,⟨Z2748,Z6438,Z2748,Z2748⟩,⟨Z3690,Z7754,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4016,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1252 u120 120),Z5162,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2215,Z5808,Z2215,Z2215⟩,⟨Z2995,Z6666,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z399 80),Z4332,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1495 93),(R Z5330 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6066,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3279 64),(R Z6903 u74 74),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z901,(R Z4606 u120 120),Z901,Z901⟩,⟨Z1759,Z5449,Z1759,Z1759⟩,⟨(R u49 Z2578 49),(R Z6242 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3505,(R Z7368 u75 75),Z3505,Z3505⟩⟩,⟨⟨Z1119,Z4844,Z1119,Z1119⟩,⟨Z1974,Z5608,Z1974,Z1974⟩,⟨(R Z2783 u120 120),Z6478,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3763,Z7813,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,Z4889,Z1167,Z1167⟩,⟨Z2041,Z5667,Z2041,Z2041⟩,⟨(R u64 Z2849 64),(R Z6526 u92 92),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z293,Z4146,Z293,Z293⟩,⟨(R Z1355 u92 92),Z5213,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5869 u120 120),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3050 u127 127),(R (R Z6755 u68 68) u74 74),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4388,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5363 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2495 49),Z6122,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,(R Z7055 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R Z957 u20 20),Z4724,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1825,(R Z5503 u120 120),Z1825,Z1825⟩,⟨Z2640,Z6356,Z2640,Z2640⟩,⟨Z3586,Z7607,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,(R Z5079 u20 20),Z1200,Z1200⟩,⟨(R u103 Z2061 103),Z5722,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2921 113),Z6570,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z329,(R Z4265 u20 20),Z329,Z329⟩,⟨(R Z1408 u92 92),Z5263,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),(R Z5992 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u108 Z3092 108),(R (R Z6829 u68 68) u92 92),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z745 u16 16),Z4476,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5387 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6158,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3417,Z7165,Z3417,Z3417⟩⟩,⟨⟨Z988,(R Z4788 u20 20),Z988,Z988⟩,⟨(R Z1867 u68 68),Z5537,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2678,Z6410,Z2678,Z2678⟩,⟨Z3641,(R Z7707 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3991,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1228,(R Z5123 u120 120),Z1228,Z1228⟩,⟨(R u108 Z2164 108),(R Z5779 u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2978,Z6614,Z2978,Z2978⟩⟩,⟨⟨Z369,(R (R Z4300 u20 20) u120 120),Z369,Z369⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5308 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2336 45),(R Z6034 u74 74),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u63 Z3266 63) 64),(R Z6854 u68 68),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u80 Z823 80),(R Z4538 u120 120),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6204 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,(R Z7333 u75 75),Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1083 93),Z4817,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z5579,Z1951,Z1951⟩,⟨Z2755,(R Z6450 u92 92),Z2755,Z2755⟩,⟨Z3710,Z7771,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4032,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z5176,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,Z5814,Z2229,Z2229⟩,⟨(R u63 Z3000 63),Z6678,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4342,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1499 93),(R (R Z5336 u20 20) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z6078,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3283 64),(R Z6948 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4659 u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1763,Z5461,Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3531,(R Z7374 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z1134,Z4850,Z1134,Z1134⟩,⟨(R u103 Z2008 103),Z5618,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2787,Z6486,Z2787,Z2787⟩,⟨Z3793,Z7846,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1173,Z4895,Z1173,Z1173⟩,⟨Z2045,(R Z5689 u120 120),Z2045,Z2045⟩,⟨Z2853,Z6538,Z2853,Z2853⟩⟩,⟨⟨Z297,(R Z4175 u120 120),Z297,Z297⟩,⟨(R (R Z1359 u74 74) u92 92),Z5219,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z5962 u68 68) u74 74),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3054,(R (R Z6766 u68 68) u75 75),Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4403,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5370 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6130,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,(R Z7059 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z967,Z4761,Z967,Z967⟩,⟨Z1834,Z5516,Z1834,Z1834⟩,⟨(R Z2651 u20 20),Z6368,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3594,(R Z7639 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,Z5093,Z1205,Z1205⟩,⟨(R Z2082 u120 120),Z5736,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2946,Z6582,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z345 103),(R Z4275 u20 20),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1412 u75 75),Z5274,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2323 109),(R Z6000 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6834 u68 68) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z776 u75 75),Z4502,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u64 Z1624 64),(R Z5401 u20 20),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2522,(R Z6178 u74 74),Z2522,Z2522⟩,⟨Z3428,(R (R Z7240 u74 74) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z1028,(R (R Z4795 u20 20) u120 120),Z1028,Z1028⟩,⟨(R u109 Z1905 109),Z5546,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2687 49),Z6418,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3647,Z7735,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4001,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1233,Z5143,Z1233,Z1233⟩,⟨(R Z2187 u74 74),(R Z5784 u120 120),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2985,Z6622,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z381 80),Z4313,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1487 93),(R Z5316 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6050,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z6861 u68 68),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4543,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨(R u113 Z2554 113),(R Z6216 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,(R (R Z7345 u75 75) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z1107,Z4824,Z1107,Z1107⟩,⟨Z1963,Z5588,Z1963,Z1963⟩,⟨Z2760,Z6458,Z2760,Z2760⟩,⟨Z3733,Z7784,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z249,Z4038,Z249,Z249⟩,⟨Z1309,Z5184,Z1309,Z1309⟩,⟨(R u108 Z2271 108),Z5845,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3009,Z6690,Z3009,Z3009⟩⟩,⟨⟨Z466,(R Z4356 u120 120),Z466,Z466⟩,⟨(R u29 Z1505 29),(R Z5345 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6086,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3319,(R Z6982 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z922,(R Z4695 u120 120),Z922,Z922⟩,⟨Z1789,Z5474,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z6260 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3540,(R Z7514 u92 92),Z3540,Z3540⟩⟩,⟨⟨Z1143,Z4856,Z1143,Z1143⟩,⟨(R u103 Z2015 103),(R Z5634 u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2810 u39 39),(R Z6498 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36169 ok36169)
