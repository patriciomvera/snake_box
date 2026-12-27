import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s37545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872496543863466164312) (lf 9076770962947600744504) (lf 57349)) (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 8855392030659290234956) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401323098192) (lf 8707601867903835865096) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 5033287691) (lf 3547567) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 117661971955796) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323589) (lf 936833944040112140) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121032805) (lf 8707601870102859120652) (lf 8121032805) (lf 8121032805))) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 98967589650476) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 1071946881670430756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826572574823) (lf 6051207677487115059220) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546511) (lf 3252619) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 8855401024664405458996) (lf 4362592303) (lf 4362592303)) (node (lf 778323) (lf 1130534362313244752) (lf 778323) (lf 778323)) (node (lf 136905641320661) (lf 101166076067876) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2483134469) (lf 1121531563521802424) (lf 114362363281476) (lf 2483134469)) (node (lf 12684992677) (lf 1474612) (lf 12684992677) (lf 12684992677)) (node (lf 48933703852041) (lf 139654889193596) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990891) (lf 9002839845076273135624) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 3391773) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702322573461) (lf 139654889193596) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 1130537656418992142) (lf 6510223437) (lf 6510223437)) (node (lf 1117020816129425608) (lf 8707836057283482812428) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 954862087049461892) (lf 3424597) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136351858475188) (lf 138550008840236) (lf 136351858475188) (lf 136351858475188)) (node (lf 135804250415303) (lf 1130534359494672422) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144046262788341934) (lf 127553281785876) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 8855392018564662329398) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 16846094424) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513076) (lf 118758262374436) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1105927) (lf 14020088513050138345532) (lf 118760544075846) (lf 1105927)) (node (lf 11142328850567594819598) (lf 109964048269376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906181) (lf 747682759421771784) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 8560226073697495678984) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154239499) (lf 3211559) (lf 3154239499) (lf 3154239499)) (node (lf 31339772698647) (lf 131951865233436) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150867) (lf 1130533258775068692) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930605) (lf 6125057700878335901710) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985488007) (lf 3539297) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 112161863598126) (lf 1564827) (lf 1564827)) (node (lf 53332287348821) (lf 1071957876786708536) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175194321) (lf 7305739397988488773654) (lf 16175194321) (lf 16175194321))) (node (node (lf 3691372583) (lf 123155772080156) (lf 3691372583) (lf 3691372583)) (node (lf 11953940561512800755716) (lf 139650862661696) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8389369885) (lf 1130538762775740532) (lf 8389369885) (lf 8389369885)) (node (lf 136905775538391) (lf 107763280150566) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 13355835527) (lf 1148555360443547838) (lf 135253889826896) (lf 13355835527)) (node (lf 16174817455) (lf 138551887888456) (lf 16174817455) (lf 16174817455)) (node (lf 15772246155) (lf 1130534357481406472) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 5534662810227242549260) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435924489) (lf 3424567) (lf 5435924489) (lf 5435924489)) (node (lf 135802102669463) (lf 9150368773764572102686) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762089264516544363790356) (lf 1130538756467507222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057823917) (lf 8560117990604973473806) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269899) (lf 3211631) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 9298023803242437673012) (lf 8389107765) (lf 8389107765)) (node (lf 136903762043093) (lf 1130538759554515012) (lf 136903762043093) (lf 136903762043093)) (node (lf 9224480056519836713138) (lf 129752439291926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2617548809) (lf 136350046027806) (lf 2617548809) (lf 2617548809)) (node (lf 1468229559387750471) (lf 8855392028460266979400) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 8523604055) (lf 6051198663690790535176) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363702) (lf 7674728341350577111096) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1161938600137375748) (lf 136905775554793) (lf 129754720993336) (lf 1161938600137375748)) (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 131955623329876) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101272273) (lf 7231871349203642138632) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476787339) (lf 3408145) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 139652204838996) (lf 31339638464533) (lf 31339638464533)) (node (lf 121509793800333) (lf 1130533258238197772) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161865) (lf 7305658327697637818380) (lf 7584161865) (lf 7584161865))) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639543) (lf 9297978762848117375020) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 1130504672680280102) (lf 48934106488855) (lf 48934106488855)) (node (lf 110621361578709332567834670) (lf 7231862348601457147924) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14966579343) (lf 3506553) (lf 14966579343) (lf 14966579343)) (node (lf 4228309023) (lf 7379562420672666271798) (lf 4228309023) (lf 4228309023)) (node (lf 680011) (lf 13959651408) (lf 680011) (lf 680011)) (node (lf 134706483601589) (lf 8707745998485074772004) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630814725) (lf 1024123) (lf 8707908145663846449220) (lf 4630814725)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (node (lf 119310502125765) (lf 9150666042126304673878) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 7674728314962298044424) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3522845) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 9371720694350722990108) (lf 101716973625493) (lf 101716973625493)) (node (lf 7584096337) (lf 738675560972320788) (lf 7584096337) (lf 7584096337)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836371475) (lf 3211609) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 8855446056262632734764) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 16845684774) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946257) (lf 7231862349700968775702) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29140078338053) (lf 3539327) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047702584) (lf 109964048269376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1663131) (lf 1130538761970434152) (lf 1663131) (lf 1663131)) (node (lf 9298276040562678857908) (lf 127554355527716) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1543626759) (lf 1139548161054572732) (lf 135253218738246) (lf 1543626759)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (node (lf 119311039013001) (lf 882790748243132424) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 8560262102494514708488) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879698046982) (lf 3424553) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93694038668630720082395158) (lf 8855392004271011168284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 16845537300) (lf 14430134419) (lf 14430134419)) (node (lf 68726792233005) (lf 7969732108252646506510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 819742003734659206) (lf 3309923) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056371) (lf 138550143057966) (lf 2056371) (lf 2056371)) (node (lf 66526963769431) (lf 1130538758749208632) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175145169) (lf 8707691947592964833302) (lf 16175145169) (lf 16175145169))) (node (node (lf 56628540203047) (lf 139648446742556) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 8855446067257749012544) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101304989) (lf 6124949611188743929864) (lf 15101304989) (lf 15101304989)) (node (lf 140204444672183) (lf 108862791794726) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 130856380121176) (lf 7305658333200028598407)) (node (lf 131954281660588) (lf 117661435084876) (lf 131954281660588) (lf 131954281660588)) (node (lf 59928551710789) (lf 16845438984) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 6051198665889813790732) (lf 15638257863) (lf 15638257863))) (node (node (lf 149538950184968) (lf 3473723) (lf 149538950184968) (lf 149538950184968)) (node (lf 105015642742935) (lf 9150404802561591132190) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 1130494776941264932) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127590605) (lf 8560181040999756775438) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164998020038606860) (lf 3408241) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 7896107282434980642868) (lf 12953559221) (lf 12953559221)) (node (lf 123709622493385) (lf 1130531063107223622) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329415221) (lf 7231871364596804927524) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7046750217) (lf 98967589650476) (lf 7046750217) (lf 7046750217)) (node (lf 1468229559387742214) (lf 8855401035659521736776) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 17114603743) (lf 6051207670890045292552) (lf 17114603743) (lf 17114603743)) (node (lf 9372058511608756486326) (lf 7969885253729721565240) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1138823) (lf 136905775456441) (lf 7674737355146901635140) (lf 1138823)) (node (lf 11068532857727317475340) (lf 131953073193006) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 942181) (lf 8707610875103090622472) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 3358995) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 139652339056726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707800064226900869260) (lf 16845471756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915977) (lf 7969822179145682452492) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705081) (lf 109962706092076) (lf 8120705081) (lf 8120705081)) (node (lf 52232641372183) (lf 1130512369261789222) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203907735783) (lf 8707601874500905631764) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15101075615) (lf 3375485) (lf 15101075615) (lf 15101075615)) (node (lf 8523341855) (lf 7896107283534492270646) (lf 8523341855) (lf 8523341855)) (node (lf 1810643) (lf 1130533263338471512) (lf 1810643) (lf 1810643)) (node (lf 136905641205973) (lf 8560181053094384680996) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13221568645) (lf 2072827) (lf 130855037943876) (lf 13221568645)) (node (lf 130303739076749) (lf 112162400469046) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 1130480481410842632) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 9076680864566774104072) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907278172292) (lf 3473695) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322458773) (lf 7822284264148849655836) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 828747553519894548) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943787) (lf 6789077437138304417806) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256632915856606773254) (lf 3440987) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178124558540946620442) (lf 98967723868206) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116066455) (lf 1130512370469748792) (lf 135804116066455) (lf 135804116066455)) (node (lf 1657386792662171728) (lf 8707601875600417259542) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 125906229502117) (lf 98966515908636) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028280) (lf 9298059838636526469184) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321741) (lf 1130537662727225452) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511223) (lf 7231952430489609371686) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 4764917767) (lf 14093884496544902529118) (lf 118761215164496) (lf 4764917767)) (node (lf 16040583343) (lf 138551351017536) (lf 16040583343) (lf 16040583343)) (node (lf 7969930299079227113608) (lf 936833943771676680) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 8707908112678497615880) (lf 1892455) (lf 1892455))) (node (node (lf 86871016292486) (lf 3506477) (lf 86871016292486) (lf 86871016292486)) (node (lf 101717107957927) (lf 9372080982320913285148) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158341) (lf 828747553654112278) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104396091627) (lf 9076536752677232869390) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 963870386419851398) (lf 3228009) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 100067638165556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 66526426865737) (lf 972885282054144068) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986896947) (lf 107762206408726) (lf 7986896947) (lf 7986896947))) (node (node (lf 127005338427527) (lf 100066161770526) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377182341) (lf 8855355999663247949896) (lf 125908377182341) (lf 125908377182341)) (node (lf 16980353229) (lf 8559919828922833928200) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421719) (lf 8560262118987189125158) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 9195012228) (lf 3285391) (lf 134155988795496) (lf 9195012228)) (node (lf 3691421747) (lf 139651667968076) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 1130485979237498892) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 8559964867118130970636) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3408193) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 131951999451166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 1130511269615927332) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007368016167116) (lf 114358739402766) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12684861581) (lf 3391859) (lf 12684861581) (lf 12684861581)) (node (lf 12685058221) (lf 9371846808334429126708) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905638600) (lf 1130538759688732742) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329300533) (lf 8707610890496253411364) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7046897673) (lf 112161729380396) (lf 7046897673) (lf 7046897673)) (node (lf 127008023044231) (lf 9372026963314640552008) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114587295) (lf 7969669054559328321544) (lf 17114587295) (lf 17114587295)) (node (lf 66528440393785) (lf 108863999754296) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1089541) (lf 136905641107641) (lf 7969930296323065118788) (lf 1089541)) (node (lf 11611234445) (lf 100067638165556) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745221) (lf 136355548954736) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925349) (lf 7674674271766769500168) (lf 1925349) (lf 1925349))) (node (node (lf 3020136461) (lf 3162391) (lf 3020136461) (lf 3020136461)) (node (lf 101716973740181) (lf 138554572243056) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 1130511268139532302) (lf 1712209) (lf 1712209)) (node (lf 136905372803273) (lf 7969930265536739541004) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136283269) (lf 3178833) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184565) (lf 8855355984270085161004) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804250415315) (lf 1044926383417786406) (lf 135804250415315) (lf 135804250415315)) (node (lf 140203773452463) (lf 101165002326036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 123158188507292) (lf 3473789) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114341567) (lf 9371864823832450269238) (lf 17114341567) (lf 17114341567)) (node (lf 1827027) (lf 1130538760896692312) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 108862657576996) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074183301) (lf 2072701) (lf 9076734941847163109446) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 131953610063926) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 1130484879457419272) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 8560181037701221892104) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 3227941) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002839869819446395028) (lf 7822338307344378200092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430988) (lf 1130517865612050452) (lf 131956429430988) (lf 131956429430988)) (node (lf 68726792478797) (lf 8559964868217642598414) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10256777044239291965446) (lf 3440993) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548443) (lf 9150449847353957941294) (lf 1548443) (lf 1548443)) (node (lf 9076770979996205891734) (lf 1130522266074546232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192107217) (lf 6789149499130388987926) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 125355869642884) (lf 112160655638556) (lf 125355869642884) (lf 125355869642884)) (node (lf 1613893) (lf 116561118134336) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 1130537662861443182) (lf 8389369941) (lf 8389369941)) (node (lf 69826975162423) (lf 8560118003799113007142) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 11208302727) (lf 140204310388959) (lf 9003074071839315427408) (lf 11208302727)) (node (lf 131403384938639) (lf 116561655005256) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 1044920334828765192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 9003074032256896827400) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3506479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015777091735) (lf 6715398556030482104350) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327403610133) (lf 1130531059885998102) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127639725) (lf 8560036925811680657422) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 221203) (lf 3195245) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 105565196386356) (lf 4362575901) (lf 4362575901)) (node (lf 12691900407449987498056) (lf 1130533261996294212) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16443662515) (lf 114359276273686) (lf 16443662515) (lf 16443662515))) (node (node (lf 126455515504774) (lf 1294366) (lf 126455515504774) (lf 126455515504774)) (node (lf 1026937276696404100) (lf 136352864600136) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1826911) (lf 6124958618387998687240) (lf 1826911) (lf 1826911)) (node (lf 140204310323383) (lf 127554489745446) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13422895238) (lf 3416479) (lf 135256305746036) (lf 13422895238)) (node (lf 12148170899) (lf 1966192) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323595) (lf 1130494775330652172) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266164902) (lf 7231862344203410636812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161436819) (lf 3522881) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 9371909846634584522782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 972867689868099620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298226494919463764140) (lf 118756785979406) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 3277173) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 136351522422836) (lf 16980091053) (lf 16980091053)) (node (lf 1117015867454554312) (lf 1130522267685158992) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 112434676557187077582258228) (lf 7969822192339821985828) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3020251147) (lf 131952938975276) (lf 3020251147) (lf 3020251147)) (node (lf 1035945575462789254) (lf 131955086458956) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 12986944728738600517712) (lf 6125057697579801018376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528306077785) (lf 8781587028970692018232) (lf 66528306077785) (lf 66528306077785)))))) (node (node (node (node (node (lf 155653) (lf 13872496543863466033208) (lf 118759604551736) (lf 155653)) (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 9298113888429124780108) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321433) (lf 9076536749378697986056) (lf 15101321433) (lf 15101321433))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177462849682) (lf 131955623329876) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912724033677) (lf 1130517865075179532) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047258185) (lf 8781388846397831544844) (lf 7047258185) (lf 7047258185))) (node (node (lf 10182836931262867980292) (lf 3260741) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 7822230229749414133804) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834291348) (lf 11007123492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826572574767) (lf 82473304375316) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12819095703) (lf 3277175) (lf 12819095703) (lf 12819095703)) (node (lf 4362592287) (lf 9298122882434240004148) (lf 4362592287) (lf 4362592287)) (node (lf 778315) (lf 1130537660848177232) (lf 778315) (lf 778315)) (node (lf 136905641320629) (lf 7305793448880598712356) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4630618117) (lf 9187586568371679461560) (lf 8560262135479863541828) (lf 4630618117)) (node (lf 11611185293) (lf 116560312827956) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874249) (lf 9150548947436481200212) (lf 57729796874249) (lf 57729796874249)) (node (lf 133056612319460) (lf 9076626821371245559816) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 95118293049483) (lf 3440925) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447589) (lf 9150296715071022415900) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965261) (lf 10403037198) (lf 7583965261) (lf 7583965261)) (node (lf 1117024664621465800) (lf 118756651761676) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7822230220957683957892) (lf 3539285) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136352328261814) (lf 139649520484396) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441649815) (lf 1130537658029604902) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144045712696983726) (lf 134150351650836) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3557138469) (lf 3408255) (lf 3557138469) (lf 3557138469)) (node (lf 17114325167) (lf 8855446061760190873654) (lf 17114325167) (lf 17114325167)) (node (lf 2056403) (lf 1130533264412213352) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618382004) (lf 8707908128071660404772) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1006706695) (lf 139104664527037) (lf 127556637229126) (lf 1006706695)) (node (lf 11745452199) (lf 112163071557696) (lf 11745452199) (lf 11745452199)) (node (lf 119310502109321) (lf 1130494775062216712) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 8707800026287440527368) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080497671) (lf 3227943) (lf 2080497671) (lf 2080497671)) (node (lf 65424767508519) (lf 136349911810076) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309199059) (lf 1071941933398343700) (lf 16309199059) (lf 16309199059)) (node (lf 62129722466349) (lf 6789140487533087719438) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171532423) (lf 3162467) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 117659421818926) (lf 2056383) (lf 2056383)) (node (lf 48934106603593) (lf 1130534360702631992) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507057856721) (lf 7674674279463350894614) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3154436103) (lf 131951865233436) (lf 3154436103) (lf 3154436103)) (node (lf 11953940565910847266820) (lf 8855392024062220468288) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15101305045) (lf 16846323828) (lf 15101305045) (lf 15101305045)) (node (lf 136905775538359) (lf 7674737338654227218470) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 11208417415) (lf 1148555359906676926) (lf 8707908156658962727000) (lf 11208417415)) (node (lf 16174817453) (lf 139651399532616) (lf 16174817453) (lf 16174817453)) (node (lf 128656552321162) (lf 1130537656016338952) (lf 128656552321162) (lf 128656552321162)) (node (lf 6912794663) (lf 6051171644292049518604) (lf 6912794663) (lf 6912794663))) (node (node (lf 149534520999944) (lf 3473719) (lf 149534520999944) (lf 149534520999944)) (node (lf 100617327796375) (lf 9297942726354516951070) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 10403102742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104396091597) (lf 101164599672846) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1286173) (lf 3244399) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 7527172400960118521908) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509769) (lf 16845930564) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007157) (lf 130851950936086) (lf 2007157) (lf 2007157))) (node (node (lf 7046750245) (lf 138549069316126) (lf 7046750245) (lf 7046750245)) (node (lf 1468220762355195910) (lf 9150539933640156676168) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 6376054815) (lf 6124985639985762959368) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968232630) (lf 7969876246530466807864) (lf 9372063017957968232630) (lf 9372063017957968232630))))) (node (node (node (node (lf 1106053) (lf 136905775554777) (lf 130854232637496) (lf 1106053)) (node (lf 59926403915789) (lf 1425454) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 136353669906516) (lf 44535120453641) (lf 44535120453641)) (node (lf 1013431976714764496) (lf 7674593206973476683784) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624270987) (lf 3457297) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 131955757547606) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 1130537656284774412) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205487820872) (lf 7969741114352389636108) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10182981059645553156100) (lf 3227975) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4362543157) (lf 7379562415175108132908) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 882796796832153638) (lf 65426915254295) (lf 65426915254295)) (node (lf 13503521126143666995246) (lf 7305649324896429572116) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 8191210140077751713934) (lf 3539321) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 105565330604086) (lf 8523341879) (lf 8523341879)) (node (lf 1007699) (lf 16846028880) (lf 1007699) (lf 1007699)) (node (lf 139104933028069) (lf 8781532974780047196196) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 9463472261) (lf 1040507) (lf 9076843027138708570180) (lf 9463472261)) (node (lf 15906218125) (lf 139650057355316) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147973) (lf 9298276023513268551766) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 7969876220142187741192) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 3359007) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025317) (lf 7822230220953321111580) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396716473473078755400) (lf 1130493676355878932) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15906726091) (lf 6051198666989325418510) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650327047) (lf 3277145) (lf 30238650327047) (lf 30238650327047)) (node (lf 499739) (lf 9372026947921477763116) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 882806692436803640) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129856913489) (lf 7305649325995941199894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 55528894341157) (lf 86871887822876) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702584) (lf 7822320312737077985344) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9224371956932425629850) (lf 15570526312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023543) (lf 129753378816036) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 1139548160517701820) (lf 8560262142076933308496) (lf 2617368583)) (node (lf 11745419407) (lf 123158187999296) (lf 11745419407) (lf 11745419407)) (node (lf 128107132035209) (lf 1130511267736879112) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 8707836055084459556872) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 3375405) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 9298113862040845713436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309182611) (lf 738675561106538518) (lf 16309182611) (lf 16309182611)) (node (lf 110016824881924623630630988) (lf 8560027918612425900046) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 963857191810515078) (lf 3342691) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1400987) (lf 139649654702126) (lf 1400987) (lf 1400987)) (node (lf 66526426882121) (lf 12349300792) (lf 66526426882121) (lf 66526426882121)) (node (lf 1085498367919587536) (lf 8781478923887937257494) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10847144912193109417990) (lf 94568603549726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713432342661) (lf 9298276011418640646208) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832804045) (lf 6789032397843495747592) (lf 14832804045) (lf 14832804045)) (node (lf 136905775440087) (lf 8560226090190170095654) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1122313) (lf 3195139) (lf 134154915053656) (lf 1122313)) (node (lf 16107700398) (lf 131955086458956) (lf 16107700398) (lf 16107700398)) (node (lf 42336231399437) (lf 698136016963354636) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 6789068428839538032652) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 3506491) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 9371846796239801221150) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319253) (lf 828752501791981604) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104127590573) (lf 9076689875064563744782) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85837127663780156267462668) (lf 3457393) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 8855337974269622157364) (lf 12953559213) (lf 12953559213)) (node (lf 136904298930389) (lf 1130533262130511942) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727597867093) (lf 7305658340891777351716) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3825508361) (lf 100067101294636) (lf 3825508361) (lf 3825508361)) (node (lf 127008023060679) (lf 9371909869724328706120) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321375) (lf 6124994647185017716744) (lf 15101321375) (lf 15101321375)) (node (lf 2039929) (lf 8560181064089500958776) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204359) (lf 136905775325369) (lf 7969885260326791331908) (lf 1204359)) (node (lf 11068532865973856059404) (lf 136351119769646) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852101) (lf 131955757547606) (lf 48933703852101) (lf 48933703852101)) (node (lf 942187) (lf 9076545756577952743432) (lf 942187) (lf 942187))) (node (node (lf 1946263563) (lf 3178773) (lf 1946263563) (lf 1946263563)) (node (lf 93091568025198314593337364) (lf 131956428636256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132620) (lf 738675560569667598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803301) (lf 101164465455116) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 99516339626117) (lf 3244363) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 7822320301741961707564) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 1130517866820010022) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192058031) (lf 90169885884436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 15101075613) (lf 3391869) (lf 15101075613) (lf 15101075613)) (node (lf 12953575607) (lf 8855337975369133785142) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 1071975468972752984) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 8707755005684329529380) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 10000375941) (lf 2089211) (lf 134153572876356) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 1490998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 698136016694919176) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 107761266884616) (lf 7315693605) (lf 7315693605))) (node (node (lf 918820095354028164) (lf 3490079) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 6936804533563976614036) (lf 109961632350236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353737) (lf 1130504671472320532) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224444023324234301610) (lf 7305586271203111387150) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777031044682629126) (lf 3318163) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564861) (lf 7084369475098456277038) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571270) (lf 936849887965347896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662138960) (lf 9002749780780306956310) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 125906229436549) (lf 100066027552796) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223011896) (lf 112163071557696) (lf 175926223011896) (lf 175926223011896)) (node (lf 8389402717) (lf 15838961772) (lf 8389402717) (lf 8389402717)) (node (lf 66528440148023) (lf 7305739406784581795878) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 4765048839) (lf 14093884496544902529086) (lf 9076843033735778336848) (lf 4765048839)) (node (lf 16040452239) (lf 139650862661696) (lf 16040452239) (lf 16040452239)) (node (lf 8560226109437932765320) (lf 1130517864806744072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 9076842994153359736840) (lf 7449944167) (lf 7449944167))) (node (node (lf 95667109314694) (lf 3522861) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957911) (lf 94568603549726) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 1130504671606538262) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057873101) (lf 90169483231246) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7896026205551422750854) (lf 3260777) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 7822239241346715402292) (lf 1548349) (lf 1548349)) (node (lf 66526963769417) (lf 1130522266879852612) (lf 66526963769417) (lf 66526963769417)) (node (lf 111830139851395719213236274) (lf 108861718052886) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 127005875298439) (lf 105563719991326) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026937276964864197) (lf 9371864833728054919240) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14832738461) (lf 76974940848136) (lf 14832738461) (lf 14832738461)) (node (lf 140204310421687) (lf 118758396592166) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 109960357789828) (lf 3293443) (lf 135255500439656) (lf 109960357789828)) (node (lf 3557187603) (lf 1736788) (lf 3557187603) (lf 3557187603)) (node (lf 59928551661581) (lf 738675560435449868) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 82472767504396) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 3440961) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 136350046027806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 891802896575283236) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298240007368016167084) (lf 8560262105793049591822) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14832345229) (lf 3178869) (lf 14832345229) (lf 14832345229)) (node (lf 12685058205) (lf 8855355988668131672116) (lf 12685058205) (lf 12685058205)) (node (lf 1117015867454570708) (lf 13288824902) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727329169461) (lf 91270471270436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1333122668064702472) (lf 1409068) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 126458200129735) (lf 9298276015816687157320) (lf 126458200129735) (lf 126458200129735)) (node (lf 1144037465621446814) (lf 8559964864919107715080) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 66528440295513) (lf 7969930289725995352120) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 872488965) (lf 136904835801273) (lf 8560226106682844512324) (lf 872488965)) (node (lf 15906218155) (lf 105565196386356) (lf 15906218155) (lf 15906218155)) (node (lf 48933166948361) (lf 139654083887216) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990885) (lf 7969822176946659196936) (lf 1990885) (lf 1990885))) (node (node (lf 5167620109) (lf 3211543) (lf 5167620109) (lf 5167620109)) (node (lf 134702591025331) (lf 139654083887216) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395977) (lf 936833944174329870) (lf 53331750395977) (lf 53331750395977)) (node (lf 9150666052579048063176) (lf 8560226075896518934540) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 810733704834072708) (lf 3211601) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 116559775957036) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441748119) (lf 1130531060959739942) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144046262788374758) (lf 114359142055956) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 123158188507292) (lf 3506557) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292335) (lf 116560447045686) (lf 12819292335) (lf 12819292335)) (node (lf 1827019) (lf 14496235547) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 114360215797796) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221666949) (lf 14020088513050675347548) (lf 114362497499206) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 136351656640566) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013061) (lf 1130485978969063432) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906709733) (lf 9076689871766028861448) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453707908) (lf 3260709) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857884217955877012) (lf 9298077833243826683932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131956429430984) (lf 1130522263658627092) (lf 131956429430984) (lf 131956429430984)) (node (lf 68726792478765) (lf 8707538820807587446798) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615985488019) (lf 3473761) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 9298023799943902789678) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061472918) (lf 1044936279022436408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175194349) (lf 8560036930209727168534) (lf 16175194349) (lf 16175194349))) (node (node (lf 125356406513796) (lf 1277980) (lf 125356406513796) (lf 125356406513796)) (node (lf 46734412161093) (lf 131954281152576) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1108016360619688046) (lf 6241820701) (lf 6241820701)) (node (lf 69826975031351) (lf 8707691956389057855526) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355786375) (lf 140204310388927) (lf 129756331606096) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 117661166649416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1486246156249423882) (lf 1130531058946473992) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 7986864231) (lf 129751499767816) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739465) (lf 3391797) (lf 1006739465) (lf 1006739465)) (node (lf 135802505339063) (lf 7527055295275178770462) (lf 135802505339063) (lf 135802505339063)) (node (lf 51132995510293) (lf 1130533258909286422) (lf 51132995510293) (lf 51132995510293)) (node (lf 130307900154029) (lf 91268994875406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286299) (lf 3244397) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 7822284277342989189172) (lf 8389140541) (lf 8389140541)) (node (lf 12691900407449987481672) (lf 1071964473856475204) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16577880275) (lf 118757322850326) (lf 16577880275) (lf 16577880275))) (node (node (lf 126456052375686) (lf 116558836432926) (lf 126456052375686) (lf 126456052375686)) (node (lf 1026937276964839556) (lf 138551887888456) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6510338135) (lf 6789041405042750504968) (lf 6510338135) (lf 6510338135)) (node (lf 140204310192311) (lf 129753513033766) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13422895236) (lf 3449251) (lf 13422895236) (lf 13422895236)) (node (lf 16308936883) (lf 2031736) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 828747552983023628) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 7305649320498383061004) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9150666011339979096094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 972867687720615972) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298240007367613317292) (lf 8707908115977032499214) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551816850382935736334) (lf 3309941) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091037) (lf 138550545711156) (lf 16980091037) (lf 16980091037)) (node (lf 778333) (lf 1044949473161969744) (lf 778333) (lf 778333)) (node (lf 112434528969722038816768052) (lf 8560118002699601379364) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7181017131) (lf 136350985551916) (lf 7181017131) (lf 7181017131)) (node (lf 126458200121478) (lf 136353133035596) (lf 126458200121478) (lf 126458200121478)) (node (lf 1585320401457348696) (lf 6789140484234552836104) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528306077753) (lf 9076734934150581715000) (lf 66528306077753) (lf 66528306077753)))))) (node (node (node (node (node (lf 155655) (lf 13872496543862660726840) (lf 8707908139066776682552) (lf 155655)) (node (lf 15772016811) (lf 105564793733166) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 9371900864724097204300) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321425) (lf 90169080578056) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476770955) (lf 3244301) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (node (lf 130306155323533) (lf 972862741059141644) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642313) (lf 9002749775282748817420) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981059645553156114) (lf 3293509) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4362543159) (lf 9297969755648862617644) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 16845668388) (lf 1761367) (lf 1761367)) (node (lf 69826438324271) (lf 6125057704176870785044) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14966579351) (lf 3424633) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 8855446060660679245876) (lf 8523358271) (lf 8523358271)) (node (lf 1007711) (lf 1130538760359821392) (lf 1007711) (lf 1007711)) (node (lf 139104664576213) (lf 7969876235535350530084) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483200005) (lf 1121531562716496056) (lf 8707836088069808390212) (lf 2483200005)) (node (lf 15906218149) (lf 131953475846196) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745161) (lf 9150666041026793046100) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 101164197019656) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 3473693) (lf 112710479093899) (lf 112710479093899)) (node (lf 103916265447573) (lf 94568469331996) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 16845488142) (lf 6510223433) (lf 6510223433)) (node (lf 1117024664621449416) (lf 8707908114877520871436) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 954862087519248516) (lf 3359063) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136352328261812) (lf 8855392013067104190508) (lf 136352328261812) (lf 136352328261812)) (node (lf 135804250415255) (lf 1130538757541249062) (lf 135804250415255) (lf 135804250415255)) (node (lf 1974385) (lf 6125057705276382412822) (lf 1974385) (lf 1974385))) (node (node (lf 6778363941) (lf 3473791) (lf 6778363941) (lf 6778363941)) (node (lf 17114325151) (lf 9298239977124063477814) (lf 17114325151) (lf 17114325151)) (node (lf 1728667) (lf 1130534363923857512) (lf 1728667) (lf 1728667)) (node (lf 9150688575524852891828) (lf 9003056033251550101540) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2617319431) (lf 1139548161054703836) (lf 129755660517446) (lf 2617319431)) (node (lf 11745452175) (lf 1572928) (lf 11745452175) (lf 11745452175)) (node (lf 128106595131529) (lf 828747552714588168) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 9076734907762302648328) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239495) (lf 3260711) (lf 3154239495) (lf 3154239495)) (node (lf 65424767508503) (lf 138548935098396) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916691) (lf 1130534358286712852) (lf 14295916691) (lf 14295916691)) (node (lf 68726792429645) (lf 7231862345302922264590) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 118209782210711) (lf 3195235) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 131953073193006) (lf 1466539) (lf 1466539)) (node (lf 66526426882133) (lf 1130537659237564472) (lf 66526426882133) (lf 66526426882133)) (node (lf 16175177961) (lf 7969822184643240591382) (lf 16175177961) (lf 16175177961))) (node (node (lf 6912598055) (lf 136349911810076) (lf 6912598055) (lf 6912598055)) (node (lf 11953940565911115702276) (lf 9150539929242110165056) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101305037) (lf 16846340214) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672231) (lf 8560181054193896308774) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 13355901063) (lf 9408965512754617893054) (lf 127557845188696) (lf 13355901063)) (node (lf 12886327468) (lf 1671244) (lf 12886327468) (lf 12886327468)) (node (lf 1679437) (lf 1130538755527983112) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 6789041407241773760524) (lf 16040927463) (lf 16040927463))) (node (node (lf 149538950201356) (lf 3359035) (lf 149538950201356) (lf 149538950201356)) (node (lf 135801968418983) (lf 9371729702649489375262) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530437) (lf 16845553686) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104396091565) (lf 107761669537806) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10478020865789331144716) (lf 3285391) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 109963242962996) (lf 8389107757) (lf 8389107757)) (node (lf 136904298930391) (lf 1130517868967493702) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727597867123) (lf 135249997512726) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3825524745) (lf 139648580960286) (lf 3825524745) (lf 3825524745)) (node (lf 1468229558448218118) (lf 9298113886230101524552) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 8523603999) (lf 6789068426640514777096) (lf 8523603999) (lf 8523603999)) (node (lf 9150697582724241866934) (lf 8560172056890246201400) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1138821) (lf 136905775554745) (lf 134152767569976) (lf 1138821)) (node (lf 11068316684945203691532) (lf 116559910174766) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745223) (lf 138552693194836) (lf 57730333745223) (lf 57730333745223)) (node (lf 843877) (lf 7969741112153366380552) (lf 843877) (lf 843877))) (node (node (lf 13624500363) (lf 3490065) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 136353804124246) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132676) (lf 1107970729880502284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803303) (lf 91268860657676) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516339626131) (lf 3260743) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023605) (lf 105564659515436) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426781003847) (lf 1130511269750145062) (lf 65426781003847) (lf 65426781003847)) (node (lf 140203907735787) (lf 7969732111551181389844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12953313437) (lf 3187075) (lf 12953313437) (lf 12953313437)) (node (lf 4228243487) (lf 9150449851752004452406) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608356753915930) (lf 1044953871208480856) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028053) (lf 107763145932836) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 10000343173) (lf 1007731) (lf 127556503011396) (lf 10000343173)) (node (lf 103915460010125) (lf 105565330604086) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 9298276037806919712880) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 8560172030501967134728) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3408159) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 7379562406379015110684) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 747682760227078164) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906726059) (lf 6051207674188580175886) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836371463) (lf 3359067) (lf 47830836371463) (lf 47830836371463)) (node (lf 516139) (lf 9372080991117006307372) (lf 516139) (lf 516139)) (node (lf 135804653068487) (lf 1130511270958104632) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129722695761) (lf 7969732112650693017622) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10773348927599370608644) (lf 94568469331996) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1441187619047702584) (lf 8855337980866691924032) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 16846225512) (lf 1810525) (lf 1810525)) (node (lf 69827109511283) (lf 130852890460196) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 4764852231) (lf 9335178535360133824700) (lf 8707836094666878156880) (lf 4764852231)) (node (lf 16040452263) (lf 131954281152576) (lf 16040452263) (lf 16040452263)) (node (lf 128107668906121) (lf 891797947497889800) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 9076770936559321677832) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 3391789) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 9371900838335818137628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089988771796639890) (lf 747682760361295894) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 110016382146554406048989228) (lf 8781388847497343172622) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870386419851410) (lf 3178857) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056363) (lf 7084369478396991160372) (lf 2056363) (lf 2056363)) (node (lf 53332287332425) (lf 16845832248) (lf 53332287332425) (lf 53332287332425)) (node (lf 1990771) (lf 9076626829067826954262) (lf 1990771) (lf 1990771))) (node (node (lf 100617059360903) (lf 95668115193886) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 112163608428616) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353237) (lf 7674476113383164837896) (lf 16980353237) (lf 16980353237)) (node (lf 136905775440055) (lf 8707800042780114944038) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4899020805) (lf 3219847) (lf 135254426697816) (lf 4899020805)) (node (lf 16107700396) (lf 136353133035596) (lf 16107700396) (lf 16107700396)) (node (lf 59928820162629) (lf 1130481581190922252) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 6051207673089068548108) (lf 16577847527) (lf 16577847527))) (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505322647) (lf 9150503881753393463326) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771141) (lf 1130504672546062372) (lf 134704738771141) (lf 134704738771141)) (node (lf 130307497500845) (lf 8560226076996030562318) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10537312397) (lf 3482023) (lf 10537312397) (lf 10537312397)) (node (lf 12953559197) (lf 9150485879449511854132) (lf 12953559197) (lf 12953559197)) (node (lf 136903762026697) (lf 1130534361642156102) (lf 136903762026697) (lf 136903762026697)) (node (lf 68727597867061) (lf 7969741127546529169444) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7046897701) (lf 105564659515436) (lf 7046897701) (lf 7046897701)) (node (lf 118210990497927) (lf 9150593976835685220424) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587351) (lf 6789077433839769534472) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393833) (lf 9002902921859335503928) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1204363) (lf 136905641238745) (lf 8560181070686570725444) (lf 1204363)) (node (lf 11068532865973856010252) (lf 138550143057966) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 136353804124246) (lf 57729796874309) (lf 57729796874309)) (node (lf 1594336947366314084) (lf 91268592222216) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 3020005387) (lf 3195157) (lf 3020005387) (lf 3020005387)) (node (lf 93091568025198314593222676) (lf 139653010145376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854107422429315212) (lf 1130494775464869902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388489) (lf 107761535320076) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117108525670533) (lf 3293515) (lf 117108525670533) (lf 117108525670533)) (node (lf 136901614297269) (lf 8855337969871575646252) (lf 136901614297269) (lf 136901614297269)) (node (lf 103367511432038939215151126) (lf 972868789379727398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203907735727) (lf 6789149498030877360148) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12886196380) (lf 3416479) (lf 12886196380) (lf 12886196380)) (node (lf 12953575599) (lf 9150485880549023481910) (lf 12953575599) (lf 12953575599)) (node (lf 2056413) (lf 1130534362850115672) (lf 2056413) (lf 2056413)) (node (lf 136905641074869) (lf 9002902910864219226148) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 11074117765) (lf 2056435) (lf 7969930297422576746566) (lf 11074117765)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 1130481580922486792) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564549) (lf 7674737322161552801800) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 3178789) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 8855337961075482624028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 1130511268542185492) (lf 123159329734856) (lf 123159329734856)) (node (lf 1941613) (lf 7674521152677973508110) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044239291965458) (lf 3375457) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 8191327264458147414166) (lf 1130517868027969592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792527921232) (lf 9076536757075279380502) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 98967590576260) (lf 105563585773596) (lf 98967590576260) (lf 98967590576260)) (node (lf 1581247) (lf 7822338327135587500096) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 16846258284) (lf 6510321693) (lf 6510321693)) (node (lf 69826975260759) (lf 7674674288259443916838) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 9597689991) (lf 14093884496544902398014) (lf 127557308317776) (lf 9597689991)) (node (lf 96218744414351) (lf 112163608428616) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 972862740790706184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986815079) (lf 127552476479496) (lf 7986815079) (lf 7986815079))) (node (node (lf 95668115988618) (lf 3359023) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802102669491) (lf 9150359766565317345310) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610181) (lf 1130511268676403222) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057873069) (lf 7305658328797149446158) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 237595) (lf 3309929) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 9297978767246163886132) (lf 4362575925) (lf 4362575925)) (node (lf 12691900407449987498068) (lf 1044942876092203076) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577896691) (lf 8560226081394077073430) (lf 16577896691) (lf 16577896691))) (node (node (lf 100067236438150) (lf 109961766567966) (lf 100067236438150) (lf 100067236438150)) (node (lf 954875284611965060) (lf 116561655005256) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16980353181) (lf 5534662808028219293704) (lf 16980353181) (lf 16980353181)) (node (lf 135805995245751) (lf 8707908129171172032550) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 109960357789828) (lf 3318163) (lf 134156257230956) (lf 109960357789828)) (node (lf 7717953587) (lf 1753174) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947084) (lf 1130493675819008012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 6125057699778824273932) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3473729) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 138549069316126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1130512369127571492) (lf 121510330671253) (lf 121510330671253)) (node (lf 8855504637150434525356) (lf 8707836058382994440206) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 103914386137229) (lf 3195253) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091061) (lf 116560312827956) (lf 16980091061) (lf 16980091061)) (node (lf 1117012018962530504) (lf 16845946950) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 112434676557187077582389332) (lf 7231952429390097743908) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 117661167575174) (lf 9372062992111659581512) (lf 117661167575174) (lf 117661167575174)) (node (lf 1843297) (lf 8707538817509052563464) (lf 1843297) (lf 1843297)) (node (lf 66528440295481) (lf 8560226100085774745656) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 4630585349) (lf 1121531563521933528) (lf 8707800059272789360708) (lf 4630585349)) (node (lf 95119232770189) (lf 109963242962996) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 138555109113976) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 8560117987306438590472) (lf 1925351) (lf 1925351))) (node (node (lf 5167751181) (lf 3277079) (lf 5167751181) (lf 5167751181)) (node (lf 99517816152213) (lf 138555109113976) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 1130522263255973902) (lf 5436448841) (lf 5436448841)) (node (lf 1117024664621465828) (lf 114358605185036) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 954848892909928580) (lf 3244369) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1116998273120780468) (lf 131952938975276) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610110881991) (lf 1130533259983028262) (lf 122610110881991) (lf 122610110881991)) (node (lf 1080995317913796782) (lf 118757188632596) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15033958558) (lf 3539325) (lf 15033958558) (lf 15033958558)) (node (lf 12819292319) (lf 136351656640566) (lf 12819292319) (lf 12819292319)) (node (lf 2056415) (lf 14496784472) (lf 2056415) (lf 2056415)) (node (lf 134705544077493) (lf 8560262117887677497380) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221798021) (lf 14020088513050675347516) (lf 8560262136579375169606) (lf 13221798021)) (node (lf 11142328842320922066958) (lf 138550679928886) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035269) (lf 738675560167014408) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 108860778528776) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3309861) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 9371864809538799108124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1080987069898653896) (lf 1044920335634071572) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68727060930661) (lf 9076473702282449567758) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 118208171532435) (lf 3490145) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 109962840309806) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 1130531062167699512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192074449) (lf 91269531746326) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1026919682631049348) (lf 116558702215196) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565911115726917) (lf 136352327729216) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 8389369933) (lf 1130538762373087342) (lf 8389369933) (lf 8389369933)) (node (lf 113038991888536552793096246) (lf 9002839861568947552294) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 10134610055) (lf 1148555360443678942) (lf 130855843250256) (lf 10134610055)) (node (lf 12953444525) (lf 131954818023496) (lf 12953444525) (lf 12953444525)) (node (lf 15772262603) (lf 1130533257969762312) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 134149546344456) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435940877) (lf 3424565) (lf 5435940877) (lf 5435940877)) (node (lf 101717107859607) (lf 95668115193886) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 1130534358420930582) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104396091621) (lf 7674674275065304383502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1302683) (lf 3260781) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 8855301945472603127860) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509781) (lf 1130534361507938372) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880243) (lf 8707908120375079010326) (lf 16577880243) (lf 16577880243))) (node (node (lf 1035927981531652230) (lf 117658348077086) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 139651399532616) (lf 1630279) (lf 1630279)) (node (lf 8523620447) (lf 8559928836122088685576) (lf 8523620447) (lf 8523620447)) (node (lf 135805189939383) (lf 130853024677926) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 2064508) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 1130504670935449612) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642343) (lf 7969732107153134878732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 95669054717996) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 1044925283906158628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777399830) (lf 3162487) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 8855392017465150701620) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 1130531063778312272) (lf 761939) (lf 761939)) (node (lf 112434676557187076642734132) (lf 8707691955289546227748) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745468587) (lf 138550008840236) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 138552156323916) (lf 1646665) (lf 1646665)) (node (lf 1585320401457348688) (lf 7231862342004387381256) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528305946681) (lf 114361557975096) (lf 66528305946681) (lf 66528305946681)))))) (node (node (node (node (node (lf 155659) (lf 13872496542763149099064) (lf 127555697705016) (lf 155659)) (node (lf 1053937981860438154) (lf 109962840309806) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933703852103) (lf 9150548943038434689100) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101305049) (lf 6789149491433807593480) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624254603) (lf 3244303) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 138552693194836) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960629957) (lf 1130531059214909452) (lf 130306960629957) (lf 130306960629957)) (node (lf 8121098345) (lf 90169349013516) (lf 8121098345) (lf 8121098345))) (node (node (lf 10182981059645083369476) (lf 3162439) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 100067101294636) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426915254343) (lf 828753601303609382) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826438291503) (lf 6789140490831622602772) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12819095695) (lf 3449251) (lf 12819095695) (lf 12819095695)) (node (lf 4228309039) (lf 9372080995515052818484) (lf 4228309039) (lf 4228309039)) (node (lf 778267) (lf 13959299099) (lf 778267) (lf 778267)) (node (lf 139104664576181) (lf 8560172045895129923620) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630683653) (lf 1121530463204868280) (lf 118760409858116) (lf 4630683653)) (node (lf 12684992653) (lf 136351522422836) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614661) (lf 9372081013107238862932) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 7305793433487435923464) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835723) (lf 3490077) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859493557) (lf 9150359765465805717532) (lf 134702859493557) (lf 134702859493557)) (node (lf 7583965257) (lf 1130485979774369812) (lf 7583965257) (lf 7583965257)) (node (lf 7449976939) (lf 127552744914956) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 9371900847131911159852) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 11141341222) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129856946281) (lf 6789140491931134230550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3557072901) (lf 3506559) (lf 3557072901) (lf 3557072901)) (node (lf 1581121) (lf 7527172407557188288576) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 1130537662458789992) (lf 2056395) (lf 2056395)) (node (lf 9298262528114529304756) (lf 9076843009546522525732) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4764803079) (lf 1139548161054703804) (lf 134153707094086) (lf 4764803079)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (node (lf 128107668971721) (lf 1130504670667014152) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 114358336749576) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154370575) (lf 3326247) (lf 3154370575) (lf 3154370575)) (node (lf 65424633159703) (lf 139648446742556) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 1130537656821645332) (lf 16309215443) (lf 16309215443)) (node (lf 68726792429613) (lf 7305649321597894688782) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118209782145159) (lf 3228003) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 136351119769646) (lf 1466523) (lf 1466523)) (node (lf 53332287348809) (lf 1107986673805738040) (lf 53332287348809) (lf 53332287348809)) (node (lf 16175177937) (lf 8560117995003019984918) (lf 16175177937) (lf 16175177937))) (node (node (lf 6912663591) (lf 138548935098396) (lf 6912663591) (lf 6912663591)) (node (lf 117111747322053) (lf 9298113881832055013440) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980386013) (lf 6051162634893771505672) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672215) (lf 8781541983078813581350) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 129756868477016) (lf 13356032135)) (node (lf 16107552940) (lf 116561923440716) (lf 16107552940) (lf 16107552940)) (node (lf 44535388921925) (lf 10402988040) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 78074720927756) (lf 16577798375) (lf 16577798375))) (node (node (lf 149538950201352) (lf 3391803) (lf 149538950201352) (lf 149538950201352)) (node (lf 135801968418967) (lf 7822230222052832739358) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 747687708499165220) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057627309) (lf 7969885230639977381902) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10478164998020038606868) (lf 3375473) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 7822320306140008218676) (lf 8389107741) (lf 8389107741)) (node (lf 136903762043081) (lf 1130522267014070342) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329415253) (lf 6789149506826970382372) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7046897703) (lf 95669054717996) (lf 7046897703) (lf 7046897703)) (node (lf 12027736550504451858438) (lf 9371900862525073948744) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101321431) (lf 81372987424776) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957162926262) (lf 107764488110136) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1204357) (lf 136905775456473) (lf 135252279214136) (lf 1204357)) (node (lf 11068532865973856059428) (lf 117659421818926) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166964745) (lf 139652204838996) (lf 48933166964745) (lf 48933166964745)) (node (lf 876645) (lf 8560036922513145774088) (lf 876645) (lf 876645))) (node (node (lf 7453250302387237781643) (lf 3522833) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 138552827412566) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117504253868195217548) (lf 10403020812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 7674674273965792755724) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108525670547) (lf 3293511) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639541) (lf 8855301941074556616748) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 891803996086911014) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192090799) (lf 8560027921910960783380) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15100797085) (lf 3219847) (lf 15100797085) (lf 15100797085)) (node (lf 8523341871) (lf 109963377180726) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 1130531064315183192) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 7969885242734605287460) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 11074084997) (lf 1007723) (lf 129755526299716) (lf 11074084997)) (node (lf 130304812884133) (lf 109963377180726) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013063) (lf 698134917183275016) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852630117) (lf 8707745983091911983112) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 3440927) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996881045) (lf 105563585773596) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579145) (lf 1130494775867523092) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943819) (lf 6124994650483552600078) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 3391835) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 7084360467899201519662) (lf 417835) (lf 417835)) (node (lf 122609976533143) (lf 891813891691561016) (lf 122609976533143) (lf 122609976533143)) (node (lf 1657386792662171752) (lf 8560027923010472411158) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99517413499013) (lf 95667980976156) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 9150485886046581620800) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321749) (lf 1130534364192292972) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511255) (lf 134151425392676) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 2617434119) (lf 2089087) (lf 9076770976141740277840) (lf 2617434119)) (node (lf 12819226767) (lf 136352327729216) (lf 12819226767) (lf 12819226767)) (node (lf 8560262142083443769540) (lf 1130512367248523272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 118756383326216) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206178758790) (lf 3457325) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730988573316399126) (lf 9150548916650155622428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 1130494776001740822) (lf 1744981) (lf 1744981)) (node (lf 110016824868412175078228012) (lf 9002749776382260445198) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 963870385950048390) (lf 3211625) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 7379517383576880857140) (lf 2056347) (lf 2056347)) (node (lf 66526963769429) (lf 1130512371275055172) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395))) (node (node (lf 127005875364007) (lf 98966650126366) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 7822338331533634011208) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 7969624018563054534664) (lf 14832803997) (lf 14832803997)) (node (lf 136905775308983) (lf 114360350015526) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 598025) (lf 3260675) (lf 8781713156148537688168) (lf 598025)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 1130484879725854732) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 6124994649384040972300) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3375425) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 117658348077086) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 882795697320525860) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104127393965) (lf 8707800029585975410702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14832345237) (lf 3539313) (lf 14832345237) (lf 14832345237)) (node (lf 16980123837) (lf 9298059832039456702516) (lf 16980123837) (lf 16980123837)) (node (lf 136904298930377) (lf 1130537660177088582) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528305913909) (lf 8560036937906308562980) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7046733833) (lf 109962706092076) (lf 7046733833) (lf 7046733833)) (node (lf 127007083520135) (lf 9150666034429723279432) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038111) (lf 7231799291609604079624) (lf 14967038111) (lf 14967038111)) (node (lf 66528440393817) (lf 9076689898154307928120) (lf 66528440393817) (lf 66528440393817))))) (node (node (node (node (lf 80273610948740) (lf 136905641238713) (lf 108864805060676) (lf 80273610948740)) (node (lf 11611234469) (lf 139649654702126) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 139652339056726) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892581) (lf 7231952413996934955016) (lf 1892581) (lf 1892581))) (node (node (lf 3020005381) (lf 3277077) (lf 3020005381) (lf 3020005381)) (node (lf 101716973740197) (lf 136355548954736) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898083468) (lf 828747553117241358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835899593) (lf 8560181039900245147660) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136348821) (lf 3539277) (lf 117110136348821) (lf 117110136348821)) (node (lf 136902151184567) (lf 9371846803936382615596) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311441748167) (lf 1130522264866586662) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773485231) (lf 7305739396888977145876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15033680028) (lf 3441021) (lf 15033680028) (lf 15033680028)) (node (lf 12953575583) (lf 9371846809433940754486) (lf 12953575583) (lf 12953575583)) (node (lf 1810587) (lf 1130537661385048152) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 9076689887159191650340) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221601413) (lf 2056427) (lf 8560226107782356140102) (lf 13221601413)) (node (lf 61026049777679) (lf 117659958689846) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 698139315229851656) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564517) (lf 7969885227341442498568) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707914) (lf 3195173) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759956) (lf 9150485866255372320796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131955422757064) (lf 1130512368053829652) (lf 131955422757064) (lf 131955422757064)) (node (lf 68727060930667) (lf 7969669057857863204878) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10256777044238822162438) (lf 3408225) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 105564793733166) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571222) (lf 972878684984377400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192107241) (lf 90170020102166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125356406571173) (lf 109961632350236) (lf 125356406571173) (lf 125356406571173)) (node (lf 1581241) (lf 8855355995265201438784) (lf 1581241) (lf 1581241)) (node (lf 6241820749) (lf 1099009161364930670) (lf 6241820749) (lf 6241820749)) (node (lf 69826975162455) (lf 7969822193439333613606) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 10134560903) (lf 14093884496544365527102) (lf 8781713142954398154832) (lf 10134560903)) (node (lf 131403384971407) (lf 1638472) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769480) (lf 1130522262853320712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 8781713103371979554824) (lf 7047274567) (lf 7047274567))) (node (node (lf 95668115988614) (lf 3457327) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015777091751) (lf 6641611579735509680158) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 1130522263792844822) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127639757) (lf 7674593210272011567118) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 253979) (lf 3178861) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 7379562419573154644020) (lf 4362575917) (lf 4362575917)) (node (lf 12691900403601495457864) (lf 1130531062973005892) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16443662547) (lf 8707800033984021921814) (lf 16443662547) (lf 16443662547))) (node (node (lf 126456052433063) (lf 112160789856286) (lf 126456052433063) (lf 126456052433063)) (node (lf 1026932878649892996) (lf 131954818023496) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9298167940976408625308) (lf 6051171642093026263048) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204310323415) (lf 9076843010646034153510) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 109960357789828) (lf 3326211) (lf 135255768875116) (lf 109960357789828)) (node (lf 12282405043) (lf 1835104) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 747682759690207244) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 6789140486433576091660) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3506497) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 139648580960286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 972867685371379739) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298240007368015970476) (lf 9076770939857856561166) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 8117414155484147122316) (lf 3228021) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 117659824472116) (lf 12684992669) (lf 12684992669)) (node (lf 1117015867454570696) (lf 972891879123910736) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434676557187077582389300) (lf 7305739405685070168100) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154485291) (lf 117659287601196) (lf 3154485291) (lf 3154485291)) (node (lf 126457260597382) (lf 116561923440716) (lf 126457260597382) (lf 126457260597382)) (node (lf 12986944728738600517712) (lf 82472499068936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440164409) (lf 8707800052675719594040) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 1409392645) (lf 1121531563521933496) (lf 9076734940747651481668) (lf 1409392645)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333810761) (lf 139654620758136) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3375389) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 139654620758136) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 1130533258372415502) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080992019110461640) (lf 8560262104693537964044) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 954862087519248530) (lf 3391829) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1116998273120780468) (lf 136350985551916) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610110881943) (lf 1071947981182058534) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144046262788374702) (lf 8707908119275567382548) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 15033958556) (lf 3359103) (lf 15033958556) (lf 15033958556)) (node (lf 17114325175) (lf 138550679928886) (lf 17114325175) (lf 17114325175)) (node (lf 1826971) (lf 14496522328) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513108) (lf 8707836070477622345764) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 7231862348606289805445) (lf 14020088513050675216444) (lf 9076770970644182138950) (lf 7231862348606289805445)) (node (lf 11142328850567594852366) (lf 139650191573046) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455598217) (lf 1130493675550572552) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 7969930263337716285448) (lf 15638241477) (lf 15638241477))) (node (node (lf 2080497675) (lf 3162407) (lf 2080497675) (lf 2080497675)) (node (lf 1499191) (lf 116558702215196) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1130531059751780372) (lf 5839167571) (lf 5839167571)) (node (lf 68727060930637) (lf 82472901722126) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782145171) (lf 3514795) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 9298059828740921819182) (lf 1564843) (lf 1564843)) (node (lf 1777753) (lf 1130533261190987832) (lf 1777753) (lf 1777753)) (node (lf 16175194345) (lf 7231952421693516349462) (lf 16175194345) (lf 16175194345))) (node (node (lf 1368103) (lf 117658213859356) (lf 1368103) (lf 1368103)) (node (lf 11953868503918762827780) (lf 138551351017536) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6241755165) (lf 16846274670) (lf 6241755165) (lf 6241755165)) (node (lf 140204444672243) (lf 101166210285606) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 11208351879) (lf 1148555360443678910) (lf 134154378182736) (lf 11208351879)) (node (lf 16174669997) (lf 136352864600136) (lf 16174669997) (lf 16174669997)) (node (lf 13758980235) (lf 1071941932593037320) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 135249057988616) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435940873) (lf 3359031) (lf 5435940873) (lf 5435940873)) (node (lf 135802102669479) (lf 8855220868584682405918) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 1130537656955863062) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057823949) (lf 7969822180245194080270) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269907) (lf 3162479) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 9150449850652492824628) (lf 4094074909) (lf 4094074909)) (node (lf 119311441764553) (lf 1130537660042870852) (lf 119311441764553) (lf 119311441764553)) (node (lf 16309182643) (lf 127553416003606) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825524773) (lf 131951999451166) (lf 3825524773) (lf 3825524773)) (node (lf 56630687899719) (lf 7896161336625625464904) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338079) (lf 8707502788712033533960) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968363734) (lf 134151559610406) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 2080894) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 1130512367516958732) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642341) (lf 8560027917512914272268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 29139004465171) (lf 3195205) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558581) (lf 7379508371979579588652) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 1130531060825522212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826572574827) (lf 130851414065166) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10551960982613777399822) (lf 3211639) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 9298113875234985246772) (lf 4362592311) (lf 4362592311)) (node (lf 761931) (lf 1130533262801600592) (lf 761931) (lf 761931)) (node (lf 139104933028083) (lf 9002839860469435924516) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11611234443) (lf 139649520484396) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 139651667968076) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457315920) (lf 7969732104954111623176) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66527500640313) (lf 8560262128882793775160) (lf 66527500640313) (lf 66527500640313)))))))
set_option maxRecDepth 524288 in
private def p37545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe28f8c63d102a1a828f7c63d102e1a828f6c79f04f61bea443c981110d47ae007800b029147a6005814aa3cf187c12591e580be07628f1c755101a1f928f0c8c5113b259444e51df889a01e28eec06107ed0af63e387c902990ae615e83350571476e0ab882b0bba0e4442a908702f9436603390d8a3b314841f94b0586b60d541ab8b04a3af16542c7839f10c105460158071002202d20a6c151002605328eac7c9227d474e18587a2a3a300d40da51cf8706177c8b047a986020c2c51647a3944e0c4450d46fb8f52186c3d146f78df6186437b51cd895a171424b4999905216f404e91670d92084c4cc88cf92da233a5e3c76d0ede2f1a8e5ca7909462992469c8fb11a547260fb823ea38f19340de44e989d216aa8e2c0830161470e3aa87a0a3831d5432487a085ab0b6c16a8350a37f0e6c1784ff981de052a7fbcff51ff21c9c7fb51bd8542046a8ddc0ef024146e608b82b6a36f020c05a47e78eba0a0a3f1c7e30c3e1f9a8dac67503b946ce06981ff010608ca8d8c5c30b8a0f6a470c98711c146be3d991ad8f5e28fa8d5c7e10fbe0bbc29a51a9810602ca8d3c4c30ec146964848975931e25d28d1c08301a146860ff8016a33f198c1f2519d80a60f9a8cdc8bb12f325944bc519984ee0d428cbc03b023946563388622a32703dc28d84cca3230ce42d5518f920e246289bc013226d46362118409189d24864c38920a12720a4849518b8886462601883d8a30f188c41a875b0b554616010862d0359460e332869ca303434c0d6499387020eaa43cc99310f2265e49b85fa930b265c401887b90f6261241ec35b107945fe2d9883aa2fb22d4483c98d120d45ee2cb85a9091d20f6414883ca2f3015c0394757906a1d5a45cc62b082a0f02442c885117145de10d83508eaf1d5c2d551758f3621228b9c0ef023902ee2f883a510c502de05b800d017545868b085faa2e3172c1e3848ea2df20cc2f687db10c145b61cc88330f7e2182495c381125545ae3cb87850c4545a641587af10a1459e1b286c9108145961ad85b30bb6458e2fe9161875e457e49e893f11ed212e41983990bd22184336836f0b8e212c8aec6a90249456e2f48926a2b320c42e6878d1099455e2de86bf2125249e419839910c5145628a8927115d45562e8884a824b20c4424884b0eaa190c311411f823e003c0925153805e4546325807b855606ea03cc07b001601e28a7c03b07a921b605f89d890d70024436886aa29b1abc23150f180ca43c28a5c8330f7e21842cc8760a29317f442b9147a10a24d2878c53121e145161d18864a28718fc1e9514185ba076a89fc39f10bd44f6278857289e71d2421886a289cf139c27985aaa27717d40cd51398cd6076289bc01501a144d60ce85c9032944ce13f8350a263172c249512f8f2a208a896c66907f144ae13b82f2a25300ec090492b86b60eba438c8711256155a885c15b221521964198864a24f13042d55125885644524bdc4810e8e12da44ac98f1129257e4c6895e90eb21d44bd51238c9a00f41eb51219266241288fc66f07f544763a4826a916f24a44c788b6a237060406a51198eaa1f9288bc431222b19a41fb511381e20d42888c03905620482047c161011d443e124824306a144364b2892aa21716ac19d8176a1f30fec22a4153802a054a455d0f91155220e44188aa907720a441d51099e7a092c75f51078d521c6a882c83303ba19c433a8864a20719dc1fb51018cea076a87fc0ef029143f64e9818f136943ee0b1819ea1f3268449a50f7822a043c00b50f58c421e82879c5cb09f543c633983faa1df06440c989aaa1db43542fe50eb8cee0fea874c67703b9439e2e284ad091d43962608500910b2604442489792ca225a4adc98112b5438e2e2848ea1c3171c86fc37521bb20c442550db931e23fa86cc67703b524964d08924a1af228449b48cd932a2332441c883126a17f286ad091126d249e43d8926a1a7241449988bca1a3155c867c8ff131e24a2866c8dd130e228a42fc83310bd432e47f898f129d43260ae816101a1431e3b68361107d431635486f292cf259c39850c38cda1c6a352c6170fc11a8e35186170d49430630f86210e3542fe30b86190e35267e83e899a92cf267c4d0896692d704641e7850290fb21f44b550a386c6428a85ed085132142c61af90b0a1770bec85cc34504b522fe45f898d11f942de22f85aaa16b20c41bc86ef1099250e4148942a167003406850b1905217043b6883ea15f21f444580e4a15b23c4450c9951141223684d83aa90ff21fc44648db932a236a855c4bf0a2942a605681af046525a64b48734a14f03f43b184fca14b19bc03283f6a14717043608840a14309dc84fc1fd06e20d4284ec1550b82059a84dd09111e1250e2e0883e8e4319241ec471f931a22fa06bc71f0c3a1c8206ac0d50022035a47cc9a90756220644088f890d321a44a1861491af25b446b5099847e259c46ac9a111a9425e0778016a12b130427e50938e6221044b4c969212326544c9508f80aa0342846c15707060ebc0bf908b91de42264d088aaa10f269c459c93f116542164d0899ea1070ebc840c99f134223ba83fc35902aa0ebc04c88f702d241f643f88a69113055404c816901ca0ece450899511110ec61d98327076141ee0aa85b506b2059a300c45d091917fe300857b0bfd) (ReplayFast.packedGroup 6 0x4c0e2e2848ca603119423680b504563e7a97fc0dd1d0d4bf606e8e7ca5f7037473f52f981ba39e28e9c07d0046474a956cf7b1cee4ab47ba52f7822203ea8b4c02322d14bd631a83c2a5e70ccc17d52f18c7e0f5a977c6590cc63e42976c03125713cce31f863d1e523ccc013853a9e6b3cb42838f34a5d709e407d489b912a226a5a1cb43025e2cd28e9d1d322d14ba690583e6a5cf13ec972c5a1091d4ab601191690cae4ab2971c05921454b8673685091cf94b7e4a6868aa5bb13dc39052db80b60fd296cc05b22594b5e2f8818aa56b117c047529599e633d42d550bb873642ea8f9c8150a01474e43388fca37b037473d51ab8a92296a8bac65707c945a623788b8a2cf209c3aa8824a2af007c26b846f077d43f61eb8500a1df44047684f9589b23e52863d0911261428e12689a18ce20762004c8970011266633b83f89087190c42149958cea46aa4c6c66d2529261e02891f2930720a48ab488986c622224c0c65d0e1525c61b2899892db0154038496b8cca49c24b2c3a723a5252e07891bc929320a48b34947906245d2425c84b22b524fe2f09168927b43bc87e49338b9625aa0b3c15502cd05ee0ab817a82ff055c0bf416982aa05a20b5c15502d505960aa816482fb055c0be48539056214a42ac82b10a921464158850926320a4851492f9052431a41fc829107d2106414884090af20ac42b48fb88324ad2454c8fb1151223e47d888e91db24fc49e487791da21da473c93311cd21ce4998872921f24cc487488b92da222a46ec98711b923264c388c88ea726543a948e9932a23a2437c99510dd23ae4d088ea81db268407648df9342237a496c9651305116e4c0845a923b260448e4867931a219a3a9c9710ea518564a58614922b252430a4913928e18522c6c9310b1923ae496858c91d324bc2c6445b9226116a473c91508b50cc64758330912323a4198486f91ce0cc2076c89101d90026437800890cf219c004487390e6002243bc87700114b5631086f2a5a719bc1f95261809a4982968c057249948ce2079232a34f20d48d3519f80a6467a8aac83122a903ee0af80fa8ec320d43b0485d90662172430c83310c1218e419886282ef056c0bb46b3906e1aca424c8311091211e4188846908b20c4422418b82ba062a426c8311099250e1b38942a203018c880498f8ce6263a90ac063242948f602f923ca2df0e7c8b740bb906602ea874c06721d142d62e890b4a59f01340298ec0a59b120c1eb52cb868a0cfc17952c9898214ca963c7250e354b163aa87e8a587016412581d8a58310b41fb52bf8a764af6867855aa5771c9c345528988324a2295cc05b00e54ade02d83f6a56b009c94452b3802a02c2958c66f07ed4abe35486f0a55b482c1f252ab82f20672954c05900e14a9e018844ea477191491d52a584d6427c13652a380ae01c2950c26b04da42861cd90a0914f229c198893f11d5231e47688c6a53f00b48bc529d88be124a168c2d106a14a6e02a807125330034069529780ae053c0078070a52b1d548fc87170fd14a4e02c8076a52348340a8510185de4402859d0b300e14a3e4358908a233202c88c51d98ce64762946c4df251724dc48fc995123d4a2631591f6a50f42b41d452858eae16ac07b84cc89eb08ac13644e989ea13a291cc6ad24714a0e1ba8350a503018c17791b4a4ff14241f3527d85ba436293dc06107f5489633a9224a4f31aac2d5527780ce43aa293c52d0a4d263e032853107f12516385861512c2263c4a252758b9613f28a4c5dd229149ce2a68a8492ff1ef4482897ea4e31cfc34f4959931e2562937c63509ba1dea4b1c98112c5484e31f9212a4db06040a5521389de484a472c9a111ca0cc2935c3b704d949a607584d7004e041a933c61d0d3949963aa87dea4c709740ca52618cba0f9292fc6210e3949760638138a4b700b403952598cd210e41fb45038f9e0bda27fc4ff0b22140a92bc7cf0a71495630c871ca4a7199c34e52518b42166c299524f805a01c2926c02b00e1492e31e86a0a49300ac0394899931a22620a9c153019d48ee01b923aa48f09141a842a5876e48ac0b68195064a0c8c1ce8299854a0a641a848ff91fe135c4c789290ab5491635386cca48705b4059413781d604da920c16d032948fe0c080d0a47b092c89c523b89160f5a244c48908fa16aa293c5270b5548e6122821b246f022410352358f7e188a919c04724210bae3ac835085cb0b941758350a2ef10ac34f4905931e251430a48438de21bd4421917690eb21d4482497d931a25f2918c669085648be31f86a0a45b020c069522b806605b40428219016148a60b6811c8173005405c52278d521bd2912c2df03b5488e00e83c2a4431aa438e521f8e6e199438e521d8e6e441a8fed1fd0de1486e45088aca43308141a8412382ea048a90bc01d0a75484e01d9212a42b19ac8a0521388820f62908c6610a0e0f9a907c0eb02614836113821906a1482e86d8908a4130edc19151ff921e47fc34552078b361232902c2470e95480e34582350e4a09aa900c22b091602d228fc66d0fd21884391451b8a3e146c2d551ff926625528fec6210f3d14ee31a84d5078514e629c85990a75440e0339102a3f7130429b51f98eaa192431151f789ae0f0a8fac3b7032947ce1f38133113a243217cc6610a260f9a17bc2f7067a)) (q (ReplayFast.packedGroup 6 0x12ac2329242854b467c48888c7121a227448490db0cc6012c3f5868112c605b492180b1023a119411584cf0b960ef424686310b52169c79882a524ba3df24b1c04b18ea31cc736925d19f639da340c7eb0a8a14249708f352486199c232869d0c4a0ef22acc7eb0cc6467c48490db1222231c06e8cf11216247434087250e8a258c255846d1e223cc428485588d03198c8cf890921b6244446380dd19e2243444e804b0d0233d498b925d0ab23c1c6558ca919f70edc19192a1064933d606e919f1212436c8ab85591cd133c6025805725a24a8c0078019029e14ec15f8e85039618f411b93191d052606331804b19e233bc73c92d11e52142492e8f75076e0a941918f09057e04da4b1c54f09423c4c01383be8d03142479a8f010cce3ccc34e460f930201e22acc663009603ac013886b017e261a16dc11b05b63dcc7cd87eb00f20ff48cf89091216436c48e85590c1e3e742218f8701ba39fc015924d0022004c4b18fa304560544058846502da3c3c01383bf099e15cc2fa819309561c94136460f87fa3e6c8cf8911118e198c02683dd0fd6183c1db8323057e072c3438681046a09948ff844f25fe08ac7c68cf508da3eaa67ac90b123a242486d83bd0956133c2fa857290cf08ac3a5460f87fa467c48490db009a079c7bc8443255a3dd4015924d0c56004c30788b9077a009c26792291e0d183e232846d261a05422acc07907fa3e6c8cf8911118e243444e8663009a0f743f5853f089e00c4951855919fe33f4797850924ba3dec1db8323057e037409b8e7f054a3c3a2acc04d0fd61fe430783b706460c9415f8f370a1204dc78982ad1f5d0b6e7b98f9b00f2046c16d8cfb0ab23e4421b8f9c8ab315643f58e7d086e33cc67a8f2b03ce3ddc1db92fb10ce3c2c15291bc90cf196402580eb004e474c73d8f93117223f438f88670182072a73ecf8f00b64be267dd2d101ba39f421b8e7a85b73e6c16d8f9100b64c4216dcf9b00f21fcc29f87eb0c1e0edc191832504ee33ec6798cf5089e3e5c16d8a7501ba151473d8a73078e4a4267dc05b1193493497f460f8ffe3e022acc559086e3e0a2accf8f085a3e1208dc07907fa3e6c307844d0872111408d8ec11d923b1c76292cf0cc62324756850907ce243488683fd0ab22a342548699151533de26b855691934b449518e63003200b42378eab09ae0efc2c6c8fd120e467a0f9c55b219e0efa08dc0790c1e111421c844d07fa3e6c0f98f6b1eda013426d8f250a120f8c06e8e750056493400880131ed23db47cd8fa502363c12288c4d71e09136e96880dd1ce907ce03c860f088a113433d83fd00d63e6c7c492ef2626037473e802b249a4b4400880131e5a3e6c025919f1212037473e930119f633dc48888c721b6198c08d8f0d004e03ac1df887709a6136c04080c1017e072c4c382c103e61444464858ca6273e6c03c83fd089a4bbc8cf8445262a0374989802d00e20044009811b25c229d2989cf9b00f20ff48cf92ef262a4c4a98cc73f23054c4e7cd919f1f4a4c4c78053179e02009c26b83bf08ca11b40a8822b1e614c5696892a3005a03747d28e68a2af39b48ab8f00a5df01e42228f8ca40708ac0a84fa5921a443448490db004e135c2ad84a1077d3e2e31e866710121a727c4c0790c1e260621c8f98823705b4058811b023a02cc11585cb091a168427c879514f5183e3078ed292a70e7c1a8460f92a6480c03c83fd1f3647fc2278f99009a3dcc977919f1212244406e90db118e183c7c38e7f00564b449268f2f0022004c4b18fa304560544058846502da3c3c01380eb078221ac31a80c11f4a072c15f82c11ef60edc40c832292c711b431883bd0782133c01392291e1d183e7b9919f120e2534485896325de4c2c97f81e71f020edc307862b0d161c94136822b1f55183e7c4822b04da0994392873b046a1a2c7c5860f13014c3e0b192fd8bea065a97dc2bf058e0c8c4098f96a3ff110c7d04f9388ca11b40a8822b1f25474e02591d292a7254c76950c1a422141c97d4f6fa1821fa24a9c079240614fc22783fd1f36254c7b78f6b009a195c1f28907129a4c2c7b880dd1cea08ac245815092a701e4901853f089e00c497789531f2201c402b93131e5d254e018807900e2004402b89529f2b171c422495387fa3e6c06e931523fe4bf473d92011f26189c396868b12a2254c48e910d0956156c23284cf01660f6c0b686491f2a3c2a8ffcf2b261e467c313872d23fd4c567cd80dd09523e648cf8907129a1a2c313930f2627142453a530f9cda4804798525d858249740e5530b8c4e1cb4345530980ae3fe297ed19f0a124bee486910d0ab1480e7b98079085a016c1fe8f9b24063b2c76286590c564934731916921b6253c345872b223e3b32901c07900b610dc7cd930f24064be692692fca40701e402d83fd1f364be4901924f00b6493402592fb1e5e3c3c9858e7ea5f7196431592fb21b6253c34580dd095223fc73452fb91f64c22901c05b249e016c926804b25f6196431580dd00e239a41db800f11f6053c47e90db057e1c7c4a7920303954be603c842d00b64be47cd530f80b63e6c9879311a49a4bea987c1e71f014c2e013807d08de4c2a986c22b1ef923fe47f88faa61703ac26b886711fa0efa97cd24d25f14c268b48e689f07110c7c153078252219a982c16d023d) (q (ReplayFast.packedGroup 6 0x21c490853e3822e0c6a9f0c2ab036d4f7e04f8168a7bb1b4c36f8622a7b7191432184f8a68b16cc9a253d98bde1f3c0a28536a7af0dec2ea936121ba1dfc9e353d591c223ca9e9c8370d5e16aa9e8c1190f2a13fa9e7c13d0286005a9e6c4af0dc61744260855f078e4ebc27c860122d54f2e29c853d098215e29e4c4c10abe13ea9e3c6dd0da2188a9e2c7870f32188a9e1c5dd261a451c2fd53c18c3e185c3d253bf88b2114433483faa77b16d49d2530d87164c329ddc5b5274a435c2fd53b98b6a4e949dbd0d70bf94ed62ff93b381ca223e4478940a76301bc07453af8d1e0fac22753ad8c923e941ec93ab815605da9d4c5a10b3614da9d3c17f042b22ac2fd4211842a0ca410853a586c602640b453a389761242913d01b1c82101481b47398e72489a9d0c417082a39529cfd0211c66108c816539d8b9e1e349b0c37b10913e8e8a685aa9ee317549b04e0186ae4d8a2c4ce011f4607a47b844678b12119c270539b87464e663e393978bda21824a4c5b1264a25225cac71527252db65ca8b6d060e2d3a5cac30d05fe2e529cac5e927270e8c43143ab87564e468408854a71f171c86e538d834208329c5c67503ad4e262d9892ea70f07dc4b8538586de43729c1c5910a6d4e0602f81d4a6ff07dc361809f04254df64c7899905e54dee1c885e510ad4de62f68926852b0d740d1830f05294dde32381b8a6eb1fa4412532d81fa4cb29b9c5bd10814dc63ad84cca6df1d74956536d8c8e06da9b5c7c910c1236645988d8a6d316bc2a785f6a6cf192c323884ca6cb03f4271530d8bba4c329b1c1f704254d861bd90dca6bf16f44a4535d8f1e21229adc643244d4d662f48864a37f07348df487390e624529abc6e10daa188a999c5e126654d561c28854a6a70d843b9883e931323b44c4533d86f24cf29a8c30b07554d3e3818856a69b09dc15b534b8b36124a9a4c64507b14d1e3d5812705ed4d161d59343a13621029a0c5a109254cfe47088aea67b171c993533b8c920f5a99cc67103ad4cde4828908824b19b40925335a10a215a491c8a91245262e440898aa6671ebc42a53318d0e1cd2997c4c10a694cb63b182b6a657070416549678e06259a994c8d711c54c9e37290dca64b266c47685f692cf259c42b4f6f8cda3dba448c2710382224446b823aa64715242ff53218722215498fd08702fd4c7633687dea63719cc1f953178b721dac41f53158ed6250a989d0bd107d4c463dd8854a61b1ec442a45b784e223920b5c35d0b6e027c080816aa60342fc332869ea5ff19ac0eb52fb8ce64ada97cc64b036d4bd623185aa836b00e40da52ef824e1eac17a52e18c8206da96ec06507e9434626b802721a20f0a96cc641259f00bc0dc52cd88724b628bbc63f22ed425e02e9096a5071e943cf827725054ab60788282a54347fc1a8425980be09620a9c05d02a549b602e926ca5230e942f888608b1b128c2c6528f8bd2218293fc061256149a626e92f487c3017c1f0525f8e8212e292ec61f24bd496601a81b88b1b16341e050cb8c9a432a7c9c0391f25490e3ac8282824700cc091514180c6450291fc0390c960ac40dd522d806e0f52297c52f07f548a6326803d07b54536043914ca3ff1ac410351d38c4218643d251bd8496099a8abc0ef05520482865c03d07b1147686583c08a2f147428b85aaa24b092c9165119876e067a877c05d247d433e30485709f2f18fc21e8f969f4b00ec96e4f97806e4b32794c63f1e513e4e3208f8f855206ea7c4c06722493e1e03291149f0718e41e04f2b8cd23caa7bec749087a1a7a7bdc45d0d653cd6334869e9e6709dc17a4f3190363cb622386a29e5710c48ee4f2988560f5a789c67703b13c3e10b8350845b0a8c1164f0da53201ca785c64b03753c262c785369e0b185c1fb4f01805e01da768c64103713b3601792a2845b08b40da4ec98c9a06ea763c44900f13b163a4869e9d5b19340dc4eab844606e2742c05b24b13a0e73d850910e321c44864e7f81d601f400f928f1cf5002601380eb001249a273ec05b2229398e01780709343082413648c9802a048224bc253245912462488593092d096612c867103b90f8612c89a08237046c02c88c907c243ac76343e19192046c02c807907fa3e6c038800f003200c4015802d1d8a398c755846f21463b3432e8e7d1d96113476484d7077e23f448383e11cf6141c8778eac9cfb1974395862b22d223f486d8907129e0f9434580511d5a44040a78ed105ba1fd47614e7b80a249fa177c67505dd39e60c789e09ceb1dfc31142ef85de4462736c5091e4d23a62fd88e9126d23267cd811b00b2232267fc277056533d633a81d899e309fc8d34cab840a188a63ac7950f260f6a4c0c7af14e9258e27b83da923b1ac404282069217432c3454681952e1524545460fa17e460a2acc6650c761cdc34e44db8c761a7208dc11b1da50b6e0ca913502ed046e03c83fd1f360b6c2268439088a046c7b58f6d1ed2013426d8f250a120f8c484890d21b6227406e8e750056493400880130ab23c140b69243023a02c423284cf04560ef43188f708ab303ac0138133017e21aa152c5091e49046e03c82db089a046c7d08079088a11343f583fd1f36183c331919f1212242c486891121b6247444e88c701ba26046788559005a01c40088013054a1c9453a854925c2) (ReplayFast.packedGroup 6 0x1d142cf834102561aa433293fc82570364619863b187a347c63b8d931b7607840f2942b044a30dc6a08cc3003206dc6ad93e1050a106c6db94110e9e1fbc43a40d98c761d14335869d026e30f40af859f06820d1c2d2815d01b250ac1128035186e002c0db81db19520c548bd940908622024a0040d98c761d14335869d026e03646198c4524a604ac03390d90f9e0fea095cc3d001204ac6264c459a06167c3358c33187a16940ae81eb188a019c1fd941d0a6e4fa46a54c459ae618ec3a2866b0d3a30f461980d9026e07ac00487eb1946011c1fe815b02ba036c0958c8d188a321486083b7227504ae0ad822b025602dc01b848508a1313662281eb1926036c6394c45992e036c63d4c41807250aa61bc03d285530ce0048c66985f002419c834716ee0adc11292e092d725ac6d94b5392f21dea4b5d42f12d52b9e39d8ae692d70024617887192d621c45a9496b988a25ac62c4c2f80122aac61e81a12856089401c80350016428c6178747237a31046778c33188a30dc62f8c5918aa18ac47d87ff0832434447e8505120e49848758c4c988336ac0f88d4a985f2aac06c8c2e987b00242d483390b2e0d1c9f6942f187a191ca158225007200d401e81b7091e0adc6208aab01b232b2620c745286620549334aab9556316462081e7188932b69f68c3d285600d40048c2e995308943238745280e1bda61ec00918ce50bc6a581eb1a052dde5bb8c3d1882077c622412b82b605840954c779a3e07846804b439a0607846934add96862b7462c487590ea49ba573c671049a4882555caab15cd2dde5bb81eb03ca339a5bbcd0703c233aa5a9cd3b03de33aa438c1f110e12d0e5a18d1903c233f25a1c1e903de339a573cd3b03d2341a56ecc4103c630f2555c1f103ca34624b5c1ed03e230f2438cc5903d633f209bc7450cd6504a095c22b016101d632382310371002603a800900ae50bc0af815b0b3e165c0ae814b286a01e40cb85630c1650dc8808cbc801350bc004802d168601d60ad859f0b2e057403c8197089611343054009826e477c004942f02be05840958075088a10e44388059002d21c62cf85a50a6a50bc1a0834705e221c4a1482c103be25ac5558509146d2aae2d4859f0b2e1694a1a929492d750d467c4075a85e002409583390b3e0d1c2d2929300ea015402d853510e225ac6568d151a1e1424a1a82b319ce0a245bb496b90e2167c2d28535285e0d1c1a082f103be18ec1a5834102ba50d44b58c9304b62b746804871999a077ca1a8cca825721c4949812b1a0d21c669b8cb119a2167c2cb85a5088a10e427d8d2b0a6a509c697412b99a2013c69b8cb10b3e169403a805500b6325c29a8d2f0a12198c09593f5247634cc63d84071cfd04ae69b8cb10b2e169427d8d2b09ae10045ef4009a85e165c2d280310e8a33cc27d812b001233446588d2b1a0e34dc02784d7155650c4a0986a31a5e199c3f5840110e2351a555c02b18f600c469585a90b2e112c2478d3308de299a095ccf30e8a18ec0ad859f0b2e0574335869f0896182c0cb40098b4a165c01884fb00560ce41a3942f005e0acc035834105e2002467c8ccb1952339c67784d7058228d2004c5a50b2e13ec0ad815d03be33346568d0b18ee0a2468a84d716a62aac573812b01260022679c02b0e8a00c42d4859727da1134247940c826f50bca1c802f026e32f665e8d3b19fa077c68c4cbd997a07b40f38ce6997b33ac0f18d06826f00ac01780310b52165c65e8cf319a232c46958c7b026e34dc9f6848f287634ca09bc00b25c6350432980311a560064944841911fa241c44c8e7b1a5e3c4c86c90eb04960afc2828c97009204da679c00b005600bc018806b03da332c6548cef0c5650f467c87ff08324344282850921d633caa1ecc730b52165c9f68f9b091e50ee2378a64997b0ce41a382b3197a34ec67e8289144150e6a178b43968634eca1a8cfd03be4aa468c4b43a85e50d45a181ed03c64aa46834b4399d6079c9548ce695bb08dc5a18adca86f167c2d280790866112429952539022494aa1ac02f285550ce3a2863b0de950c63a2863b1e6950be0ad815d23e950b6336871ca85708949bb54298b4a165c27d859f024e14d468a8d0f1a1632b4a13c50909ae2a02a12c7f710e1508e3208ec4a84310141f24f318e923cc2a0fc25b04cd50760af816100ce005aa0dc25301a9036612580d880f701ec0dd82a909f950662f2817e81b305840ae805f01b1326e2e08367108132060338f1298d70ea446788f4985f31ac61780db01ba3142617cc2f01be3202635cc3318d6038464d541782b605740ca54159152267442054138c761a7a9fac645006210fc9fa521f8d52487aa08cd5b1986350493493e11b6d330e6808d411f26330aa07c77f0ec1503631d83390b2e1a7c351861d102a2124378540b82b605740cb50f5a1ea1bcaa04c339068e4b849f38039056d501e19c83470cd61a7497093e703b61e3c01c9405862a0adaa01c6650e355006299814b05e94ffe31086f8a7fb218438d53fb808e0f9a9fcc6a923294fde322843b27eb12041eb53f3846e2d029f8c61d0df14fbe8c083c0a7db056c0ae8609032d4fae239841d078133be677803d006230f2677cc49005e33ba9f4c2dd23d54e9e2ef93a6a7cf057c0b08016a7cb0e0c1d649478b9a0dd44a348718a0e)))) (q (q (ReplayFast.packedGroup 6 0x538e14e8350a9c306bc15c54df9f7e38540f58f72a9bb166c0c554dba0fa3332a6cc2770f920bcaa6bc6fd10c5535602b814ea9a7018c85154d1a6724e2c42f54cf80ae01540c554cd801e053aa65c1450a71532602c81daa36b01648da54c78e0650ec843937aa8ab0e8ca2a54c58f924a429a2d3451339530e26a8fe6a98317848c854bfa3d64a8aa5ec7cf2977051417a53e18b9e4f8296fc86925bd52e69c590e903aa018c29c54b79c0a078c72a54ab84ee52048508835295509662f883a504b152d61ad883ea9671f6c43254b18f1e36daa57c8cf116152b63728ce6a95709dc850839b106e485aa54c66d0fd148061b892010565529e06d8e24a8ab1c6438b9454a15f38041ab88cd215d4ec624e93b0a20b51cc6544259a20a09649f454a5867e08caa51c6e322a9042e1ac8ca8820b16ec0b440038216000c08254a1a10e05f2977cd3325de05f2a4fd0cb293b16442d08494a93721044cf8ccca933163c9a55497906e08041a8548186e206c43c982b4a8771794a1d5451815e5142857c8f1075d23460d88793057121fe85788b081cb039443f88d091bf237c46a81c1060a5202a4ac38d02fd524e0af8279213d52462e083672912059a167c239065e0b3aa31c0cd28c5523e7e78f5905823ff29d5c1132755523636f9266a9174b440c55361818e0e349b05489933e250aa43ce01290b233c4525483895e1b9c3a55481a6560cbc11c547f84460ae2a3ec3710dc206c41194c8d81761c346464fa382e602bc7d1547b80c60762a3cc79f056d51de0868113002d51d61cf82770d32452c8ea87c928ae1c348ca82f2a8e742b41d75471a1160ebaa37c3c7092146e61b991b8a8db422c0bf5281822e067a882d281220a017c38452558c2e495212cc259220a018c0c5546b8dda499aa34c3c92809519e068825aa8cb0d1419b82b4a8c7032c00b546184f61d82a2fc2b5056e517601c81b8a29709ec3c1914aa8b7125421d8492a8b309e400b54578f26207aa2ad09f04f6188aa29c5cb078e4b8427c541586ca1704a0a9268a8a3174c0bb544f80ea0aea9d6c7d9275951361018016a8975014005803107f6115aa24c45d08be081aa23c20304b551161d188330fb21f4ca21ccab06a1510601a8ed0a38b00d48e2522580be4892a1fc05f03b550f613d8350a877031c0bf417b825e05eaa1cc61b0c2e1f92a1bd201057550a61a882010c45509e95182faa843115c22780312545507e9518708a83b25344839260a8230dc414b8f0ea81b00dc1ed5409802a053aa03c0550e11501622c844f00b60feaa00c05903a94ff61e3848ca7f34a44a1680baa5af172c96b53ed852e0d429f4c5f1074a21929f0c11702ed4f7e38c8622a75b1f4c31151498d9245229c7c2011ef5494e2b69252a6e70dfc44653618bc605fa9a9d089070605fa9a7c7171ef525c61ad935f12e22674196934591020eba996c39d06a14c8610086b29d5700d47555311825e178c0be52e18b42123296bc19f25770dc408b80af02ed4a5635f9372a51315b408b9252a4df05b424852698b824e92933c3c90c9d494e1e384fea46b24c42e0899f2749485e31191bd039e0bca900c345046547f614e8232a3ef1d9c48251c7846607f413551bd8f861f343115149813a084a387c70f0e26188a4b3c38f12cd1636253858c9ae720ac8a4490b8ba235ca2bfc4251215119e2bf8466a3570d6c9a248ff883223fa69bc7951a6d34563248d14a3230e3c9a74d078b9e341a675c5db19d531de3298c76a2ef011ca10513b8bca4c827bec63f1ef9449601391f6a1db00dc90041598aa646aa076c15901d91d4e4168752a1d70d8c6a34d338bca34ca695c38b1a55339e1ba8ce6999b0d9c66650c980be449263dc05b18f53e0e0148f82a183192c9f050ab8b724d4a789c66922ed3ade20d92169d5b009c934452f8cde14ba177c52505dd08b601a822c85f3014417c4c85854232124b1c64912c539fe01e8eac9b770dbc9c74db78baa4d824ccc0671331364e01e91c69ae720c42408477232243726adc5b1093e17f26a3c5bf27bd35062df83ad215a4f7a69dc11502ed34de13b8117280934ce1c888549a5f0d9c2e088a12122059c99689429a5717849884d278f861f349ee4d1f8bd20e7c4304d198b8a12c430543a986ae0ea268ac3d30ba64eb2687c5bb274932a62df8ca89a1717742fd4d07822e1e5427e4d038b2a05da680c5db0b6a17ea67ec7150175145628a817c99f30c141d84cf38bf633be8a3885499d715048554ce78f1e211a668c35b262d33362e081689997141c75b4cc3807613a49a44cbd8976123a658c6ef22a932b62fa819c9953026c0b44c9787461c5442f4c938f8a48d2646c3a50be202ec430871124691c261d292d6890f11ec24385aa82eb190c9fc41238d4e1c2205cc03302ea02e40914c8581e2490a485c62b242e1fe44854c7b886649224b1c03b12c531de31392ba98e700a431c83c298bf199c40786a092d7057c0b0896a989b190c8fe4c458ace2092619d0db10e930be00583f696ef1e344244b438b3e0d04431496b806a005a43ac62b07810d2e21380d8825743b442040d98902448a03ac03500e900266d9896b186603645a1800902561bf406c82252856002c3a2834b06824324a0f400981b21d1431d80090cce494c34e8b77101250ac01c8c2e8257) (q (ReplayFast.packedGroup 6 0x4961bd8124ac430e94a629399029d0b86170831eac1f0b9cb0754a7a94e3b8ab0fcffd05123c6a859c0552165535e00694d6ac3b003400580d0ac371904a7856198bda218aadcc0150026033aa7ed4fd03e256e2770cec31dc207bca7e56178dd61e2c4235615a8c650b2b09d2f926da2112b08c39906de53c431e863b108d583e07a87e6859b09c41c482ccac1b190c3d3560b91f234aab04c69108a951461bb94509a77173c1bb80a91a75581e0f18e40a8770e3ca1d56058bde47ea594c1a31651580e97c936d23a2364c0da9588ac034be49b68846abff493c0168013024157f61b78b7683f307e404a8212abf7060412d55f986b62102afbc7c1098e14caafac7c10f964d5aaf9c673230d57c60fb835d10dd0a4e07e82929193003446445f38be616aa9eac7cf0ac220820dfc8ad116221bc46b826f037e08e2957d0bf255d32c61bc8cb0859709c41bf95a927aa0b2aaf7c3790efe2122af6d08b2b5157ae1bc8350abd31174a1655dd8b961254aee8492ab6b19243d247918f2256d2af3c6470de143361af90cd2b55486e90d9360abcb022c23155e3a486578600a801301a5577e03091b2aba71f1cae955dd878e12eaaedc5cb0b5611f428045b7870e16daaecc7590f41569e1b395a6ab871d7c2648282aad709fc179429184e20a42962c3852ad504e641292c5104d04d641a828106a1001609c8005026944161ac9104a13b42744a180fd2b85575ead5899f21552dde2e68b76a19b040486655d584fa0bd2ae9c56123f5090612088eeaba30e14ae7c30d075957363718844ab9723bc8429332ab8f1744ae355c98eaa1f8207fc6b5270903b607f80ecab8f1ba4a59c78b108939d61cf94b28f5b17448aa88490dae1ba473a47538f5a1d4c4d18d32ab8b19a4311478d8f1a2112a6bc00b01a54d8e1ce94d69a8f4d8ca428d46ab871d8ca97428d86ce0a32ae0c25304d1095e1a8808984ae0222adfc56d104d43d632190f4847f07dc11f55bd8c8206eaaddc27f0f02469a965c243259509068449418847b0904196823ca8df12bca3755b983d63b2aadbd5750b4245c2adac3cd0c9d56ce3c8878127bd56c684e8f81051e250aad7c791104d56b639f80baab570d7c2dd810102cd56a61bf83acab4f544c4cf9294a6230e2498855a58eda383a99fc1ef200d3b2601e8ec8851b2284848909d051a250a166c12f0bc60b3499f817c91bb237445755a384a6062a866d0cd05255686007801300e13c2e3c886228efb00d47854779806a00cc15946118efa18443bc55939d1e386406d8edca7bf1c5c9ef54cdab26533405a559f8ce21c6a8d1d1a300c20154229559d80160472acdc3752a7a2132accd1732ac9565e15b8039056956560b69548ab27004400580b4ab2317941c8817cab1f0dd43cd85cd109956360159292a8330e44a0c558b879e046487955898b9612542d08500ab0f559401782b2ab0b0ff47c155838b32062aa23c66d288e005aac0c1e71c29485e1cd9216aaff0fac22b557d8406029495a557b8c8218f415c55798c4218743f255778abe1304abac3c721e555ce0a091beaae3190c37941b383660ae2ab7d39310be17b4ab6c6750fc955ae47c88568e5f21f439755698bda2192ab3c37327c2045caa442c9a67e0b2298fd37b0722179498f55658566551c0dc55638c8e1bcaab0c2770f261e0c90b5219906e4862aafc4c10abe172c1e384f8aabb1874379413b828204ec00b543d906a50f2aadc033006a0ae28ffc37526b9449e2e59126811302248ff5559a49a00ac00880b0aaaf19ec39a41258baa04947b85555a80e01ca9d5c5d306e64eaaaa9d24f249a05daaa8c8a127491a963aa86a50f3d553e26485aaaa9b4204aa5c357075d52f61ce94bca3731e548dc553f8f2a173ca9f5549aa8e496415952ef8bca0e44844908525dd049605d86a902494dae1cf936aaa8f0acc32582b6a50b0614942554580ca053a996c2772659550e198943aaa830ad41a881a103ea083aa9fc1172a5d0cc64598330aa7b0ad4323945eaa7751241a855398ba21b8c4265537a90a084a0dfc1bf05e554d60a29504aa670e141d7553183ee0832a97c561212954b62f7818aaa5716542d3848caa531f2417a55278d32209aa76c73f104d52ee13b94baa9af17bc0a2818a847f0e3484488d502fe08fc2ec94d6a91319d43f04e0fa91249a2703c09929d937e67038df903da383aa92c5a30b2a13eaa91c8a5119e084228ec4730a39376e0708ddaaa43467c7f855018cca5402a8fc7b3097e14562f18514aa3b0ecc074410586b20412a8dd2a3249a016417d495192b62542a8cc1d104b5049694881250175545e927802d00260472a8ac66b0d39544e1b38ca8aa231ebc89d550f86ce4272a86c68d1049542e26387c10f065182a84d10127d1541e2018e34aa0b09dc178540780ae501aa6dc09129b5526e1b385c12935540e8c1869d2a03199c43254b7a96e3852a7fc6a712b61b32681c3712822088c1548d02a577173c95d54fd9bae376c0f68ddca9f7328c63380db191d53e66a68dad03da3412a7bcd4d1b5a53d60f88c68a9e70d442d3808ea3cb19d48f254a7a94e3a4aa78c69d2306199c42f54ef899a16aaa76cccd0766038aa50c5e3072234ac09794a0a98f0e34a6354eba00e53a6a6f81e703ca3952a73cc6903ca34a2a72c38f2665) (ReplayFast.packedGroup 6 0x68c594854d16495c4e1998335131e26641784fed8d262a6278bc4011fda3c5c26a9712ae2f3dd42008f769f933f242008fc09fb7202431d8fdb2dd629f2b8ac1df1c155c4e1478b7eae235bccb8084d51cba3ebc0f5900c9fb73f6c3498a78ae035c04719570fae1e38140ef8e24ae1f537c7198999080238f2b86c5a10b2613e2b85c5e7265d5bfe2e184f92df3166430556f1894a12845e85075ade241d2b7aca6b13f2027c4e14fdb8c76190434b88111fb65be27efc02903be5c2c7ef88bd09aa44841e24fdb90223f6c40486250d2e190431f96ff2de95c2e0d681df05163f7ab84cf991f92077c7f85707871633be2ee8ceeae07172c27c56ff88ca01e4b7f97030d8201bc7198e051c4a3974b82c02909aa0a2c8c057038d8227bab7fd6ff14ad5c067c681eb1fcd3f6eb7a863f0c821a5c4088fdb0d7e1b044f897012dff0974b7f57018d7e2952b7fc07900de38cc7028e250802077c71e8c811c295bf67cd902120be5bec01484d5230346041e256fb9f36417c1458ffc9fb718ec320869710225be27d5d0091f56077c7ed56f9adf201e472d56f99f5607ac80456f793321f3c86c52bf89aa4afab7ac6410d2e204440780792de7400c7d081eb1c9d5676009959cade3419c26a902eaddf153481356ed8b8a481c3054f999f3210047c656eb86de211a9edc5c902ed42562e1855d21294da62e085f721aa250a93cd3db0de220dc93c424184820ec24c2c5dd06b60e142fe8935126e2504842909111024d5441f83ad0f561d8c17e882290770d6c6858cf3126e25048488881296a1fc41d644df930a52d2195c54f0ed616f441484bf0bb64da449a8937123e424426f883f10760cac23488eaadd30d6c36093432a955aae3c796aaadcf1cc4b72c87d12755b8e1b794a2adc30e8c42f56df874e592ab6ec66907e55b6e8a385feadb30c1cb4fd69f26455b5e374879710995b561c89332ab9f0d54ae754fd8bb615242fd416786be059a770d4fd1dc15b4e1c78cf2a9b30c54a6c5475862a51d2944c7952511585e1bc961682f70e240bd534f840a4d3a69bc3731a6d14be032852e91230e1c448412b8b6604aa9bec06526f95b461b9947728b20aeab67ca410a9a291a599c38b16655b1e1ac96c6826b057c09a53358bba4cd42fd56cd9c56105472452738aa649cab65c365107d5b2600a811cad8f4a1c0b456918c7e5a4257cc5dd0bbe176c57c56c58c920f6ab61c4ed056d58ee063963a932f177c4cb56c180c619e24cfc99f26bd5afe0318ff8a92b031ca4a56bd92c65192b5dc011001602c2a75d4eb0bf95ae633b8622ad6f13f427d879d006e0f5ab5aca9f0aa6298aa06c48b28195ace8808532ad6307bc0f08fcaa83b507463b5437a86e0f52b47d68d2d1d5abe1ac9162ad1f38acb478e48accb599428056ad8b42164c27e56ab86ea2132b54d643134d33be67785fca66b4cd449a56a78bba4d52b52c33d06660ad2b51c5dd070a458ab50c5ff2d3f457c1d840b5802a003c05a569d8baa2132b4dc4530792188ab41c05f2d055a660078279022255929f0c37327c14bde26292f6acbb09ecb2e5697883a4062996c15d26595a56372958ead27432c1118490ad2300dc1ec568dad1a408c202903cad1f100c71b568d88221074809568b86b654cab44c6470df15a1eaad91b6ac730dcca3b94592c715a1633b93dcad074e0467a8f32ad031284b3fc4a514a959f6a2f861f0f3d59ee31e8641056959e62d793c2acef18fc1ec4a49948e15045245675870a4d12b39ca870a822a3ab38d0d5107d2ae62da85b10b5e2ae2a1bc03d286d35061b18d40acdf0dd49e2884c99e71774679566d823a5592b35c2792cd54ffe30d93feacd70d2413d94eeacd30dcca2c9477056d599e2e9848caccb448c15c52f784f24bda967c647259d4fc630b93f0acc7053407d566187060ebab2fce7f0a012aee2d985b50b622aeab2ec789234d596e73f84fb056213e2067c00d0016033aa14c37128512b2e2d985b50b5e2b2ab2cd0352096104471f56578c8a0f4aa06c6452819595619e83330575594e1cf87d32ad5593e02d8f00a9d722ac0be42158bbe08540be546d870651b2a74c54f13794fb6b2785490a9e2a02151c2a327d9254e419827712a537e6a7594e92ca6078c0f78df8aca737ec0f48f66aca35944b2981e303de3832b29cdff03d23db2b28cf9d1c9207847e8543786e200dc01d9436ac9f2a342a08a84ac9b0d1419b82baac9717d40cf564980ba017ca82564786e6056cb22d45906a1590e47685fcac83426c1d8563f8c3e185c3cf534586b64d14a5a488d99a20d6c446563d8bfa22ac0bf563b871a4e9a995c3872655300e2d985b10b5e300ab1cc177002e164407d5623948e153c527547993f615244fb415982b22a342a38a5e9dbf0adc3aa954728f1226e47685fe826704cc44d81029d233b7c70d80db1d21502600894089e171e0478548f9870a23e4999478d8b9a1e32a91c09f0d86548c8754d47813e1b0c6a349a582ba588c0c5472f8e5e26929adcdb726b63dc2b1bc1f7047558d673f936d23a2124207fc59701fe0022b19c5cd22d62122b18c76f21990a4e3b18292ac5f09c4af8562d8c76190c40f562b8c764312846c35b211958a632587a0ac4f3ff474980e11c49589677c8efd0ffe3b8ab11d60f06a14a8600a827d2541))) (q (ReplayFast.packedGroup 6 0xe8c42d83a52016054c9308ee283371d24712801d03e617d425c819b288206e4a53800d21dd066e1119451294e060488d825d0335071e232855b0bea12e20d3c12d101220444079003156a3f9c80680490cce1fac0d38ffd08963b120d3c635038e14149668ff10a123d3c8808fbf0582069c48442c1a59a54820e3c6351d0a3fc40e382c1077a23f4483817d1f7e01649278cf71e310b06232846d08de40249018e92838f18d449481a7a1b60ef429d846d08de00a48048e9300ea3e020bec663233904b64088fe7101e400c33383fd161d02e681084012075012603f863f0c821a5c4088667101e04b402497012de6106c200970f1c0a1f3c0ef94df1c7a019c0ed4049901e202431d863f01720124813812d0672190431286671f4241ac83381df00520a2c35f86b70d823f4c0d692e3299222d445e90690f9e448496683c520821d9c32e8868809304b405c83390c7e190434b86251022202433381a70d8205f48198f8d1652077c7e0923d2b1a4b8c88094c91dca3a548188f510f9e012401092cd035a405c45a85090cba241c1f4417d81720ce40d386c10d7e04b403f863f0c821a5c31288111012199c407841308025bf40e387cf29925c247ef8f73131e016c63d8f2b256205f47438ed31e6e013c7d68023058208dc32f83c5117e072a0e3c4010c4a4b3458a9705208d069e03f863f0c7619044088667205e3eac200805903b641143e792cc825b0eec03f40b9825a02e47ed8a50825b203c40488110d2e190431f807f017204b4b888611164a05f4185830503be069c01692931f923f4a0d3c07f0c7e2044404880f2af62d543e78b830a86409c83584dd1e3904b640788091022190431f807f025a18943f581c7101e2024408869700fe02e409687eb0c2218fc3208625034e3e64367802d25265c247e4840103be3f9a367c6410c7e3e64abd84ff16fe0c2c78b8fe68c231a5c73e4287805206b20d3cfa1204e41ac80180290516069a0e3d7012de6106c7028e251cba00a418581a78c22466c0d6417d9f1a3ebc26a8fa0825b3f6c34989a081733f6c349961704d901fe19c8fdb0c76190434b880900fe04b45d88f7119ce1e34b0b88472b8e2ab45ab8bab16162e9c08081a3013e1b0c78880b91d0104b6407880910221a5c320863b0c7e0ce403f812d06163e043f5880f1012204431286970c821a4c31d863f067201fc096817d0616400c0d3863f102220243f5900d257e3f9a0bec30b0bea400c8068fe720123e0455a802903460f0c480890312b625e43ba86130d9e119424f84bd2df504b60968b6f0f1a585cae38b6715fe2d8c3619074825b339c530407f86723f6c31f863b0c821a5c312881110122df45d4807f025a2dcc1828b4e825b202440886970c8218ec31f8fdb06722ea41ad86250f560c2c0968fe7201a40247c083850ed21afc35b93511f0623bc47e908510d21c04429412d80fe0ce4333880910221a5c320863b0c7e3f6c5d4862506163f9c80690091f021da435f86b71f0623f4483886902fa3efc0e3812d0a0a2c620bed43f21b24e2c7718ff1049a4984805412d83c2198c71292cd1fe101fe19c880f1012204434b86410d2618ec31f8fdb16fa2ea43d587cf0f9201fc1ce812d02fa0c2c801900d201235347c08ab50d7e1b041478be717a62c5c78c970d0b96125427c80330432089c135859901e6518c4d2417d8f56202440886250d2e190431d863f06723f6c5be8ba90f9e1f24096835b070a0c2c9a88fe7201a40247c088ef0ed21afc35b90851f06214c47e870110d101fe3e487cf0672202440886970c8218ec31f8fdb16fa2ea43d5807f025b2dc41d58b6880ff1a5c3e487cf057e202440886410c7618fc7ed833917520d6c41487ab14b62c64575830b02ae0e0c2f183b11fce40348048f8111de23c435f81a7050e42247c1886f02fa05fc47e807f025a4c1a52dc3ab14b52df652082850c4a1eac5b98305145e1f3c3e4827714b6298ca4082b5070a17844f7837310aa1b044db89a32122326a5b9cfe720123e0435f86c100524fba5b5d47320f52c9655a900296332c643e787c917d52c665c887c7172d0eae1c285e127225a2a19cc809102219043498fdb164a0eac52696a5060a28e413b82b506720cec95243ab87762024408863f101e1a5c3498fdb20062eb41d58be1156b530c80643bb90221a5c31f880f16310eae407863f164a4f4440488110c820ae408b863b0d2e1a4c7ed83bb1fda400c7f3835b057203f45b58ab5075656a4856950e87570eac5c987cf17d12dae200841b1fe24ae471243ab87562a6c3e48a3887571eac1c285e107552c963498a250d2e1a4c5928a5c96bb1774b549354964b1a4c7ed8b2514992ca67f3828b1f192c9640788110d2e18fc1858b19a006199c5878fe6962b18fc3208fa11f1a3e6420d92cd1c092c3e200841b1c4a4adc7f843bb9ee2339c3c69617108e571c42285c7162a2f245db8b5d161e2eb45e183bb034615347c24b1596322ad45b58be1162a2f4418581010346027c78380b91ced2c6658c830b170a2df45b996ee96332e041bf8b19164a5c64594854d16f92c967bf8f7509aa2b245928d4118012c667f18f7916e6068c59283bb16312dce5be83bb16e52e065c0900296532ca45c24b8197022e842a68ba297031f3cb8997172e322e042a38b84ae33) (q (ReplayFast.packedGroup 6 0x2d4c241874310421a8a5a9cb53189e35942108d6696e32c5c1fe8b710d46054c3a14b5396a6314c2038c5696a7102c2078d788e87169c2ca8b531cfe123c3a1849496e32c5c0f9834b0b2a168c5bf8ec923e62dc25bfc33b0b2a0d242d1879509fa206c15b4b538b4e1654373874909252c5e5a981f306960ff419d8349162e316c6b48e7f1d92448c865840f08164aec5bf8d7d09da13bc15b8b818c1244625a9c34b03e62e041fe912316a62e5c5d18c4f081a182462b4ba3882210943048d6697032e04627840318952e5e1a581f307fa0cec1a48ba3189e10342018c57172e312a5d1c34b07fa0cec1a4841d082210946a78d67172f39fc76490cb257613b4277819f076e0ada5a9d18d18a610446b2468392ba448a1a5c3fd0d06593c1a5495d8b4e165461b819b09251a0e70a8e7707fa108c212868317461a240f881e912ba440c686495d87ba20dc2d3834f0b3a165401e8e7f0c9a3b2459291232196082467b95f3050a19bc23284cf172e34246928d2122a24914691895d0e9e2d4a5d1c7eb17922c9474a87f50fda2e8c5c48dc29d2b16742ca88370b4e0d3c32695f31b892f263f588351066354c74a8bc91ac13a563f587f50fda34b45c48d5e8d9b1a9c39386cc9d0330dc6bf434b9ae2316c3418e771896193467b8c43164a19bc630859d0b2a20dc2d3834f2be6319432883fd007a35c462d8e9518a60d2c7408c5d12b61a9c489874f18c64544762c1e7188d3a561fe90cb099e2c943288ec9050a107c62b84ed18c61fb43a7877b12e621a43538c3718b93a06592866f18c2448c2328e7f041235c462d834b18ba2e4c9224e77906e0d342d38835069e16741a185950692385420e8e7719ee57cc311866f1d020194030805b18760bec12d8c35188631946308b35858e08dc59a4e819c2a10741fe8f0118d139f65c28c5c9cef385420a8419083a0ff45c1964f18a52e0e32586470c2e18ac1a1834923ba3c14020806500ce016c61d8c4318ae31746318c350cb2352c63086a7046e39dc6328bd305e22e0a73bc74f058e1854463c8c7039538566d68d718c822eb26a5c837106619bc3a0871a970720d44198673170533de41b88352d7131ee4ac91f70d9526162d9898498031ae44824beba19613bcb614be7906a20cc33a87de97c300e48ab4bd3906a20cc4098bc897a3100c7564b89906a20c45c44bc98ce614843ef4bc38c5610749114bb79ade1fb46b84baf906a20c415588192c512e26155962896db44dc9364b5796da2e245ab8303175d2ec629287de975b20dc41a95c4975700d411191b6970b1d1c5c24ba78c56358a5d1c8310fd61fb45948d4509da58fa00dc01b0c4e4faa5d0c47307812e5e6898d0d1a220d2c68e4b85906e20c45c24b93906e20c4392872718ba2e161129562970714843f44b81882210746a74b7f9b1e104462b4b7d9aea2dce6b1840518d12dc65b88c571ace10146a94b7196e2312c2078d4e96e3100420d8c4e96df133c2b84b699a9a1fd46e24b678a464b725b1c7f30ffe35225aacd3100a634225a7cd1300a63592594c7f50fe634e2592c837106a19343114b198c5e135423683bc962f35a46ab840518b52c5631586291abd2c3e86584ad24512c2e1b7884895ff01647804aeb8c92425255ac49f0d7e04aa556c5070cc21ef252dc29d255926862e592e50a01263e15491d090770e142d9883a9253153c2d78d0a917f1c0c6b948118952031c408486f86ca1b04095485390665152408c5df0b6658f203fc6a300fe199c34f478d86ea171c9ae477d873221823a6c63923011cf6012863703591b3e22492488c2303ac01381028ab70aac3be455786e2427ca4b871c87c70f8c2ab8e3c8a5b20d441b8622838f14b498d412d87fa12da05cc3fd00922024333880f0d3e071c00580b9007600c409696f703b2076c1f491bd0e861cf41028f7b0d665ab48a1412d825a071c05c8031102200f419c43e987d2156c820840b20a1156e207842120750fa67278e47080e38f219cd4df03ca0fa205cc1c70016199c1fe880f06720fdc05c903b202e104c82043398092199c1fe8ec4838f012433383fd0d3e203c0f981c70e920ce22abd0170836410219cc3391c66393c2098e4686730ce4210841b20410ce6813841720a1071e4078667025a07cc19c81c71c9e41047c481e51fa5071e1fe880f0cce07cc19c81c70842199c0968f7d20763e240f28fce838f01241ec83d70b96199c0968e3d1f1238547be9431038e066c1f4c1df1c090ce61f18339080e103c7be8e4686730f8c727840b06710f8e1f18e4f080a409a1f1c401081e38ca05cc0b9204e0ffc82840b987ba101c05c43c588ba124a1ddc021051606b219ccf7d20a107ce1fe8078825b204409681f31c4a0bb6222807883e704b4408866703e63a4c0708f7d1ff90b0648383e283e720440968f971ffa037c771923d1f7e066c0f08f80838f01243338493263611740d3c7c10c45066e1118e7e825b20440d38e25025a3ff406f80e11dc63a4c91e8fbf03c23e040a9c223288104b602486670e921a7c4088fe7101e400c404900d034e389475b8903221a04b455a80490fd610c47f885571c4a1d2475b890312f2443447e89070c6a352c6a686670a0a14247a791011f7e07847c081c7033600e40dd81b9050a0abc14e82170ef60d443a682ed0fd2) (ReplayFast.packedGroup 6 0x1d9a3bad2a319a91d9e3fc8e630b3a0f7429f85a30a66015c67085070ecd1b3e2ce83dd00ba14fc2d185330ff2195c2ca84f9069607cc2848e7b121a24b436784d50ecf207461146cf9ac234343a782c715590bbe01792a882fb2e1466d405d83e601740be82ef0ece1b3c69c8d990ff607c40f38c571a2e19d45c292e3258636446ca941d19391b3e3b3817d069635340f394f716e634a229dc74117e1137633a83e783ca346a177c767174e36846e1923f0c96195c0be805d03e620d441884dd1a9234b4659880b004e1e7c26783c311fa241c29d82ef17ce334c282805107cd14ee32b83dd03e60d0c419834916aa34241f381e90a0a311c3f186cf05e113760f881e709ba3b1c62144dd8c9620dc41a8b7318ca19d4311417d9b422ebc6e1805d02fa371217cc835106619d416f87e082fb3684409834b03e620d441982f902fa195c29d87df0fc2141429282df09ba34346578ccf1d5a0144974453b8cea34a46d081f30696204c17c817d09bb36845d7805303e645d4190c90921b62fa20becd57197e3ab447e890702fa19d48cf8d1a82fb20d441987df0fc2141416f817d1a350be6409834b03e620d44198ba3055206d431286170c8e0c843ef82df0a0a3b1c5f78d5718b6368c68d801d02fa242486d8223078211cc64342dd805e0aa4ad0812080bb0d2c1ee805d0e4a2bfc26e82dd1b1e30b422a42dd89ba2bfc02e87250cc20d2c0f98baf0892358c16e8c5b18c618ac3f6868b129e253486d890717a20be461c8c3b17462f84267877485bb017457f84dd1ac619841a581f305ba2e8c15486250c8e2dbc29d894f129a436c483922305f2133c5f0811f19b6006c0b68c7096df2e8c3238625055200740f98da316de336417c890921b6488c1e084cf08e6047c0b68c8696df0aa40da8be10ada098c19242dd80ba2bfc6b1834b1b5a2ebc33081f30c5614ec4a7894d21b6241c17c81f303d22f0c7568cdf1a46450416e80630ce22e1430b81d51b722dbc6d84bc383d207cc6538caf22820b740318671170a185c0ea8cc519822dbe755824b24c2006c63644dd95fe01746d08d63175e1c94330834b03e62dbc36787670c562f0c2678be109ba318c29d894d120e300229dc72503e614ec3454c018cc2300226ec4cf0c561c9433087ed09ba1a2c4a68907187230069fd8505219d2f0e3b3834b0e4a2dbc3678baf0cc207cc2ca85a30eea2e8c2808a588eeb07cc30b864722821dd45a9cb5318c51dd6315874f0fda1a2c4a790db12ea2f0c1de8775180231725b7cdad0b3a07cc3d585a307ba14f4330862b0a761a2c4a7894d21b6241c17c8cd70c122dbc5e14cd780f230ea57fc05d0e4a19841a583dd03e6358c6a98d8f1a722ca431581e70d16345c4a6890705f2335c6b381f115fe315a6b3cecd08a9354e3b38d6300ba18ac392866103e635343fa81e703e21a2c4a6890705f231a43678b73199d32ee68681e71a5930b60178d530c5619840f985950b46454c27c8d970fda1a2c4a7894d21b6241c5e882f91976455c66b4c25844612525f8c8371066567a367c02f089245e202ec05d069636b46df8d63170a36d441990bf03e61b3c7558c9108e621d447e890705f233945f88c2529a634a2612c1e9254631a25f8c837106a00bc8ca8bef98d2257e0f48d288d9f006401181b90446324229dc7ab12be2ebc5b4405d8ece0174393812280bb0d2c02e86170ece36840f986cf17e22ebc29d8bef089253da5f8c661069607cc4af8b1517de1a2c224894f17e253da367c34b00ba185c3b386610f5607cc3f586cf162a207c345894f17e3436c5d18be99b86358c5e88cc8974700e47c746cf8fd60f741a5805d0c2e1d9c6d087ab0dfa19e433081f3106e20c491f8baf1ac6332431580270d16253c4a690db120e0f0417c846519ca1bc40318db508e6324436794f6972f34fc0f88c5c96e700bc22492928ecf0d2c6d6405d906e20d402e86228a771eac5b44123970a36d202ec34b0c8e01746da87271b5901761a5864b12be191c312866103e6048c6d18d591b621a2c4a7894d21b6241c5e882f924c2330466d8c9f01de01749368e630a0a4fec62e41238d4e0d2c29d864b12be189433081f302461d9c2b38a5c8ecf20c45f78c2d0abe30946d68dc30ece4b7a4afcdad0e871fb46e141238c96189429d834b03e636b4353866110661a2c4a6890712be0be493088690e9e337c650805d0e861ed45f88123089208d463181d916a707a4691474397d24fec2248c628a7719841a581f31b1e354c315852d0c8e192c6c88d970e4e1a9c3a787ed25bd0d2e5a984470c822e143a48b730d3a199c5be853b0b46165427c859d07ba14cc6d88d591b220d2c83b453b96a6111c3208b7d0e862e143a491830d3a199c29d86510d4e2e5c6af8d531ac218bc919874f266d2e5e6d086410e921a743288dc316ff3adc47e890722ed2df641a8831247e54943cf453b83e635746ca8daf1b7a007431892331212436c29d91251b7248fc6624b7396a6190441b88350d22188a5a9c74916a612da5b8cbdd0e062f5a3a1cc69089601e21a5c4d50fde141c61141f387fa07cc3a1912316e60d2c6ba4b53962e169c2ca8b8502a612523a1c1f306960ff43a190cb16f92c5e2d38595091e01d4246474383e60d2c5be8b71162e3e4c91f81f306960ff459292130cce))))) (q (q (q (ReplayFast.packedGroup 6 0x23fc61888752616253c4a690db12fa2c6475683bd18ae30e463d86130f7a310c11191d105523b123dec66f21b2019c15f83fb0a0a14843de8c6490eb21d462d48ff8e5a189c8b490db129e1a2c43ac6591886019c85147658fda1fe43fd8c6518ae2f4c623455b824607cc35387290d9a316c62586270ca611b42ad8c3122d223f448090db12b6253c365930b01ba30d43b28c43049632023b2c1e710d2311c3b2847318c5156e0918c4b08da1bf424c8b1703e60d341a18eab1756185c3258c3518c6156c5e68c5710ea0fec0338c4304b64fca43ac5210ace31943f68bfa8d9b016c731455b91fe2c6228ecc7712a21b32091c12305bd0be6698866b03ca3442091ce1502460b7e00d8d748247048c6c58d4b1b7d048e6c581230ab60b7c28e8c6905f2436c0f881230c4e07cc19d83491a5a00741778875121a31f217cc6530e4e189c0f9894f0d1607a40f88d0919ee192c6a287f9220610bc69c42df8ab6147432981230e4e189c0f982f9129e436c23982df125a312c63182ef1d5a30c44878c38925b11cc86d81230c4e07cc0f48d0d1a460bbc7568c79195e243e111898e88e720d4418864b247e11ca3b3c74f12090be6091862703e61a2c3f58b89106e169c1a7859d0b2a1d0c48787f91b8a57cc5e982f91a2e07a43b38bc8921f318c6e081e905f2348a3a1c7eb17121d0a2adc51d0ca6048c3938627003607cc6a78c4f121e156c86d894f03d21a2c68887eb05f22e245db455b83e60bbc63f82230ab647446b782a91d5a32da487c1f11a6124362328223016e56548e8451d803614746ba48ffa1b61fe44a78c7685bf16742d1867721b2019c93e82df07ee0fec21785368ecf315c2178b828d9f500c6b6451d8866593a239cbaf08e50d2e41b88312d110c8635c88688037006c28e417d906e1994419871a803720dc419817d0036199439f871a803705f46b1834b08da11bc00d8b1703e620dc419853b11fe368c6448d1d04463aac5d581e723a2192c64f8d3f05520c84306434b8ece05f46b1801b162e07cc41b883311fe36b4486834b175631e40f486cf18610d2e64a8c6d03d20d2c61a490d8c560f743068bcd1212114c86d8875077a009c2678cc9192205b4a8b47679b5a20cc41b817d11fe03743b348ff849a19c43914767994a1b3c5f7457f962e14ea0becdbf0036358c58b817d0ece15fc3ba8da30e562fe400d8b171ac60f740be876703e615fc3ba8da30e562f5c229846f069632223bac8371062579a3b3c01b162e14ec00d8b171ac605f43a543bf871e16cc679417d906e20d432086230c8207cc41b8835106219ac0be86f10afe34748cf890921b63aac644802308de0efc5e683c10d22133c31a879f1b6115fe236872917f105f632081f3106e20d439286f908da11bc2bf817c8df32fe45e6868f0c4514ee41b88310a751b3e017896c8c1b01348ba453b8c8e14ea2bfc075192114ee11286f88a3b006c6c5434b84460542177c023174105f67558c8880bb4934644401b869636b40be805d0a7e0f7441a859d1066168c00d87eb0ff21fcc16e8c631b8207a44ca8d2285bb192c5be401b8cae05f402e81f30036312c0f48d0d0a762e146ae8d5918ee253448392331cf635848808cd480370b7432b834b00ba14fc1ee817d08aa20d441882ef0036192c91f8473855654943d3401b970a017432b817d003636c45bf8c5c8037017429f85a30b2a13e41a5817d07ba115432b801b16a607cc2d38595106213545f284730d821afc5898c25179d11ce2bf8c688037017429d8c6903e611cc6dc8c77129e253486d89070036498464590c9194111ce32b857f0e4a1c9c5f88dbe85df311c5c281e9172e34241778d450afe1c943938bf11a850bbe29f81f30b4e1654325923f1d565494659849505de31f216ec6570696017429f83dd02fa11540f985a70b2a07c40f387ff1896310c73e8b8505ba192c91f8eab2a4a30e424a8c3105df135c2398bce85bb312c17e853f07ba11542ca85a309f2318c26a8e8317c630ec880882282fb017429f834b03e600bc0be864b247e2df48a981b90fd60b74306862b05de32cc0f38caf170a4b8c1118cc1198a31bc63b80230a3918360f9834b00ba00bc0be923f0c9614fc5be915305ba34b40f392a91a190bbe0f9834b00ba00bc0be923f0c9614fc5be82dd0c561fac32b88fb21b6253c34587250372169c2ca88ff0bea2e14111849509710b763f58d57197e135c9518cd90a123a0c30690d082fb017429f834b0b2a168c27c817d1aae369c16e8ecd19b10b7626a853f07ba16742d181270a1214d4540417d80ba14fc2d1859509f200bc0f98657162a05f46af82dd1cf64a8c66f42dd83e6242448790db12aa449466382dd1a8a079c3ff8d23170a4b8c6d88c771b7105f617786cf02fa1d9c0f9865700ba39ec48490db0a7e168c2ca84f905ba2fa23b3c05d03e6195c73d890f12aa168c1ee859d0a7e049c29a87f9106a0d0c419834905e21fa4336876703ce350c63b8b851a7d1d9e68684d51d0505f636782ef00ba1fe458a853f0b46165427c802f02fa4a8c66781e719a505f632b802f00ba07cc41b88330eea3b340be82dd194e23ec86d894f0d1631dc39290c319b91b3e177805d0a7e168c2ca84f90d9e1d9c26a84d919aa32d45f08cba8ecf0bbc367805d0a7e168c2ca84f90696) (q (ReplayFast.packedGroup 6 0x35e400d8b2503e6048c6c0866f0ce219b417ccd65169e50946c24123805e01dc091923f19720be400d8ec9050a39fc10481f3033630dc6418d7f0c4e1c9c63b894f12b22254922809b0005048e03b802f05f201746bc801b164a3b2414281f31b0618a40918d81064231dc7404321805e01dc00d8b251d920a1417c8d830c520aac69a894f12ea1dec3a78d850cea079c68942ab80ba01dc00d8ec90c9a16542d182ab174613f416e41238cde19c43368d65169e048c6c242f980ba00bc03b8d7900362c9476483211a6a0aac6c187f90fde0be2190c7f70ffe0be66c286671af90b7e3e5853280ef0be416f94f500ed0b7e00d82df00ee006c5928dad0cd6539a17cc01b05bf10fc03c407780ee006c76482ab1a99036655b8bed17ea2fcc2ee936880ef006c73f805d00ee19345d185950b4613f4587922928a2446203bc01b00ee432c21e8dad003601dc91490cb095e109c21e843f00ba2c943268837106a16742d180d918c6311c62b8c4f0ff6079c62191950cea3184411853318ca2e4c2838c2881b307c46a6407780ba006c5928ec9050a07cc2678077087e10f421380d9188e34f469c8d451a621fe431480470246352433a81e91a11036600d8077087a10fc59280d90cea0b7c0f881e718850b7e00d8b250cea0f9c62d40d9803601dc213843d1d92017489780d90b3a168c2998da71b1e35a46d487fd0a0e2a3206cc05d00363b2403b843d225e0f1c213843f099e11c40f8859d00ba168c299801b164a19447648285106239f46318c6518ae313c313874f0a0e1dec6038c2b064225ca03bc01b1d92017459281f300f2036403b8d4d00f253d206cc01b01b201e4267805d164a19440f98d710cca199c16f8c471a6234fc69c8d431a921a9c91989091a8a18bc3b342df86920d0c333866b05e60b7c2ce85a30a66310c6328c4f18ae0b0c2838b9085bf19ac33382f903ca011c68b94251a4901de6d38d3d1b1e316c3fe8a5f09ba44ba02ec01b1d920cec1a4807700ba10ec5f54077805e362c00d8077106e20d432691951b7e006c59280770cea37140f9801b1d920aac01e93f70876448c23282df1cfe08243a18dc31b6a18a428e42df80362c9403b866b05bd01de00d834f05be0ef421d80771a520d3c0f482de877b006c0178d130d06110c0f48c52869f006c2208f310d050b7e00d8ec9069e0d0c73f8d03005e2e046be407780f231a202ecd8b005f006c24c8077005e110c341402f805e017400d8b25077a0b7c33a853a8ab70fac299447196522d8c6cc42df88e20b7c00d8ec9005e19ec1de912f00ee017424c859d0b461a0c61b842d20ee364429987f3182914ee61b8d1d03ce34fa1dec2df00ee006c32685950b46454c1de447180360174282853b08e230dc6c8453b80ee006c239c42d25b511c602e801b186e35ac283907685bf126416e801a82471d3c90891a50ef500be03b805d003600bc2228c371b4501de02e801b033630dc62e80e11911017603b849900362c9432681f3106e20d4341819b12ba017422286651862318423887290df101ee2b4860a80bb006c24c895d033601ec16f805c80f7006c764819b0932257491493e10d0639fc131807b0ad2067a03dc01b02461264341803d08ae4aa424c801b0d6a2c9403d866d0e9501ee00d849912ba48a403d819b1d9244bc29d8bfb08e211ca29dcb691b59048e00d849912ba48a434180770c9a33dc214842d188601ec7628c5a80ef126400d8b250c9a01ac09180770d06066c4ae868f2452115c03d8cf701c211ce6438c7903ce31f203bc12300d6126400d8b250d062574914807b08e61ca429d84570cde01da29dc6650cd6350c0f28d2088e7006c24c895d0336017203dc01b0c9a00f42ca85a300f50ef65d184fc8247006c592802f0882048c338834b92be36b216fc72d1b590b764ae92288247006c01784410d6a12640cd895d00ee1d2c02e40778e5a1ca46d2405d992211c45fc402f89321a0c00dc12309322c5c00d82df005e0174640824b00ee037c64c407788da299202ec2df1ae236b44af801a805f15fc091802f1ab211bc644801b09322c5c06f8bab193d00be0918499162e0d2c16f8d710246126458b855b0036007403582df1ae2048c24c802f08b218ac45c90db129e0b7c00d812309322c5c0f981f103d214ec69f8d1d08e62f4c03390a31b6241dc6d786550fda1cac345402f85be35c400d812309322c5c29d8da303d2440c68e401b805e006c6b88c4f25b208246a786410246126458b81f3106e20cc29d8eab1ad631fc318846d05de24044ad805d0e4a1ca4367405d906e20d49228d6d0cca188a017c2df0246126458b83bd0c2600bc29d8c5c805f016c2bf805d05ba1dd4017857f106e36bc33780770c56048c419916921b6253c96381f30d1619649718d1c8aff048c24c857e8eeb20dc41a8d591aba191c3b2c66f0c450b760918499162e0b741a5c53b1ab10b760f9865302461cac315802f00ee1a2c4a790db22d2016c24c8b170a76017203bc12309322c5c41a87eb05ba01dc3fc87f31b6237043ba834b0ce64d5a03bc8370b4e0d3c2ce85951b22365c32387ed2be63662017c05b005e01da309c3bd0246126458b855b8a76368a1dec6cd077901de21b8076877b156c09181f3106e20d462d8c611896189c396866f08da188c3258c630eca) (ReplayFast.packedGroup 6 0x25f64be85fa9b5f20c4af54dad87460d426d4c5b506b25a8a6d3c5dd12cd2dae1ac8b6a9b4b0bf41d84d998e7e218a6cbd4331ee136561ae81a3061608341968d409b230d7c6544d8587360bea45fc4a9117d34360638d0c9b0716cc6504d81860a0eb26bfc39d2a6935f69c1860a9af31d1c1194d75a43649a26b8c2bb10320aca6b7c81310160ae26b6d0872b2135ae2f48d18988717a45ca496183c6310a385c9610e1515161ad9373107d137e2dc876b0a8a137a4a8c35b061a25444974d67a1aa53f26b2c5b3296933260978cc89ac7227c8754d618ba257326afc54f18dd357684893889aaf179c2ae860a9aa716cc2fd4d4f8bba215a6a6c8132521262e401898b076135262d993449a8f0e048b04d458a4a15da496c5d51259350e2ef8d3f86ca2ad269ec4af27f91ca642b87290bf934d61808f809a530bfc1d84d25a12222841b0828d2b61348e0bc81949a4355d40b691709a3b170c2b5860a9a3712b43054d178b8e346425886e32695344e2f695d29a2316cca7e4d0da8da0ec2166c2ff059934263688d0910c6163c2cd90dd066e1aca684c333067e4374681c5930d6533de9d6913e99eb1f5c64c4ced8e2a2192674c66924f533862548b1c99bf027404d8aa899bb12e425d843d0929336e2548a7899af29e424f8a6499ab12a45784ccf8a76389a059c011001602ca664c5452a3d331e13b91be8b7f16fc04d96c6998b0e0ca3894949983151c25285fe997f1b246504cbb98f6218265cc5db18dd32de264813d0a6d32d600a80132cd132ce3eb87d10c4532be2ef9494994f0264a9b93bc99430d6c9a183ae90f317742d788792155138e2a084bf0bf24a2c2714c9f8bd21df264ec8a12122427264cc5ed10b9325645090912a1e429c41f4c8b86ea2122644c5e90b8e218463d8862924716ec0808922845f087c1178350878721242c78c9310c1008e01183c2990f1024255918f22e9320e73f92cf092131fe1bc95ef2c2e437463ec6d90c4531ee336915d21b931e63e48d1e8ecb01841fa46a98d521d9263bc4911b263e6a638c56f0d322072637c5af0bf531b61e580ab091d0b0e801906d05863f4a632c5e72591318e3f289530fbd318601b940d07b619244264c578d56021c2314c5387ee187423144f58e8a13d2627c5ed0f8e2172625c05b258130ee2779128987316cc2ee8cf30bf60c9cb384b638b6617745b14c3580620f52618ccf505ea07525b8c01b18622dc46764c31803607b40f38ce8985722140504b7183da078c68446f1906e20c431d86f0967b2dc459e44d58036341426a8c2a985b00c48bc4c2b803634146a6807903d631a2614c0490c452ec641a834310660d2417982f10cce2ec25efc6170fbd135641b88350b3a16542d1807918d207bc0f08dad1a5248f490a866b194a339431191ef0c7e370c6b18c291e621d246d084f917e6135420d8dc50a6e142c5ef4c2981be362a612c4c10aba13e2611c17709f613f401b864908fa0f5a60ac92b211650ea603c4a922c530061cc956890b321643ef4bf5868a0cdc1594bf38d46199c5f8c0490d3d292e0d18210949329245254bef801e47a25f6c7552ad52fae24d84a917ad2fa618583b097cb15246794be386220ec25f0c35526a12f4e25496a095ff0e142ee8afe97a316d4685915f05f12f3e25485fe95ff16cc57f4bcd8bd2217217cc35905f12f261cf8862978717c44934b9387262e4a5dbc31322552ebe2ee9190975712a45d3c38f117d2e862a793c2972f17743a64b9386263cca5c8c5b32d952e26a5b81e103de3f625c2d551126d2e0e0f881ed1c092e0634c882496ff24bc2a4932496fb055c41583912a852dce1cc885e96df391c5b4c1e11f9d2d8e43c884096ab10242118e2696a70edc6fc48518bba21423fdce3316a638f23fac3832a951fc63fa87fb20e61fc480347fb8fda1fec80747f5a01a41e43fa907096a7100c72a4b4f87020eba594c25d033d2446b7385fe918f231c4884b25a7424e7a58cc6bf0e612c5e1b18d46962b1a1c753487f90fe05fa589c35b25292bfe1ad9160956f0bfc1aa95ed26212ab625c9050933f09dcab2446988d223a24cac4a92de1263e2088e2892fb457c1d64975874a4e62455c8ab0bf125ce2e5850092bf13c40bb495d8dc63dc24acc3790dca211a4aac379264d248ead5892309c50ea647883a884af0a0c12b4951a1364f9247fc38511fd253e3728f70925b0dec0bb490f83720ae215bc369056d243613b839f2a5123fe1aa95cb2ba122e62e684fa856f09dc18982b6913709dc189839305e121d686b85fe90230e1467947ff8e8202ea3dec937212242aa3bac4a122c51d9e1cf94d88e9b12842fe47438b8e1be62f4860a8d9f179c2994683a17a334232ac7a7104d18a62f385348c4f226c4cd4613ad1a103c212841b202915fe2f685aa8a7710042068e2c805300a43a6451d883238e226ec5df071253aa238c6050b550f9e20e9506877b267c875434f871a2042190c261033d0be61c283ac85df1d8c07e949085bb0244a4d42d78cda1cec91042d188961d2435142ab85ae0b420f9c6170c3a1bd2091c3650d8216cc42040778c620bba02ec4fb267613f2017c5c71615006e00d8077005e133c16e402f80ee00bc1558d3500ba35e400d8b2503e6048c6be8d710cce19ac17c412380ee00bc1558d3500ba))) (q (ReplayFast.packedGroup 6 0x5624aee83c70aee5ab29fbd43d18c548cea4b89a52bc20a0a843c2dd02b125de1b08ab48ef749144bb877a9f7b48cc41f4fb986ca0e442d985fd1ae624d449b9085212234ccb6588410e9e196c31786bb12893d9e1ad9086982709dc69743098952304a0dfc39102ae20aca1d80c703ee44ec3d581be80530c240e08fb92a021a7431d863d0c7e19047dd8fbd1f623d9c35f876d0ed600a29f9d57d002d34d60d18d34a7df2e4cb5f8bb6a7d71f145e653d1801e13328c8c385210646423fec56b1a3103d607a87fca7870e048b147fd80c6053a1d6c8ef126a26441d68d530ffa3592955c5f525554efe49a8d5aa743043caba47298e525a2a9c1c67327054e7e32483d2a7231e54aaf538f8b9a45ac422538d8f2a0ada9c1c3fb21e201843844dc1903e1a4c6e08622a6e73c2c40f86932b76188a0d3c7cb034d469e2e68849108a0cd437486d7275a33dc8d393dea6d309c41819630a6bb1c34684527fa7d213042f8870924fe14da676c7db19d94d461c09104a6971fbc41f53478bde4f3c0c5530b996636f464c83a30cde1c72983c37b26163454983892ca68704940ce533b814a02ae0558016a66f5c3424753278e124854030808b28c6034a7c6c6c11f194c961f69214a5c7173c26092e2a6275b8c0ce530b80763e949a48f98a5cb13042e792e50f36563c08b93e124761402983d40d1f314bae7b88db70da245ac67ac71119e94b9e2f684c1074a4f3c9f4818b2c0a49fe29e855f24fd4b962ea84c10f36045c971c55f09f94b7e1d287db29754b660a1866f1e16117c7f652cf899204f408692eaa59b1c446274d678b66359c4974dc58b9a3712964c5f11b7d31861bd85d518c224b401d896307b619147cc52c790322122961c45d0c4540262f39008a5831dfc3874721806e1c8295fc50b1a654ae61f983f50c2e002c1eb52b787ae3092950c3f326364a828eec67323b94a863888bcca52717240ad85e71b6e3dc432186d119662f3438893c7278a1d5c62b8463119224b2945c3a3191142c6858830d2c8149f62e3860aa4e305143ed96049f473e8c30552618ede248a8c0c27729790b761e391810ec6514cb8686b505ba45c292cc307111948ce3b188410d6a514a911d6bb277d486e08b90949a37171468d45158f660e240978514a42b17bc9974b4586d24662578cb45018e2bc2908c21d0545480e3b196caa3ef518c0c551a5a34a47ce0c68a44a3df4f8408b83732ace087415951e9a71a0aea8d2d1a527c20dcc0c7811702b647a418883b111e22334848835b01220e7413b8a771aca1d8c9a682bb03420a8c0fa821d041a27ca8f4cd3714f546969f0811704ee0dcc8ce8a7ca33f12945ed519dab1e1e6ca27519b84ee496415d4fd9a00e39540f28fd8a32b465481684052085465620e8411202d463e8a9918da1ae36425cbc5bd172d460e1b3812aa303172ca48894301fa266ca6d92e6a2eb1b5c31151698d3212bc22c515f860e0c0c50d515d944e0bfc52751578902595a3fbc38506b620ec2d983ad0fee1ff498996a6a2a716c45cb40e5813a07dc0728e80a2930d5cb514dbf87320dbc2e88dbe9e83142c2838f409bff37fc70d81e11ef137fe0ef81e51bfd450601c95bca27f07f412d50b9867a42e2394c8f711da23bc84283850bba16cc3948d82a14f1afc85348c780a6231c8cf4f4d89524ee27a2cf411e9a141c7a242eb85d6212289bc03d22a134f669e85a12ae944be1aa96a2a24b179c1fd51198f8e4fa2886c1a31d8516262c4910d1faa0784728510d83de078c70850ef8e8a3dc2868c3750f49433e77e81e31db5430e440968aa17b027ca4390ea964b4e7c5929055083a391a19cc3391f7e3e040f08e24a15f077c7ec50ada00e3efc0f18f80a14f16f46504dd39ba6082c72d4b89971252dc7b981e91f5142762f385651a31424e3609092a137588438448bf871e16cc45f407b8b8612cc03d508b89425a8a843c5df198941ee3b69344a0eb12a4437504786e2254a819c1c11db540c684490852b224d1c69950098982157429b43d189d20f449f34fed8b9e43dca974fe3a1b25aca7efc36f0f5921762e8884c85d34ce49c5885c85c70ba417183509fb710ac7d24fc98c9a2e8a7e0c42723b925de4ad89769f5f1f0c13f82f49f5b0124ad740b9904202e44134fa38bd606527ccc37b2d393e4e007800b029d3e3e332864124e13e361b2964110813e261ac916085970d541654ec5862a3b1246fc38711bd34f62e58d3c845f006c1174c6d8ba631b2664c389199114ee207853a87cf10541f343bb8c6e0eea7c2c01b29f1355e2e18d568e6f1cdcb154f83805a4a8a632c55d18c932de2f78cb699db0e8c6764cb5801e32d25dbc393176d30962e18c24921b0c54486460d8812183239ec5d12dad0a1e31c8286851f0a3c39e4c5788fe315a7bec6db271d30fe00d8c3e9a0b006c6824f318056546a78bc675288d0b3e1c382ce9e23056c7d14f0582be4a82165c2ff05953c061b995949dcb0e8cab74ecda8125332762c39b2ac13ade1c090ae9d2b595ca1b4347868e59aa741c2252d253a061b291489cfb006ca084e7b813a4ec273bc31529550a8e00d82a29b7b17b46de4e158bda37161b783991b7d370613f87609b7f32ec4934dbd996621826dcc37b216a1bbc0579451247e471a6dad323228e5b526d8c3992731) (q (ReplayFast.packedGroup 6 0x4d60738d3b0b9e13042fa819d0bde0ddc0ad8135028a04f40a1818303024f3c8d080a3011e05dc2d389a506a20a0c921861f16f2158429984f91e5220725bcc4c1063e49e429184f918963ca4a5387f12a362de48ae912f171949e626085f50a6649e42af9680a4f31304299855f22f213bc25a94a71c8e408481d840516ad474e09e814502b6039c69d81432342060c1bb8181279e028c04785a706a2490c6db4811898217bc90a853d0a7e1eac67941358bea06742f7813503160df407384c10bba20442b085370f562d468e988549023039c2fa819d0bde04d49b185dd16a2130440885370f565a9c8e9c9a711da2da25acc56122b214dc37586d9034d2d465d985fd126a42145c548118bba14fc2fd8935128242144408b50826b17d40ce818701ce13042ee85ef1aca04d47f692150a7a204429f87ab16b217ecb69893716764244497856116713fb62e784c106ee056c03080d3011616ac41a801b09aa46cc2af83eb26ae49e209acd3b0b9e13042f7837702b607f406680cb28c643dc09a817701f60d2413e85ab25ea315c30c861d23a615847f692150a6e13ec61187630f56109c12f94b51766416c5218a4d0d7e2942a5ad6a71346269c84888ed296a454c5fe51d382b6173c26083490b5643dc3f095d90a7a4b8c6294d658bea067407385cf098217bc0ad88310b56022c23186d91ee1039e0738bf78b5e16c4533497f81524f3a073c50523a61fac073897e96f70e14b4583af06aa2dea4bfcb69126e424449a90850bba541ca9083852d4e2fdc5bd88570cb60afc1ad88411aca18bc353874f12fd2da68a98a64902314f4408853481cf253c2ea88310bea06742f7837702b6039c9b18b69027a050c0c19543001a02a4496803904d6471c0fe86d92ad52da6073894f0bea06742f7818b074209aa073c5f523a6253c25c85dd033a5584a8f8bb31276222c6db8181017a55b4006800b0152034c496923f1f36092c5b480e6aac336dc0c081870bea253c25c8c610baa0ddc0ad877f2ada003400580a92ac2034c49681fd1b5e092c956850305fa4b1c40b83b108b223dc4ca9642aadb253c2ea883102b63dc463f86d90f964bd406b95e12a86018402f8539102a19e297ac5ef01964bd4a31556b88c636bc2d584c725595586054802d1259550e0908017014624b294cd2990241541e5ac95431771474e52291d32ac12fde5fb9506aad3131c3b05561aa42541a8e9c5f523a60672408c53f0f5620428e9cdb723a6175441885ef02b65584ab1c01525eb132497a55619b6e17542f7815b1ee21bac36c87a50eae118c62b9551801a04844964b8b977a4c345c54b9d84be36e25a8cb5116f234a45ce4b51870a573c9868b508357028c0d55543a1562efaa9aca9f0a9e2a22a97ca7b0a9e29ca59bcb8b21422cdaa94c4a114c92e866018a87147a2e8454e552786b616cc1c285dd0eea29925a6cb5f16b659e45a65507943e541c514552586b65a8a845d08b141954064a0888121165a2c50a508b925629f25fbcc0317ee422c537950114615486601952097ef422c5fb552194ca422e1aa908aaa3f454c5214bb389422ecaa8dc4a117f5541e1ad908aaa030bfc3b98544a6734ce49c58c00a9f31bf43d58c00a9ef3e2c22a54f58eda1dcc54254eb80c2005a2f9cc570be5539e9d68c96a9bf004c00581209927324c3888b728f5b17543d64c118baa056c1b78831270a36dc32186d90436210c17582a10f490c261848c10a9b74a44646880b0dba3e526c2c1cf1b09534e25683c70ad21142a59c8a1020952be115892c9a1352bca1d47158e2a34245ca858f192e1f143df94d3278e52caa6cd6171925534e64996e0a99b228408554c984fa48320d5c0a9002d06a60d481ab10e54e86b0b80bb11a64a423d6d4c907460dec0ad883129621eb46db8f710efe1e2c0f993df2886475464280b5850602d449647ad86f636dcae387ad0efe4e82a64d61718fe57bc9d0d3df0f8a5b8248bc5b520fd234e3df93de8b0713149d0447586ae12a42d8809d0d8653346ad858308ea245c44088d3299153361ab89371282233444094c9a9860cb4aa554c3813a1b0c1094c7d8dd631f2a5ec355232152ee33a87e8a1af0b943ae956c92b718bc4ad4b97aa26435c5cb52d586be05a23a6ccaf211224d42ef85b10e9902e630d92d480ff208405c807f104d52de35a949ca48b12c4a4c4aef88f20d1a4adc95b248924562ef8aee91cf239c48a54ab818603ac43950d58b6617f486a935ea93712949dc48078d0e0c3c4034cdd99ba124a167c1c1047a0b3c37e87ab16e552460f89580a90f085c11083509107177c4418cae8d8b01e46fc46b98bca0e0c85385bd06b632849a283af0d8a1ae4477908526aa4dec32d874f128944ce41a9132a8e70e8c41981fd28db5144057837702b6296c119861b287a00e40dd4a5b82b60ddc057945106a2296c119495b92b6244a9e8d3d107b14ace259946ca4934acc0a55099ad7649224c1c56f2a4d0ca635f84a313061cc4194832721313a060fb8e80a8e31714256946d8ade1be2a2ac6e7015e5262a27c44f0ce65012a23d61b20c950fe3048e4ea86f18248135433878e15b48b454258ada514aa0ec6e7015e51baa08c54d1501500e13e9462996b4eac1b98277062a4d34ab98cb528ee518cabe532b84e24caa9fec7630d6a) (ReplayFast.packedGroup 6 0x496e2fa80e7033a15345b48187244e018429c85ef259e044c4af837702b6467c11995f504d5489e2fa819d01ce4b3c0898b69030e17bc2a6895f06ee056c8d0919f236609ac3a295f523ef20741568824a33f006ca714b6981ce044c2a685f5033a17bc0c5833f259e257c8ca919f2c720df4a8591f714fe17745b48b51126a1eac842853910ae0fc41f6805b0dfa188c25e93570d6547de2f7818b06fa4ea43d58a7f16a317745a8519f811e4ea423081a6a32b0cfca3e826a8a9b2cd42fa819d01ce4b3c0a28143030625fc2a691691fc515362a685f5033a25fc0c085670bea12d4b4090e99de23a7406d80791c8d263e91383e7131e4042845cc4d06460ae22a6c5f501ce06749678143030625fc8b4854d028a2cd47f1ca7f1743291459fd52717412cce1c28b328a9b17d41bb80e7033a25fc9678143030606048b4919502ee164c8cf8145166a17bc59f854d14fd2cfe967897f0b26467c0d78591028a17bc1bb81fd04be08cc7f192af04b515365b48935210a17742fa854d17662ccc42a87ab167e12d4b67905096670e3c5994b3f86ee05dc2c891f70a6515365b48941110224d484285dd06ee05dc2c885f5070a422c9aa88570f5614cc87491f7096a5a047c38ef11f9e41444c282370a9a2cfa8fbc1af06ee542c1f591f70f26188c10082330daa09aa8fbc81d0d3209aa8cfc143279e46840475195aa164b3c0a1897f028a0ddc0ad811328ee468404785a708c20a641a88c85232a069c0248826a32b49444118b57222945a60ad892d022636dc8d082a11b5d25fe051897e966b17d40ce80e7259e17bc0ad84c10b9e34ec8d292812a7e4f8405193cf002e257c5ff855f09aa2cd42d54c398b6616c45374b358bea453425a968108c641747ac86210c3a1f849e5906100c2440c7788b351f9d2ffe26093252d6d2f762528bdc971742ac54444bd8bea12f44ca91d296f744a4016845496af1a4434b8622969b12845ff495f874247da494c4c70a6d039e0738a7e911f12a460d481186ee056c09e8143030606049e7960f2342028ca7947fb8bfe223c07445038496140a327cc530b5514ae7f38e25080a3fc20eed1950ff5039e07394510bea06741bb815b19622044a6f81dd125214ac0c38b2f03fa193c00780f106a2006c125832500e20ce2327d451024200b401c824b064a0ce2295c6fb015e17bc2fa936303160cf419f837d16721d5c3d595690c9e14fc2bc93350dfa3df429584c90a7a10bc1f5842916ae1242295cb390bba17ec49a908528a202bc1bb8121007208cc35a852b1715193e9b18cb70c9d1d5ea978cf28c9f0c7c37d9451015e0ddc090802d0072529c11987570c9d24a60ee80e728a22044a6f85f5196202bc2e9819d0bde0ddc0ad89290ace135492d8b4d1aca257c0c38b2f03fa097c1a884bb01e2048489480390922092c37681a70a7a44545c4495f8ace14fc2f7936303160df459c8cf30f56257c29e4b4d8b421324894949d091e2cee37384ba92bf537c1fb91150c3e185c3d3831b103d24a60ee80e728a220442fa8cb1015e06742f7837702b6257c0c38b2f03fa2cec090803904a608cc7be86ed1252069c92b91330c461e9c334881c9677514405785ef06ee056c26480f127b20d44494801b04652cbea6f95e12531257ea2894df015e174c2ee85ef06ee056c9b1818b067e0df459c89290466257c01c8e630f561f2c09088550992269c6b2853511da069c1fb85fd00920f2424c845892531bb436d81a70a6e131c3d38b2e83bb17d40ce85ef01ce32c4408814503060604a28813d024244a40ee853f0bba2ce42fd894111022dec52241dda8a200e401680af03ba1bec18f94a712ca193a3abc6b50a55193eb118b4d20d60a2c7d0452b870a2dec6c188f7183a3034476892883bb5144a6f80af0ba60ddc0ad87570a561f043e58d650c461bb402482330c9e07f440681dd06711d5e05785d30bea1d5c29992512bee527424786e70dda1b6c25d96090c451d5ea2894df0ba6056c2948d65165e1d5c1fb861f0c2e1e9a3abd451190a02bc2e9815b22d20fac59d84950eae2d5e3768622967702bc1bb815b0b4e0d4410d91c6967316cc2d78c0c965f0c6c41048118bea039c6589451015e174c0ce85ef02b6130469d810f16f22d5c29f85610abe13c427784d50b56117c87b92790f561484408837d070a0e3c0c5946316722cec597876d187120462ee881110aa16cc4d388ed233e17fa93cc15b0bde174c6b280af0a7a0fc402d806126c6062c18f833d294e55a431186ed09224e8c3a489650fe21ea45af4b5782b617d40ce85ef0ba613046b280af1a7651440878b7919620ddcb0292150ce6312c5ab91c32b921bb4325936328c6577a5abc673098217bcaaf970309aa0fdc97d84e908ee01849b1831f294e2d5c25291d39c8e3bc406d8e9c9acb4f4c7be4c4b89823c2c0d38b8d879a5c0a5bcc14303024f3c5acd1a12569257e2f78cb70a6e44a4a4e4135a16a20c4a2885d30bde056c2608d3b09e216ac22f845d279e43dc8b583f12429039e09a85b10b6629bc2fa819d23a604d42d885b314de039c26085f5033a17bc1bb8b590bea06742f78d6503164d8c0ad80e70b9e130441885ab026a16c41bb8db716f2572430e867308c64854051895e96f30df4b02853f0abe59fc2ff89411102290c53d95cf143d)))) (q (q (ReplayFast.packedGroup 6 0x174c0ad85f509aa15e41608534826717d40ce85ef000a02bc07392cf27562de44af92bb28a2174ca85813303160cfc8ca92b528ee0ac41f683f107b2188c36d845d09290ac6002945101ce02bc09985f5033a17bc96793ab16f2062c19f92b528ee0ddc4af919526c6174c11782b105520df42b385390a6a52e40d385a100d21b6c249843f09290df603c80692716075c335881e845f008c119413381ce0014a8585f5033a4b3c2f78187026604269d59451015e174c1bb815b00c251dc8d0845f233e08cc37386ed0db6188c1f584d509760422099c5f5033a039c96780052756061c2f780af16f2257c1bb822f02660a7601191b2845f4aeca2880af06ee056c0d8829d045e525c0d385390a7a159ca4f41338bea067407392cf000a4eac0c3950b0bde02bc5bc895f06fa14e429a92570f9616842d1813300ee0ddc0ad949728522d5c3c9946a8267017c02a9451015e174c0ad85f502650df62b384d500be01542fa819d01ce4b3c00293ab030e542c2f780af16f2257c1bb837d1016204c15a87cf00ed0df626a85f5033a17bc00280af01ce4b3c9d58b7928a2174c0ad853d05831684099c10909761d245c44109891e330c2494077868a296c011c6e704d5007e15d880d056500162fa801f0a9a039c002802302da088c1bb819d0bde062c19e936300ed008e011801f0bea067407392cf000a028c05480170bde15340ad818700c2015402f85390a6a168c26381091b6e1e641188223026508c613b87dd285104ce3f083230c2104262fa819d0bde153401180e7259e001405180a9002e018429a85a3017a007c0488b3502120ddc10c932c82132cdc5d095352769008e00f85f5033a039c00285ef0a9a05b41bb802326c6062c19e822300ef0c8c15940238046001405e853f02e602449da84a9094225545fc4023800a02f459a801f0a7e024459b93b4803f17d40ce80e7000a17bc2a6816d01220ddc00f853f0ace5a0401180bd2769008e0c5833d044635c200fc0e70a9a00142fa819d259e028c05480170bde257c00f80610a72495c084401f966a0ddc073854d000a05cc0b685f5033a4b3c05180a9002e007c2f7895f26c6062c19e8023036201d403b83ed0a7204263d5922680ef17d40ce85ef12be4d8ca5c818b06fa0cfc601950b002e5a0403c806907e2188c53f8b331ae61eac37e93a90d65008e15d82b3102e203429c94b900b62e2200fd50b0f1e5aac37586d918fa08c40d383f105724b1c29c40058a9a2cd42fa819d01ce4b3c2f780050046007c1bb81770b2a24b40ad825f12be42840d7908b238d007e59a8005004624b41bb81770b2a16442fa854d033a039c9678505058215e409994d7003e112422380770bea12e4a6b83771af2468402f8b88803f24b459b837702ee165478d85f5166e3d640758e9d0a7e17fc49b9091126a15e4142837702c6082400f8f9b00ef085c9968fe2803f007c6c48d8707fa300c31290210c720a1c45d88bd112e448408483c11d5a01dc269846b22fe23ac2ee8c20858317bc29a85370f5604cc030922701a607fc9964133a6c63f8a011cb350bea00143728579033a17bc2a680e7259e044c4af816f06ee056c0998187167a008c25c8bb3068a0d3410081ff2342118c02f85ab0a320bec7f140238a7e2cdc2ff8937212224d42fa857907fa17bc967811312be0a1410485051eb23a742688f9b0042008c59f903b00a218948108287058222d2312c3db0c4a185c30c872320b9008e06b802320b9134615496831afe3f8a011cd891b0e300c1fe80210c4a408431c8287117a44841e0802300ee11ac82d8c4d20be134447585dd178230846688c1e8c4b0ff41ed84410852110c31290552076391c0d6865322fa4fea59ec19d030e05bc0ad883118c236dc8b482a10f0e1e64a148b3d12aa12e259ec05500c2114c347826a8eaf12845fc46e58bea06742f7854d01ce4b3c0898005166a0ddc0ad8133030e1b9459b8757097212d459e8b3f0a6a168c2638b691767467c6bc4b69868a468402a84550d1e1a54a144b3f82260ddc0ad806107d64684a1e919f26ae08ca59ec5f5096a12e41ed8963245210f4213843f28fa519429c922517112cde2508bb32a362d34a97883b17f91d5e6018d8b20a2588ca9a8385167e1d5c99687ab2342018429c46e582b620c46db9169054244443c38799055a018402a805f285214e4308c6671bf104ce2fa819d000a2cd49b18fe30bea06742f7854d03160cfc07392cf0226257c59a83771b6e444411986e504d500162a68b350bea067407392cf0bde1414a588b690266159c3088b370c2205e40b185f5096a5a0478d80051eb12cde4af81af00f200fa002d6810a7e17fc0028b3714c5226606b8b3d20b918461bb8d151d290016b4085f5096a0a14810925b1ffa18444498899000a0afc1629226a4b7206c5a8c07916492cdea808a4482670ddc5b481770b2a16442fa819d01ce153496785ef0a0a4f6429a85370f560a140bc815b02c617d4913823504be257c25c801921b22cdc5a68fcf1e363d6402780eb02652cde5a8838507162cda913ca7f16672ccc5a84b6996d214fc2b380e70a9a17d40ce94b10bde4b3c089895f14fe2914b4095010bfd2da62fa819d0bde1534073950b02b62da40c3922700c2015402f85390a6a1f2c2d1925b068a50a40d880491711) (q (ReplayFast.packedGroup 6 0x112456d4af78e062bda5add4970c451f9e0d387e7292d2d660c6800495e7031c5794b3f884a106471447d79e161f5a59ec4a517512cee227803108ad2cde2f68b94966b0dc485441478b224b8209fc147027e04ca599c7930d26209a597c6730cce115a52dc79d1719262e260853300ca47ea3ebc5610f8e207434c87d68b0316046af497f86fe280a4aac4a91b4d06c60d887930d2e51aa45ec76b268922d6519936914e5221698a854f0c4d20463ed82f685df557c17795768fc317b467647d78ac213042f687c71a26326485285328fa316d42d78ab08eaf15843e58c4a8dcb2e1c61395ab15a11b6e25088828dab29c45158d91139118967fe8fcf03ca391a308c7e705951536727852b81b63a8a268c15f2a9d0016002964a826704cc05380168777432c9a48232859720cc0fe8dac856322141dd41358bbe58f2011cf8308a100162fa819d004625d400240a3895212945eb40238bea067400282b1004604d40ad88330bda175426085ab25ca34ec4a783770bea12e466b84d10a7e49c421f831f0a56028c4bf816d1e22315c973921509f6308c3d5842d1e5238647fb8ff5149a28e451281e9059514ae93883a5026a056c41985ed0baa13042d592e51a760ddc4968e8f021e14ac99393471dba20440ff80db0a6636bc70c8c852aaa10b427c44d1800a0ac44a78023026a335c2fa84b9074a34ec268813502b620cc2f685d5098216ac9728d3b06ee24b42959363087e0c7c7478ff31dba157c06d95551c3114ae1d285ed0302022c235927f08c639d49b7949689a3028c9a380bd01224ed2235c6af2bc90ac62fa82b1033910fe2a6843e8563008c2688005056214fc2f6815b106613042e785ab1a761844045818125ce485499387d700c20fdc2c1846a85630ddc00285ed00460e94268815b106613042e785ab1a760ac4295861101164b9c23187db0c32525c8e1936f25c643f2308c70910224a42295c0050c4a0e9401184d102b620cc2f684c10b9e16ac69d80af28a2117ca37810f21ee4f3c97393472aaa4c9c61d80610fb6124424c85ff12822204295854d076114ae18f852b087f10fc516452b8a562902158c5ed1066056c15880bb25224f4c40895632c2a1c22268c0051a7617d495d93e1033a024405183a5268e134405e853f0abe5a049da4595a85a218a011d52f0045153621f854c8583051c09f8016804717d40ce8a4500462594160454d94760c3450c43e18eda1dac51142c1800a45bc52280230582001418f929107c254a4b5043e18fae1f441d28833015e514412f86a5165e07fc38493470a4a00b474842c1800a17d48b7831f056212e4a948ffc85634a443eb87d122de0e94419854d03fa1a92011c023000a0ac40b9ca4514f60c1c5194023948a2f4c00282b1259e0e942f685f50c2218940b982c10ba602bc9d58b790e120c8c1f080230b290f861bb8625015e51441be93ab04be0ac412c92cf074a20cc0ad87d10fae296c8d09429280e06c4b3d8df88583546cb5042b1874a17b473a87db26c605141f082a882e729145e98611000a17b4419815b01764a448b7870d0f5632cc15882c1229a05cc2d585190646400a160c32305821d8c4c542b1800a4a4405d870d196606c412f916f04b21f443888625259e0e942f68833015e4eac52d8b7923421cfc3a08709280e0184b4d82b08c2300141d2883302b602ec948916f0fa21f5c2ab83450d4a1d5c30846a5845e296a31cc63916be2f2c3b98bc48c732f1c5b0876b16b518961d286d50dc236f2308c0050bea12e48b783231ff9165629e853927961684a2d454d874a20cc05d929122de1f443eb942d045e080452d44d3862a4602268c5cf259e4a049f0897f17fe06aa24ac5911e1111ae2f78061030234ec2e7855f1fda47ec065895f21ee4b3c9e491c125c511262ee8976887f457c8ae437d868a47f2160c1b128ca51f2154c27705f50a769d488211f4a123c59d8494845f1bb436d8622830f47e422a413396b2005a084d49716ad039e22f90f68047514408693ab06ee056c084400586ee17d40ce85ef01ce4b3c00280af28a24eac5bc895f0266008c0c5833f256a51dc0c3805b07e2019c1f6822f03620aa435094a703af52447ec4187800a514407380af004617d40ce85ef259e4eac5bc818b067e4ad4a3b93630266257c95d81870af201e4a5c8068830f0014a2880e70bea0ddc05792bb033a4b3c9d58b790bde257c099802303160cfc95a9477030e06c49b185d303ae089413584af092612442d085350a7a462ca44806883af187c31084c703ae1c8c29a8069089a520c1354187833a17bc0c5833f045d008e0738005275617d40ce92cf0bde0ddc0ad8187004604260308109234250f2011c5f5033a039c96780052756061c2f780af16f2257ca28837702b6008c8d0919f0539008e0028cb10bea06740738005030e51441bb815b004608c610b919e80ef527429a40238bea04cc0ce80e7259e00149d585ef015e2de41bb8023098e09ec29e87d50eaa0c8c15a40238bea06742f7800501ce4aec9d580af259e2de4099805500be0ac40c3895f015e056c01185390a6a01dc2d182310dda0f24a4e4023a8a202bc2e9815b004614646b280770fba592431182ad0dda0f249338447092101de95d83770d4a0c8c15a834900ed008e29e85a10046516a158d451015e) (ReplayFast.packedGroup 6 0x8c40eb8b5905a214e40d787ab15c508c610b919f247e557caff41af81ae3bc47e7905d2076523c578866315b6231a0c3c05f000a098c01185ef072e4a6c66d9363031650041db81431cc6075c168864a80bf1d5c00282630bea017c0118b5f01aa06bc1db81d901ae3df424c836b076a502c0cb945104623204298955f0abe34ec0c3813f297114c66588b392a5e2da2118c1a704620ce20ecc263106617b41cc916f10c2218c16b942d032e0804a3641af81aa098c2fa8197015e01de66d91d280bf2d7c00282630eae008c0ae85ef072e135c0d794d719b614c41db818100ee48f4640938123ce017c8f28f852342076429c86170abe4a0c3f88a7a80ef069c19c84f3087a111c112822300ed14c672383b71ffa07940f88ba91f9d06be1cb85ef02ba0dac9b1818b076e050c09981d5015a0f2c5d081a7067213cc223801b042e06bc2984ba18922089419c4b5f800a098c05185f509760edc7fe80a30bea12ec01186a320aa01e40f88e4695e72bcc5a34757800a2e8494d82630bea12e45af83b52c322ecc66b8ef10eae41725d9c005076a0edc5d0929b04c6335c2fa84b90bde4d8c0c5940100ae398c3254ba1800a098c66b85f509720edc5d080d529ae06348d48e471ffa07c43ac8ba9a47a41525d0c005076e098c66b85f50972474c7238ffd044607ac7cd4b9595ee1a725c6cb831ca92e1e1758c7c96f70e646de4b79946629ec9868a7e96d3282c3c089d896c30e4c8994b5f800a098c01185f501ae12e41cc916f26722d7c30c931919ae3f3c82a83b703ce3ff25afc0d7285a4e5a5acc33923be075a27dc1cf09f5061e29c86751f16061a2bfc8330afd2d069e0869c9173130445c4af787d6199c29c4ae58b1e481a56fd24f1cc60ae244cc5ed1ce920d691496bc8fab129452b4697a93a5c0a27dc7dd05ed01ce26084fb0d2e01ca27dc031005a13ea34bc05700b64cba2d1c7d50c4514c64d285a30a65008e002825d0046159c44c451180f2069a26bc015001e57849a342df8b22163c16f40cf9f36033c70c81e11f69033e0f597148047008c06792fc88c314c428884610d2e077c6f184d71c111a5e6fe84d71bc114460f581e51eda14447b445318a621a5c6ff81e11c2e135c6f246979f6e1a5c78a45318a623c1a3f3c7cb17e11d660f28fcf01c23a3234bc4d71f6114c67bc84d71ee9075e8568b4103ce07b47b941a79fb2075c71281e91f7d04267cd810903da077c7e541099fea078c7da4023800a098c6d8836b072e2b7c44c802301ae2b9434881090f823e2c63e884682131a4463f859127b205744108cb70f1e1dfc92181088047226456f8005072e17bc1318db106d617d406b81a709821f9c3488697097214c494d8439088a062c29980231f1613fa34bd55f1efa3c2a298c5f516b108c61189140834f00141318db101ae226456f83970bde069c94d818b0286398c29891390872112cafb8b571efa335c325cf9b1ffa077c7e74531834e00141cb8adf0bde4a6c0c581431cc64b44067951704c636c444c85f5104a459c3e787cb236a14c425c822f2402035c7d58af715062a6451295d7138514c69518531254d069e00282631b62035c44c8adf072e17bc0ae836b0bea192c34b8b5f1efa2d5c0d388352bee20841f6842b222e1d641a8920d043612425afc5f5000a0dac131839715be22646d880d70c962d6625c8cd71c8e3ff40f581e51f363f3c111923d23a5192e2f78825104e459c3e58b59045e3df431191f90c9611541f685312366062a5acc5ef0972116422b864907b614c4a6b818a95ef2bdc5a081e70e4e3f725a0d0af1f512bde8058727200d2b96b0b882522ce1f2c0d38c7d18fe08046814899800a098c6d888988fcf13049ec85ef02ba209441387cb1f5a3c2c3ca883704021f9caf089a49133028c2fa84bb00f2391c037889895c712a466a8c1b15e244ea56bcb97153112f630d861f0d3d06c679a853882bf057c88940f180aa3c32067c1b1000a3dc436c85d518fe36dc3bf8cb1296257f44a7883102b60ed4421822b125a537c0789543019e159c5ab83eb16f5033e00281b1296257f47b8822b125a32c44a795ff031a097406784bc8363001413181b09157031c4ec47818bbe22ac6574655a2ce1952230cdff1c191126100801708c22b5a14ec3f10ace2d5cb6085388363001422483192a1609746d885f515c6063405785d328a24eac08680d701aa3df43c08133053a2bdc25d81b115c92cc60d3882495ef474c05183ed16ae115a14ec07900ae06c40d3829c95cb069c5ab882495c7001412e8db10bea335c25c80d7031a417406a8ef10eaf2bc456d8a0a8893001412e80050892063406a94510ba602bc2fa83b7076a1e043ab87cf053a2b9469d813e8f0317d42b380790976028c8e94757800a11241da83b71b62035c7be818d01aa51442e980af02b617d45718d3b021e1d5c0998821104a262c3c084f716ae166c65e4ae3800a52e41b585f529be43fc571829d853a4ea441088250a7210c47ed848e819f56e406781208893001412e80051b6217d45ac8cd70972035c06a905d08923bc2572c821104a18f43d3861f17da51ec7d74ae3abfe4dbc19c801b1e1d2b7e1db80048b47168cae1835088932bc456d84490bbe2d24598897716812b6e0638af695af005c0d5808e88932b945718ad715be))) (q (ReplayFast.packedGroup 6 0x25641a88207246e32f268ad47702ed340e67b87111e0a58cc9e39133123a55441034c9784ee0e7c3e491d528ea0c5464b870d0e224dcc2b882f299db1e54adf4cdf8276257a66ad35d29ce1b7486e4cd186e24cb2661c089040e32f6a048708997350b438e8671176d0ed6006800b01520ed2089c11329c1329e1898cfe97ff001453a47e784ee045c3f393e08d5b36dc3cc8f7102b60da44a986ad17fe1cec67b4c9d9ee21754585864317f24f5a1e1c3710f1e339cb0b86d90785326689e892c98fb19b49fb4b3784ee0e740ae8daf03fe0dc4a4b8b36989746ecaea8120982f057c0904b99865a530a5c2cb93176e2fbc0318ff92ac92cde18a878f2902565c8de813b1e652ba639d8f7095b334ac56c94e515d10bce41282f505e620ee346947a8fef176c60b43ad86b60e142ee883b0fee0eb4478908521224d2cb5347e1870a0dfc5cc4005800a2992325cd5d126d140e5c285fe88eb27c49dc89b8853b4d8c0a283170a050016250800518fa0a7423a8a78853b31f42fa80050972008c14e8a45013a063405b8e9c800b001459b85b11896192c62587e1004627ac4ff91531282220467c4c4b989629123f0c5b1000a1f8464c864b18f9326614e9363017a00143f080231896294c4f69153013a4eca649c94713e932161bf90a684ab05749b18145168a095444d4c818d561bd214ec29d13b131f601189f2984f27f44d689e92bfa309a626c9fb21d6271214ec5f5053a06725f5c4c7281d0a762508c4d0046177c2d885f50bfa24dc25c9091053a0dbc5f58c232c023e6c4f98c57834628825f5cc4d004616c42ef85fd127621f453c89f317d629ea14ec6f709360a7482d4c4d995a312e13080049877128486a4c27ab5627d2611d4b1032d02d60f9878b0efe510c95680b4984336c40ce4c1b87364662608d24f2b0d2ffe2ea8f7103e62f025fec83102b60dec1cd827706a2080c90c85d5039e0734b3793c5076a51dc36e919a97d71b0c9984949893e25222fbd6e50bed2d7e1c381c12c6d13462688016813f43ac04f9536963b159c58e4b5981322d62453c155114e4e925acc1a31cd12d2e3d58b8096570e3c415962e9647175470a4b17962e2aea313c4a90c4e048a002c00514c92c763e78ad2962f57f455c400589420012569c317170104760c689e2800b282c08e8005162e063401185b111062b4c9c38af4962f008c08e89f313760ef453e4995a6be27ca290c9e326be272a25ad08516f106ce3ce81190365126e4fc935f15310a7635f86c313f9047614e849b132a047414e85212962008c7b886dd037a4f5c34685f500f212d47239055158f07bc7cd4ab3876e0ce24cac29d1566126e24d8a568a430a742fa8023016e12d4552411d853a04744ca8520916b044408c8016853b128414e4739937643ac4f9429d823a00141b785f5156657f42b388b50046148434c81970baa3dc46db8c6127ae1b4436e877f07d61f2c9d7873908aa0a74aa948b5800a2acc08e85b1031a008c45a8a7f0bba17f449b88a116be16c42b3838f19de1eac1db8b8095670014559818d141616c444189d89567008c08e8005016e22d45528ab30b6217742fe89371142008c4f993a513752ace66f83b70e921d1c7498ea7270a1734a9a81f10ff52a9674e8a5f8136027455248b5816e16c42fa80d70972417474e88b50bba17f449b8a5f11422d7a45ac8b51695297e49b88a10b622e9c4c3cac121d62c7245ac8b5013a2caa45ac703158e2c5c59145218b622d6450544d7a4e6297c2a78a58823b135c0028e150baa17b41cc8861124e19b46e2916f1b62047424d8beb17b22f545598b8f108e4da45b2411d800a38546d885ed1b8a17d426b85790baa12d4828819724e6047226bc4d7000a38542ea92fc89af0ff408ec0051c2a17542f6839910c2249c3368dc522de36c408e849f14f226ec53d8847116a288208ec0050bda37146d8952f000a45bc12c85ed1c2a17544938dc50bea497c0bc85ed073221842828fcf20a2149429084d70e123d6481d94d70cc604744c380eb1e351f9e1ba919c89c7176c27147ad8fce1a8a157c2af233d1c5638a87ac97f31874649437d86e20df25f8c54119712fb61a291ee968b0e4c5a248598cda21625ebc02314e92f4e21692ec97970d9c64e44e38b5e138a5e3c363194d211e9ae837517824f142c888470dba4f1c6599460800b29942508004978b4d7c4f647d78fae313a5e0c375278a21223ebd2cd0e1a1f5a5d9c6bf2bf10016505800515c716c45324005948a2b8c4ec85df0bfa25044408b69000a27ca5d4d4b114412e864a0888116d12b8e5328a0b000a2914571838113e629f43648d82970f26bc5bdc3bd14292b8e5328b7b0b6200145718a45142e45244f34b7b8b6200145718a4514fe17742fe8941110227cc5b4c3812a952d7e4f390eb135d2d6653c8ba714fd2b8e092964a95bf0dd43cc884695b70c1c986908113270d5c4c948c78b6654923f8d343033d1d5e5218a05270e2942325d14914fd14c6a8587930c450ed6a3b892c837b06f401c8035125908c62af91fa83b3533c56f41af99620ed47b88c11295d00c601883da8047001412e8022830f20c47b885d5170d017e3868b7a8047061c2fa8197000a098c0c387570bea008c5af805f01aa0edc0ec83fd06d6056c2e99451076a554c7c183ed00b2) (q (ReplayFast.packedGroup 6 0x279a21ec43d1489128e36c86c9217a26ea21ec43d08df2914505846f01761c44386818f0e821b642518a7d29b61d0a251c4a314fa171c5e044a3870226ec5108d41061a29ea237c46f032a128c9eb8a7c89471c449f5446f88de27f44e589fb032a1b7438189eb14ea2adc6648c9313d111be0ca846f094629d453e8703a5d64a4a251d361211223bc4c981730dba29f2237c3570702278c4f086dd1ee202744e886b5060e31ac700443d81d227ca166c7bb059903a62de8cbe801f003c53b402984ee0aea007c029001e29e4074825d1096035c074825d1096064406a8a0b115611bc77f40e994f210f4afe878d005e36ec32181b70326047c05b80e913e226e450f8a6702022d62074cdbb005e190c21e8193016e1e340db95fd10721c0c52f811f135a309c4f489f509462294080888b1cd203a41db81eb1cd51c0e21e81930f1a26ec62b95228dd71c0c505443d9b7607cc0178643032602dc21e89f114da26e404c869d162910f66dd81930d6a29ec2518739087a2292007c00f04d91b669a889ac8c0b0bfc4d944eb813a292a21ec87d266110cea6688f0884f4d444dd400f94f2003c53243e3949e44144e24329a45208ca175c3790dd618f442642d394a64d444e442bd949e4d444e24249a036412c20d8e40830f0c9460d8322801f00a42e382bd001e061caf7837921ba1b641248b570ade2ddc6308c7f0f1a08ac112892d2bfe115433b8b8884930de40c38b7718c2171c86e884900f212dc1758a56830f09ac0fe815b06f2171c86e884910620b4c115892d12c60ca40c387a318360ab46c8418786f2171c86e822b125a08940fe815b1092190c41883e327820c940c3869d0492075a1f1c2ad0542443c19c82d103ad0ca61bc85c7109224b44b1818f02b6437436c8831128e58cc69d856909d6043c19287a30c0a16ac2318011011601c41948a751ff20f8c1cd81cf1e2e0bda1f1c43f0fc6400c807850b1e9d0ca61f594f724a10b4e1bc85c721ba2124115892d0d4601e44b184b701372c9452b400f813600a4007826a807f5a3c3098cce801f06542f5815d0b8e57bc63f837916ee1e3486e86d91092190c41881fd074236bc1158225007e0f4c1ed856f001a003c7d184630506109c2d591bd2996133201fc19516ee1e3408f85c721ba2124321803f1f464b1c2b7807905d60ca4520830b143900fe1d085eb0c1212dc5ab803f0866568414191bd039e209433c82d32b4500fe1d0803f08aa19bc3398677104a096ca01831a85d72c9440a943107c5086e4da8a470202286a04dc26b005206542f5815d06f2171c86e821b0db2212432188310742210c17588fb1b4e026c7d184ed07a60f6c3d28563001a118c1a3409b844a08ac9fa897b087a36b46c489b5149e026c58a4dad9f024cfc7124da785360c9247dc02906f2171c86e821b032a057441883a110921b64421822b11f61e8c60d829b1b2305cc19448fb80520de42e390dd043606540ae883107420bac42486d91086089411586b50c8608243048499005212dc1fe8a451b120ec447a887d0e6a36443d2828505360a847498f811fce400c78c918521a623ea6c8c4cf128e0c947c08fe7200631cc34392bc9b130c4453d4d7f88b219a42284a93940a0c4450947a3864a0ca437bc9650f460c3c527446f8e0629fa194cfe71d2611bc7fe42bd80520de4945826a805329dc5498a7d00520ca453589f10d82505415e4329952600a437b832914f91afe0e089ea86530ca44fc83bd0326270a194c6bf032602dc754809d2b4e26b2014ca7d065200a40c889d6857b064c4dc4029832629ac0148a7104ba531c5044029937205e41b58209073217a464f825d14120edc0148a6d18f236c415e8a3105d229a40e0812f1e7900a650485c1005245bc5349361115a2284848950f128624bc07e8763269a287a014ca6b0d0e1fac5048a3105d200a2194ca7914fa35fc12e8a7d03260ca4ad394c7135d0ca6ad389c9135e456c06386fd065135fe1d395a71279340e0c889e295272a4c53e4c85a6a2063c4e34a9394ee29146428a92997f0e0465f4c85990a2992650c15b06ee0b2a642ca7906b64a544cd899d20fa22044958d03190a35fc65089cd0216361e0c789ae9aff0d6c94a899b20fa042c4b889ad1ae7063c4e54ca198f2340c0fe835b252a2674440899b20fa20cc08583b112ca411c1b8932d02b626aa642cc8506b64a544cd907d0d7e16f40c78ca106fe042c4d94c85990a2742681c6bf0b7a0e0c6504a958f8e2f32549cd0315262a545298a7115362a848538383031e2792549ca7d148a35cc6818a6b152635fc0c789de9aff2a645268c150d71340e6818a7113922a6cad38aa09a07361c6818a6f14a235fc4e34d039ae6340c5214d739ae629926c3ca6b149a270c6bfc385220935ce35f85bd070a3282681d5a71369335655094a114790b9e17394448dbb3dc436e894f0baa4d741bd815b10660e7c3568cd51a05256694889590fc92d7e9948b5e8d5b4d745e086171ae506be3f381af0d5935e618987c923aa4b2c3588cb895bf1f4c9d693c715bd35ce3888cf69ae31f249f487670ce209dc0ae839f1066155a6aed44d055d304e18a8c12997b02ec948866d0be20dbc418839702ba53141e194d92742488410094972dd6578c4d2495981761c3467e9291074a057441987550eba) (ReplayFast.packedGroup 6 0x134c53a85db17e245942fd8499094a128429f894510ae5a9c37e87ab0e963ccc41d912a928b2a245318fbd14e11ee653c8a3314420d6c2d9815d06fe26041d28c8d12ea29d42ed87b905fa2ccc29f91608f7329d42ed87930d260dfc1ad85b3074e46acad4897d0d6a23dc29f854711da209c2fe82651cfa1284532926714ad15162ee837f06b616cc8d595a90a8a4b1431788ef0d4e4214b53874f0f7225124c0c30506b60e9cad488ef210a29fc6958bd704c925ee3ec87d327ba237a4b2c7c923aa207c38687111e1525667cd936d18ed24f691086172189248e0f48ec0859304bc164817a91f709c40e09311025e0b2247cca4b290a05a246fc49122620f34961484d9116213246cc33525e5232e126950890e721cc46581e703e23842465cfd503ca3942445c88b167e0922445c413083e10847164873a00a387c0f48fba90bf3904b2c840d1c692136b668e3e908f00ec1eb484380ca052a36ac5970b3e32ec5a14329acae0ca2356c6ad06ea02ec36a871112b11f96371935d29464e3c199871110be199c3a547b1a7820ccca4c849123f221823d1c31304ee59ec34e95150cce2eda3cbc36326fd1e16009800b2cd91ce639c91a70dae1ba43c293df19ed1d0e3cd955e8e734d3c8d3938f0f2e1c6467b4615834a1852381c8d923911b7636b86e927591b662c7818a837b0dec2ea936703791b5667a88468d5b4d7435691d70fb22b7a0e2c3852c15070e0e181c510e51b4629c84950d52437235cd3df27251a0e4558a0a8b7f26ac09789b28b7b1eec51d451986ce0d944d644b38bc229d2251c36106ce26c224ec3850d064cca188c31111f110f63d88a3688674d544c08a7a847f1dac25f9364813f218c430925d0cda50b43f2851927a5026e1ba8c88801f003c04d8263013d038e51987bb14e9027e04d8a77001e0984532823f0326038c04f81911395027e07183a7013e10f46dd86b5074e07dc219893c813f24f45bd836303ee027c3648d02887b06444e640e393e6179421e8dbb0d6a282c1c885e514be038a21ecb87292a22b445088cd21d63a044e340e383ee031ca4a88ad1162233444588d70422038c0f0823888670d8c04f423f893a064c21e843314be0e644dd823f199a22944678a0b1d0227ca219c9ff142e272455083630d9210ca24ec3a70322064c49e89cb139a10f41b181f713c61b2404f423f93fa08fc6b1443d909636ec4ff8a1713921ad41b1843383ee027a11fcaa1142a27f4063823e884f27143d789be82172a743d78a8e8137003c04d825f02150c2e182830b14310f8e18289b28217042c53243b391be23bc1c08d808217042c52242bd8ee6248a120c3671929042e53b800f0136042c1c28241057a27348828d86857b042c12089d9031e109a120d33d07c610ca085c241267a0af41d98a17142a273463c818f06b6280c4d7837f02150ece15e8241267a0ecc4ec835b031e29fc1c08c79137628cc085c10b060a4a1a15eca0b02f2090406382bd0966035403c8a5714fe01bc2f48c7905d228cc0e08dd8857b05e40ca8241018e05e42e480d5057a29fc2f48c7905d228cc0e08ed687c74cf460a8a7c857b127453f92b314ad090699e83e3070a090415e8a93139a16fc6c342bda67a090421e8e79057910f621e933d048216f449588ef210a0e14b3a876320f622f49998a75084e063c4e7921b13b510f699e83b304830904219c6b91429090660a8a9d018e0c4412043e3a67a0f8c21e8a13139a063c5f18433135d10f699e83e30766109c2de83811cf241ec45e892b11ea222c0c789e5139e276c2f4807b27c210f44ea43e387060f8c50b8a1514262a4c2f485bd12a222345f191051402283447a89af00f64f844458a07087b02449d843e382f229f453d819506b633142f18a750b7a0e0c9a28763117a41ec510921b14e50ece64289e287530c1451e40e9a75a347a04dca77001e03a45328a4501360ea44fe8c43087a27fa1d4c09b12e229f204dc9f30136171c1f184a30da2297c05b878d075226c450e90eb076639ea368c56f09663e8a1d4c3850f1a171c1d486b5108a4be40d18e8689471e347b886b5013a0e141d48a2087c7026c3c68c43145602741f189c90daa22944678d9487c702743c68c431456063c7b889e50d6a0e0c1d4409b9886026c1f189ff13fa10f61c284a3046a1ae46b943e38136310c1f183852a9623c4848935f14f90f8e4b88aa08137310c1f1809b13fe0e1421e84a3a20a26b221ecf710da2179c2e38d970e8e182c6ab856318c22d444f7409b87c6171c21e809b1a460e1441884a313c227140ae8d4112ca0c141ba8a3b21ba306c91c93628947297c05b8831032a323c1d083111d260c8c192936304ee0dd4923409b87c63dc436885e70b8e365c3a3860b1aae158c63080790bce171c305856301350f8e6218a7507c627fc4fd8385266626a4237c88117c50f8e53a843d08de0e1425183e288df29d421e8385031e11bc4f084a3aa9a4cca237ca751ee21ad421e873b08dd0ea6525830b119a0ea2237c3852942552c47788f121124214466959128324ccc6998127017a28ec3d5809d149642ec5fe8a26887b310c53f40e994ee003c5328a0b148a10f423784a301d227fc60a8d7288df109c0c789f3087a276404e8a7d1ee21ad470088cb211250ec53f443d94ca11bc21e8a0512e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264e2a08a7292ff270c9dd89f892b72afc4abd3bb1635229e1d280bb1b6217c43be93830f8a45b418c818d06d23234599870d0ffe56b43c981d92d3615c4b4c88df2d76125c84d4869874a057405d9291285a19b410093f68ef71524527410b821629123abcbbb177e41d458642d38a920b4a383c99514c918be317810b0e0d1d460c092f68e0f29140c689ba8e0b15044de45878b0e2972365c5a72a7518ce6958a2c8c5f042c31780050b6a299442e8a7f14ea12841c789930c664ee467789f30f5e52b453d46338c66001453a838f0bba1b2c29f85490a8e1c143ab93bd2772227c250908514da295442a831916951c164bf8b9713e2098c52146cb8e4a0e3c2ee85b5266a5b4c2fd93bb0e0a1c1c3da893711421b2c4ea85dd0b6a17ec49b88a12776544c4ad46cb93fa544c4f84633871e177400285b5175629ac545863309424ee467789f90f761ebc51c8b37152d18ce56b8a6a8c5f16d408589a914fe177431786e32dc61ee4ac78bbd2c464eecb698b0d0f5e2f5a317ca7f08ca18bc3bd8bd713e607dc1b1853f071e177441587250b6a4ef404c93b9114e227c45284a5178e421446788551a9e08343d5865b0ea21c14319886912ae1b2c70787ef148a29ec52b831917011dee29f85470a8229f45398a57095e0b72317c38f0e4a16d499a96d30e0a1c1c3bd8bd70bba16d42fd8937212222840b193bb0c5e0d9c41f874f12b51dee2da838f266a1c1c38296d30f5e1ed43dd85dd0b6a17ec49b872527761dec4ad89d584c62efa4adc5dd0b6a17ec49b9091266a0d9c5b1895b107d1dee45081630c5e1dec5868b0706d2304a4d4c5b514fe264e66d8ba714f121d625488752779260691a8a9a92ff294413189fc92f71504544496794ea176cb3993ba92ab14fc843494f92f64a4248bd2f7022203dc93a48f78a9226fa472d0eb13ed1dd62e887748fe329f44468a728f370bbc55047758f36563c260848721c917de2fb87308d5b07fc95a45878ada3ef2183cbaf14f1042e505810b14410b4e3d78cf284d312a4560410b84d2042c16983a7060e09aa237c5f5128e10ce2b993ed20a10c1e5eb85db00461ab4b4a8a7317e224d4183908508662a7a183c46f128109a6169810b2dbe0e04134877502160b4cb6f8587060e336ca9789f3174217fa3bac10b05a65b7c2c383070d5a1dd42d78a728eeb27cc5b488f711da54bc6858a7e860f0dd43cd958f25ca46949f095390d6a29d40488eb719c25a7c18389ea8b0f161c58f8b6911ee23b43ba85af18151dd6a978bcf1a1630643568c1e8b0f563c9f086b501223adc58f4269800a29d42ed87750b0e2fdc00283a714ea15242ed94fd22c224d41ab9085266627fc35682688b0f563c8d293e10d6a024475b89f10b0e27aa3bac9fb14da0d5c2d887748ef72c7c9348ac28c5f2c849de8ac482170b4cb6f810b17ae176c011838114fa16cc1ad9165180e458425086810a924fb40ac941d17f5161e25096d882170e040858a750bb629f42d9835b22ca360c6a491610932128435a87630a7e15249f6815928a62fea085c10b06e60e041d3815d0bea00142f785d314fa20a42d9835b1256360c6a488ef11e223dc35a8763119a23b4317952f1aa617fc2c384990fe222f4607877b16351fc62e9837302ba307c58f877b90660e940fb88e504de0d44a248493012205b48f4462f89824a049f0957709aa576a085c3810c5e2f5c011810b2576245a085cc39129e2a740858be48c5f0e043f88a750c5e1dec48b462f9872253c537862f13f9253e8b283ad2a351dee1c091a50ef616cc1ad892b22ca2bfc47884990a7e05648488fbc8fe300143f88917aa5e2bfc53e47f18bde0e041d3815d0bea130494091a527c255dc26a95db0ec635243bdcc1d173e2b6c590462f894245222d6c1f7178d134e56893bd16590f0e1c285b315fe231c2a084a106b6176c1d793451b0623bc842862f0756215c3da877a85a70b4c5054379874a0f0a169c2d3129e0de41d283c314410de64a782d306f2134c2d68a2b175625542d786b522b2288a2d6ca7f175625542d686b521bd0b4e4a784d3074e17d43f882d3122e28aa169c78f12ce0b4c42ec5db14e90b4e1ba83a712fe1ad4ac7885d1f322ae45d582d314e125fe1c0895513fe0d5c0fb8eb7178e301c04889c90b5e4f8454449678f1e0dd4002897510ba1ad44aa8a7e929f134c39284a9129e28545008729142e259c4f38bd71ae225fc8b249678e52285c2d996e920ea3e341bf85db05fa280c96f8a74929f0e04254894f17ae459453e494f93e62da44789091024629f248bc4a90bba2eac4b391910b5e1ad41a9835722b22c0a269c4d3122e28945088a9907021ee45358005094216c48828a751386176c092916315360d5c5ae89f90f762cdc51c491794fa26045008381122e001450f8a750b62128488285db22c626c41ab894f13d1245e658895d13d2245c4d84981874e25162fa94b1033d20ee2da8f888f7317448ff44d38f720d6c2d9883b144a2844269892b070229d48b288f111ee176c24c84a1094a4244476916114d629745f8853f1f7a2a0a41dd4c51076280450b84d314ea25148618940928b17742d991531a1617f45f88a090a7e151c24c8a0d140e469416e89ae90770e0449588ef11e223dc842909111da28846c186b5298a0e741ad85b3062a) (ReplayFast.packedGroup 6 0x32bc66a90890b6624d436dccdb0bf914464ef89e3117e2792184c3190bea0e643b380d529a2065c4558caf211224d45f88a730f2a4f8408b82b902a633b4288423fa7c2045ca3f41af910a05fc5058089114e06bc11f85050bea1f9c184832b126a2b7c36d8ad711132a4c4aa46db987253f436d8a6c861327844f1830913c91f9e18982770bea251c2b993ed2006065c1318f011ee224b43a28c410dab41940f68fa0847f2c1c195893517e22c34568823f0fce2bfa11fc9c9298e270a0d7c885114e05fc28280890bea06bc13180d50daa22220d7c8a7110a05fc5058089035e08fa578c5fb29fa1a046ad8a6c8aaf126c535423f862609dc1b48aff126e08fc2ab89e31a5e26aa11fc31306d2056c11f8bed12a52b662fd85ff0b662c522abc935065742249b0423f95be24d4844936113c2278c11f89db13ae335c19541af8bea155c0d78196914f0224505817f114e17d456c893513222bc40cb48999132276a578c5050bb62c0c56f8af109322c5c66a85b30bf653f4a8d81590a7e16cc95d947906ca3ef258bc9e11a22278a56cd089210a32bc56c89e4960714144a38b02962b12a454c4b0d8bb614142da8d010bfa12a43404b0793be27844f284a90a925b6ca6048a7910a0e640bf85051416022445380d529a222ac6579089126a29f42d994fd14f52c0e06a85f5111315cc9f68888914f17d44a393ed114e065a4aacaf10932176c28294fd0bf62a744aa89c4811b023454e4aff99b62bc62ed93230bfa16cc54e4adf97e2176c28293ed0bf616cc543423f8bb6277c4f089e3095215242d990750bfe272c49b92bb28a2247c11f89da9353597c15c46dd862609dc1c9836910c22e4c9f7859f17de1b723b3c369106626a43b34adb8f2a0c649f0811723720ae413d8eab2882185c3f4881e95af4aec36a46dd8566006ca4395648dab0c4c13b9567032d155e1cc883306d2174436a93850aae1b745b94ab78b620b4a4eaca31294229c244cca3529422a221a7ca831ab6299a0bfca7502fe2b02183c30714fd05fe4428a0b011205fc0448a0b069e0014b7188990b6629f244cc5df292a22b484880052dc6008c2fa88832c76129429f8ab7098255dc93a8bdb24062c421a7c08914160014b718b3901aa008c2fa80c7113258ec18c853f1dc6328c59981970ba64eac4ea94b903723b6c0ef8ed282ff0d3c2fa819702fe54fc59c8cdb110505fe06a80050bea05fc08b9577014612ec0638ef0869f17d40cb92e5000a1ee41a788990b5e2b4660494c7181d2266a97963a854355dc150955e869f00142fa81971132174ca0585ed1b620e64419834f0982449c9f0811708fa027c879434f800a17b46df8db102ff05fc2d9838d069e2bc4a9793a682ff0e342ef80c702fe422449a8c0d1abe2a72567c68d0e7e1d14564cf7b0c452b160d381d728ba561a561d3dd0c012b0604489d8915722ac81989d0956f045c0cb4a938b6616d44e34a378b5e26f2511d50b0f8e4b34627870d0a62188c349881c941b12a444148f791ee2b3a503c5b50b5e2b22493c58f124d24361e3807e8ecf24349b587671af2167c1714a0586b616cc2a091ce817f16cc2ef8c3b0722055c4148541097e2d8c67993a711d21b1c35d87b50f6e02fc47349d586320da41c98277163a1f3c36584d51726146c17949a9a2de325a453c5d5114d22660ad88330aae22624a7cc311135229e70a857301aa22263418ef8910b0224656421f86ea528a10ec21f043a12423afc4b908dd02260448a0a8baf16d42eb42838ebe0a0a1dfc83302ba4fe41009232861315243d783be84d317d413485db061121d62b38b3090d312945b240898112288202cc05903ad1d669e884868c5f24dc5f845d7895222221e8d4592ac90b5e34a946884f32ad44f84259999a326c04894b6840f081c4fe89c710ea2a62103c08d021606843b588851c1e33820d0c9f5246a2a0a085c9ad0c4e270a046ca9713f648d44e240898c5e042c044802304f20da41318868811306340d0800504f20da42f883a51066057405d92910cda4e0c9fb834501121ac46618709275a081ca168313028259ecaa3800d011a566445387ff07a2114c4d441a18be236fc0c682791066057405d92910342155ca168cdb0d5e55e48938a7d14f626ec4428a728343063416b8259076e56b44f981a113750b5e05d870d06d220cc0ae827706262d14044891d040e1ffc384894f05ad06860fb8363277a026445288cf041a06840eb455799721ac45a2426999c24eec13442d7801a566213cc5f1074a20cc0ae85f51b62063418c936b0efa09643e280bb05ae339c13c82630aae50b435789d50972335c2eb879503b22acc7fe8e4704461d624eac0bb0be21df413c8263285a1abc30c87c5074a05744198557068a063416b86fd26d609646d88b35114e336c2fa8ce714ea0c644ea95dd1d562aca4eacacb0bb617f449d887d14f21ccc33d81a6914f4a6ca0f42798bea36c42f8877d01760b5c6738a750bb606344538b1704f212e466b8994930f261c5354995816e3a742fe96f514be24dc4dc89f1218e29ba2ebc5d7068d09e60c683a51b6217c43be938306320da42fa8c8d16661ffcad6879303b209e42b6899513535a044c78a56932b15b489184ef1add09e62b8845324520ad46b78279232d229e2fa85f10efa02ec16b88a704cd)) (q (ReplayFast.packedGroup 6 0x3d6402784d3099e4bdca31801902323c6c075810711261c7c0e582bf2412523a046c285035e000c06680a1011a4f843a8933a811b02842fa808d033e251c14281af0006094c05d82450496033406580430a0a0e840bc815d046a0da412e87991b4241a47e980d9168a59141db865f1eb61f8c08c804f05863c740e591e1241d02362fa819f050a06bc1d0815d000609141b4943d04ba02844a382530176092c021850503020edc97b889b28c61f8c0d9820719b60234a4791ad20c1081e28287e30bea15dc24c8447085e0c9c33c86b51591028614281af0006091406680cb008614141d085f50ae64fb46d080a12756591a050c003008614140c485f50ae64fb46d08285035e09141d0815d033e0da412e8351040e336c2e8915515de11ba001c0430142000c15883098a9229ea001c0a10bea12e402185050bea15dc1fe80a109e20c2466b91a5022e4f840c68163099e0a1478d8003112e240c267826d0646088c15c8f9b09da31cc810430981420c24278454d834e3b4419c430999ae010c2fa89471872176c14281af033e097418444f18142010c28284d38bea15cc9f682b18bea335c55640a18086141414281af074205742fa80a101764a44123871927ee0dcc1b4819e8143010c2828285035e134c0c6837302c611941d0815d0bea09b410481fd19624aec05794510ae64fb41578da11df23a8c7d08233254a061c03e80210dda47b480180a1056241aa269c043050a06bc1d0815d0bea13c40c5859b0b3a134c0cf84f384ee0da4887889a89a70a140d785f5033e09741db84f3128e1e64269852b81220a8666d82a10bfd134e2fa95dd0d6a0c9c24c917101450c9e3cc85ff126a24dc842909109a616cc4208c9b064e0d9455393331551134e3cc85ff127621f449b88a1126a42142698d2b153a4cc45d244f38a0a1f8c2fa857327da1d0c66d900324ee41447e984f303ce4192278c52b0a9a050413b894700860a140d783a102ba17d40cf836904ba0edc3d1879918221e1caa4922b055e2d1415a84f11b411e1e0ae8277117e04ec08c8cff0036443c0d3454d8086141494b94091f2614ac4a38285035e17d40cf825d01621e643c3854c8f331524046454d8a9a3be23c3c0430a0a17d40cf8369050a06bc12e852b076e5a640a780632a8a3e4ca0480b1252e251c2bb8955088e069a295c0430a0a057414281af0bea15cc9f687870282368485082771df217d40cf926b06d23044acc8e4f0ef214aa3c3c0430a0a4fb42fa8573050a06bc3bad4091f263be40cf929704ba393c058852a8ebf12ec05190508e8714142fa857327da19867ad90410a2641b2307ca9d152e2ad4536455b82ba4a1226bccd70ebd0c2625c899485430a84085c10b138d0a8649b88a1126a42142da93a5199a2c246958b2c84ab4eac0cf413d97e2340455f40d986d259145a28f9280870a140d7889904c2010a03bc8a1277a34bc4fe404397fe29d45eb8899050a06bc0c680770542010c06580cd0ab6135c051807901b2094c9bc40d9850a06bc06580cd09ae1a8c2e585f520aa060497b946302320c241e790e50a7e2c943b180d90d0e2972021c2a10bde119444c8369050a06bc1d0815d0bea54b412a813d09aa01e435180a3224e391c82a8ef108be010c9a3801906120f3c6a2852303ba4084830903b0c560f0433092e884ab226403b818d04a9156e0c68206854301dc44c818d17ae0a140d785f50542032c06684bb040e135e2af95770612183a150c07711320da40c68285035e17d412a84bb027b13041d0952d027a050c2f7815d0abe0a84aaf830914b648643c486231e2e156a12acbd7040f54bc103410988be4d1a03bc89906d217bc5eb815d050a06bc2e8825500ee032c066874310924e143cc87870dae188c0c0810909ae2bdc1f58457167625b2084c89917ae095403b8285035e17441b4884903021e649c286d70f0e188c0ae85ef019603343a1818d0bea15e41f58cdb021211042268f8b2a2a14f42d0848f238a2dbc7cd410980ee0edc14281af0ba20da4424883107420574125824506a20a7c0844743906222d43ba460f8222005a03bc5d1259220c41b48285035e0e842fa894710924e143cc86d7178201dc3a184d78146135c8284077850a06bc1d0952d02860da40c683eb00ee50843079515076e096c1a28c111292566203bc285035e05741d0952d0286146c23f847b076e2b6c226807695b7114c7318cdb15af3e6c7fe81ed20a91d0ea9685d1106217bc0ae851b0af2117c3ba8119268d095614281af113220c412a92c90bea126425d87432a5e2b4625a85fe93a3092c0d344b5896a24d24aac3c7117e45c4248845d017255c437989a10c2e18ec08c81112d3604eca6a4949879635fa45fc2032569226614281af0bea29d40028885837e067a288d4e913890c26260958a837f0e8496793ab28c655f49a341af910a05fc5058089035e0c2428885f5037e065a195c61b0c2e1fa20dfc505037e34dc1318ada837f17d4611831911320e4c13189d9065624d45f88a89150e27d41b281be913322645f889352112421465789d11a562792288c089141605fc4428511035d22ae2a08a66914f176c538897b129227fa3f3d3111471144618485db0bea308c28887e70656227c49a8bf115a24e3469b80fd152617f458a950f141a270a3f3c5110bb6) (q (ReplayFast.packedGroup 6 0x24d449b8941210a233444080a5011a0d5c1d883af2a820ea436487e082a35b440cf4133a0a23d64284903a819b102c81e4007850a06bc003825f000609843dc8cfd0bea033417e8315026601e4ad08699095e0c840df93ab14ea53544b692a900e206b40c4895f0236016c0a8906503c63f4a0a8c599095e1a6440c881308865184572873b0cf24f72099c003019a0c5417e8285035e001c13087b919fa05742fa815109aa04cc1b981bf14ea15c40c48e4f038a4194346874907e607461f48a56838b07a40f78fd31f420a5c88741518006033414281af000e097c13083a102ba17d434c84af02a2067c1b985d3275606b45c4824b049a49dc121957d0e96114ca1e93dd0916074468a41ad874205741519377240905461308884819b0a140d7800704be000c1308cfd0742592c0df93ab02a20334abe81c500f24aa434c81ad0f2606e40eb41c5850a06bc001800704c2097cb2593ab019a55f40a881bf06e633f41d0815d0bea071426a8571166606e419c8243287a591456781d126e9071614281af0006001c130825f2c964eac066957d02a206fc1b98cfd0742057434c84af035a1e4c3c1870f0e964f740d38f8504860744b2241ad86e6207cb34832b0372517ca32827b0e1e54643f441898bea2924b39897b0a820d6c0e28a3482fb16449a04133850a06bc00382612c95001e0038285035e02ec38c83a10006452ca6288330266063413682470d4904ce0019291050a06bc1d0914b01764f7c02487930be217d40cf831903b209340d34007850a06bc2fa815d0742000c003813302a309dc1d0815d06e632d490c8ec482670c5413b8e77033e0da490c8ec502820ad400d84f28043205415c400788ca000c14281af0742057400383190266058c9d5826d041207f40579451021a0ab414c94631a0a32946488dc300fa008431b8c2b035904ce00180070632592a003c003050a06bc1d0815d000e0dcc0c693ab02a207f40579451287a0abc08691c728c608bc09981d10216075a0a8c0070287063413640cd86e6032c066947707a1001e14281af0bea2ca4003413d868a0cdcacb400780061ee414281af074217d40cf8151027a06240c0824b048a050c0ec8007104205f42b8844719b61892003cacb0f56336c0038cef071628ca0d0cfd303ca393a0bec5f51042159c25d80a30c49050e0018285035e0e840ae8793101220540a1853914ea0064330414386d22eb47428351053e2aca09ec1510bea067c1b480030f720a140d783a10286062ca96858f14ea006409e8935126e42140be81a103e20d1412d810b03b6002cace8ed1057107c6b3d945e8343199439b93011ede1c6c4108447088218020bed09100322b2c3b18809102a41b48018f5b014a0b14b658a3c828705442fa819f06d2000c14281af0742050c0be8141068a096c085806303b505f60a880030f721cdc37e9301217e06847c9856710421eac0be41a1a2e6243a0becacb2ab60f2c2488499000e1774b5488508287054414281af0bea067c1b480030f7220540be814314ea00643ba41438742050c0d0825b0216076a0d0c81510121e0c3c98345040a32acacc87792ae219a492882df19b905f600187830f260a140d783a106d21ee40ae824d0cca1cdc0be930128860a7c55992d1089611142484151850a06bc0a880cd0496075c73189d082a30a140d783a10bea067c1b4800302a2062ca96858f0b3617640d0881f1ede0caca2f820704f652ea0d0c0030f7229d45658285035e0e843b187930f0607c410382430342188c3f48f7b104a1ad429f85fb126a24dc8429091014a45fc4b389c6834329d42fa861d0cea55c40d04207850a06bc12d8345158907c653a85f5218a52a40d0c8250a7e15c4295945a82a317d40cf836900060a140d783a102a2209c40f852522023e4cacc834504f652a412d4151850a06bc1d085f5033e0da4001815d03424404121882502a23e4c07a959882a31e4c2fa81510ace0a7c25d80a315ad06860d380571cc6075a0a8d21906a221d426a4141ab2e5662098d0851a5628d2085c691260219ac12d4103ad1e151ca0840c986fe28fa052c9eb1a5627fa046c63314a501de2a0854714b1010e03b810a803314142a09673034226f2003caa113fe26044e44003850a06bc0018cfd008614142fa826104be067c00393e1234a1f8c191801902a206cc8078e5f2a5241843a481f120e5006612f85f504c2067c1b991a506465a642828cfd0fc659749f083a12756518c02580190aee05640d9906c8033097c1b996992756518c1d084af078e0064572818a809702949d5825f28564f7439d808c80330f1c257825f06e65a648d28185252e5514050873f08a5001e2fa8285035e000c130819f06e633f4021850502f2057411a857327da368410382bf04ee306c8878203048a091c7e98ef920d2012c32f81cb1182230c4628895110e227400c8f5b000e04c200cc16302f20a140a0813b28ee006478e8103000f001c06442078a0a1f8c0d9820685874a8c038805b0e850ac63838a7c840f17d42b993ed20d906ce8d785bd153d013e13b83732ae6013a083cc4d14d903668d2819e81430e841b993ab2ace2fb4b4c946312be03d412d408d82da3c045fa951928b1013ea3b95648007010c2828285035e08d42fa800304a6092c04684b919ae41747e7865f0302) (ReplayFast.packedGroup 6 0xa140d785f5033a065ca058369072a4f8408b93ab076e55245f6834904ee09ec035804b0146153403c896d078e032412d8ec7089a1c640eb93f728560282051c24d1dc901ae00c894700060364035853f0bea000c0ce83b70032065c08b85cb098255dcb2d84bb01461a8c56b40d98bea000c0cb801927c2045c0ce8369076e552413b894701b229d425a8afe81b355dc0518ad081930f1caba84ff0b32130c3ce86b881432b94430406b95f229d4a3c86810a9241d454e404b8b9613042f6857f2bb611743ce878919664f7c6004019aa5e17d4001819727560a140d7819d06d2502c0258833003201ac2b980a10f4613cc36e92a305ce43c41e48454814317d4001819d076e15cc8018a75050a06bc1b483a301425b84a1c94f103721b52050c5f50ae6502c1d18247049a1c64a1e8c6305860682035c285035e17d4001819d076e012c1d19619049a01ac8018fd303be079ca238fa080d70a140d785f50006067402583a32c3209340cb93ab076e153403585ed0032028476381d71906024466d87fa8143540c22384412af618ec937404b800617d40ce8285035e0e541b480030bea012c13b8313032e3c042e993ab02ee043405082f125461532050c24b039a4fca025d52f19b62b4200cc5f50af21d7a003c2771836006c15a40038006006414281af000e012c5eb85db04be335c12e85f501420bf40cf85cf27c208acb558c390bfa250444083b114890286001800700321e5411f8019050a06bc12e964a80970a140d7801904ba001c2fa92d68033001c00187eb050a06bc00c872519fa09844a3804b000a30e4050831514ea04f4a9481be8143012c003800300320a140d782610f2a17d40cf93e1234a5a1c14281af0032012c0028007000609843ca83a12c96173c9f081171d9a046415c404b800e006414281af04c217d412a80f50bea0a140d78003000e006402585cb04c21e541d080a10316067c940859927c2341c280848b0906204c40d83cd0e96597438740a180320a140d78003000e17d41d0879504c2012c18a82550212028448b814f00c6032473f83cd2c96045c683964d09861c3c12d40c9a50213fa050c003000e00642fa8285035e0e843ca826100960c5412a81092812204cb2e80a11cfe0f34277964d0e1e096c0318150814317d414281af0006001c00c804b10361e54130831504aa0424951943325ba29d467e81130b96251c0cf81dd022e1404262814f00c62e240d68499019216cc530404b84c203643ca80a104c209540849463009502862e584c50222245c0a085008097172c13087950742012c0c592810b3226a2025c3a10f2a098412a9409009639fc0a09465122e005c03194ed04b5012e1d085cb02ba067c1b993e1022e2fb4a1e81850a02012c05085a10e82123208cce7f0231050673f84ef057100feb47803f0c2614ec28e4119ab061402089c5dd0fed03262fe8935210a06fc052401980320324085c00519ae30e453a85db031103260a180c881eb1d44a3140c98bea067c0018007050a06bc2fa836906325a64089946301921c24465941f0a99032614281af0006001c2fa8319022604243ca83692d32032400c811904f6042c07a8619079a0caca2b962d16ae4e8a07ac34528c60e8407a95dd0de6431430e825b0fd2207c410856d026d042e53a85cb01225aec0a782a112be14fc2cc890d09f103d61a294630742166c22e895f0c4603d4085825b1ede207a08cd45f03e20caca2b41098f2a0e840ae85ef0ac24e4448b84d528c6042489341138f2a0f3c49981192ab615b425d89a081930da41d0815d04ee55cc15b82b52b2e357200cc00700060dd45bb4007800e001442e80030fd60a140d7952900321c9467e826104be07141038a75187204f48a48a448033001ca948019000a2174001815d050a06bc2fa84b9028239dc12e8bd703b230e42fe893512762504842887d1102592c064811305fa02ec1d886fd1486293458c8a5082270e840ae8371287a08144199493194217c473b811328c6257ca0480f504b6214c38b88d108c605bc1a342058f260812064c08d07620ea41ad88c701920eba0ecc285035e000c12e815d1cee0824003800510ba1fac41c83790f1e07641da8f99285608ac7cd8a73125a16bc2a08c6f097e03f449a89371282138c842891f110218dc04684e107620a1c45d89790eee1d3cb538305147d076655c85fd126a25048428881011a0ec41f183592d5e5a8c0644141800e17d425c9529000a21740018141187206262fe893721220ac20a0d4b1009f02dc552847480330a140d781fd000e001442e80032a52006467e81d903120c540274019850a06bc12281fd000e001400183a104da0c640a08c3914ea17f449b818d050a06bc0fe8337068a006402141418f1e0502103c20713fd090e4f88a6f126226e20a0c337068a54f47cc959b02821b62103ca7121aa2a82102d3df017507660028285035e098453a87250fd6071461c81bf0279071614281af04c225120dfc5db0bfa25044408935210a023467c9149147d0626003800500060a140d7826114ea33f439287eb0ec61e3c0c4825f027906260028a750bb630e42fe893721225b2c550914914a104f64fe89ed078627fa027c13d000e001414281af04c229d42ed8cfd074205742fa8345066e0d340fe8203033e36dc0278c390bfa)))) (q (q (ReplayFast.packedGroup 6 0x238c44888d703ea08f405e89a4833357749d1856d2e19052e05d92910be2057441993f90d622694af08198818328f450a89c7018227f2076ccaf018e0e3438140c580ae052a060c38704e20d7c0aa93bd013207dc44f88a50b6e2354467858b105a20bc8e4823b041a02f406080c503921c240d4812701d912d60638b46893f27cc5198b5f08dd126e3a38741124e4e121f4c0d50d06280c180812f076e3ac2072c0a314ea0b7c34180e513ce28244e68a03013a0e2443f40e587d2039224ad1d5062e1cfc4b243e9887a28ca15fc399057e36c48ea936b062e1f2438687410e761cfc2cc8dc1104a0fa4a4c85710a5e51ec96896532d35123653a82df18061a0c07289930f0103964f189d701ca272a237c30126550cf60808a72858b4e6419e82c506661f1c62786d1092a1e2c424446784e20c04866443d860210f222dcac10897068c4e5443d871a23ea164c1c1059105ae28285f514921f442ed8a43136a294c50d8a47043605ac0aa882b097e227c45188a111d6248449b84670bf10af625f82bc885f4e0c94843e99e663ebc3d393dd0c922b921f1c30d076102062d988290bb602021e8cd67152d0f0e53d8d6714f90ef651583b59542359c54f413d94f604f451943a9944a1ca4514438b8e5228e21bcca47048a29421bac3552785080e50789bf15162a0410189f682d7291c4da816b13d90d3e4e38b7f13890d362a489c4821b150408643478d262b3a164c38905910ca600289dc864f00145454321a45a0ca2156cbe705590c660028a68860b14fc44542e78036521a16fd529001d0b5e5fb800e858b1f045f542c39872003a15fc61717f106be14281ae82ff0a140bf428381f20a0a15bc0a70d590ac62dc88bc855b0d1486b42a389424edca8942a1893217f449b82599142424412c824085171a1c0d18fa885130a2c14484e2853f0dbc7ef95c722aa1b5c3488874852324ec49c887d10f61ccca7c8800850f1b0c24f85f684f7190c3d042798bbe41d44418fb8842b0d740d18214847f177411f42578bb616c46ad94fd15f5095658090ab163509163de8bf084871dccb3a423f870a25f210ac301052107ae25081ea840b268c4568937040a17ea103d089210a081695f9590840705aca42879683e356cc05d41eba31a17f20eec4a91b510766339927a838b000c5828d46837f185c16b41adab56228449b854f0b0249820d0cd2b210234a20ccd25d04ad062665586b2830b00dca4c416f86ca424a0a8c76328a502065b186c70101053e2d486ca827b152409e414391ce23aa0a0c5ff0bf612a4503413d871204bc28a857d0429048e0918b8d1c49048e091933f1f01048e0f58b831f510466276814082234fc43a5410d8b5e2fc425f928c82072a3421e8a90800f09740ce4003800617d40ce8007050a09740d740f5978a290a06cca6f13fa43ac4e340bf92f62a42003c007050a06bc13080f48103055c2fd893521120e4499a8cf328325644353865b0f6a143c48988e90102116a021c5f5262500661cd81cd0551001e00180190086001c06c810d020602fc53589df149a27e424d83bd140a26444e18a83211234dc3f340bf8006010c00380d9020604342ed8c39017e1d5c1c1835b2dd209e2081c10d0bb630e454c89e313fa294453783570706127c8b140d98086001c00180d914d6277c4fc8a990bbe335c86a40d98086001c0028019000617d408685db017e040c06c8767029a335c25c813d1eb1036600c8043000e000c08685db017e040c06c8c39023234dc66b813d09ba044208cc0190086001c001810d0bb602fc0818285035e0e5418c88a72942044413b92ef126a2fc41a741118bb6275469f89ea8207176c14281af072a17d45378119277d02fe4eb89e31a7e272a003c0f5020603640218019022229d409185b3000e27e405f8a831a6e4a2451c8a5d025e129426e40bf86ca17d45f880bf126a2a6c84487670fcd001e00c804301b2040c088812314ea4eac0a18285035e0e5418c85df06e6056c00185f504ee1d9c90c8ec5056e001c9f782030f5659a48df812723b641d44ff41438b66177c09e8cdb10de13744f5413d8bbe04bc83a89ea824729d414281af072a177c2fa8119126a2b64b3985472512298208cc31921124c4451e82770ece4bbc55041118206177c0218019050a06bc11a8db1022227e454c8a9b19b63ee2088ca7d0b66177c66d85fd126e424409189f28207000c4ec40d98bea000c0cb40a1800a27545344043800600642fa8c228033000c00c80d9187204342ed8109126e250484888810222010c3ab85570fea27f45d989f08087006406c8c39000604340848937212224d484481112622046413b8285035e0e6c2ed831325de010c5a682068087006406c8c39000604340848937212224d4844811126220464189804306e6056c13b8925000a0a140d785f512a6080c5f687a3014215cc76f87ab106a51dc8df812726120194675845502062962021c0030bea066406c80191872000c0868109126e424408889351142261c1218c4d0a924224988811904ee0da41898042823328c44f5935f1479044629089d6821b00144ee8a69151627dc6a18a8e8213176c0028af081eb000c65640d9803200142fa84d68193001453488e5137d028e2ed8914814309dc1b48b8480d72fbcab2404b8c021c6a00cc0190006) (q (ReplayFast.packedGroup 6 0x3b4419816f0b9e052c53a87c7000a13048938d130ac244649e992d90a65052e0b780c101b2008c0b485b301da04941aa85f50bb605d44fc897114d606a450881f119b645942fe837f126e28e484887c9017633c442093df0d6a0f340a541a993f225c453585db0b6624ac1c081c511e245942a390910932161a0bac16f0182036401181690b660d5407684a912ee41d460393c313e20dfc4f3817513d505be06080d902d203b40d48a7522321bf44f98a790b6612a40b741a98bb609144fa9075150505d60f885f50f9202ec67886fd27be0f340a586b50c761cc4488896f0a7e22046d2882281b303040768125074a008c0ad828517ae176c0ba80d9191a531430d86930dc229f42d9819928a21e4495682e6833333f41aa82df0bfa25044408b4f141503660ba8d3b17ae176c06085f100460d542fa81690b6606640578cdb0bfa24dc4a09091110221045a786b52bba117c5058ca101b251ca0cccbd70b66176c8e585fd128222045f4417597ae05a41228a7282d303040928a7c829707c40cc816d12e6494c2d084bb2ccd04f6521897714a104d6450862e826726b40d689f4821b270c0d68a8281db028c060812501d904263b18806820327b49dd89b481db29ec53e9389133a22041f1802380462912060c0231959028eb2580238046013e0018a20804703042fa80a30be2008c6df81251b8a335c25c800510ba03b465e804e81db17d421940d984fa337a011c02304ba008c0808db1014621740608cdb031a2a4c2fe89372122228405d85f122da4f7c53a85f501b203b453e8519048a20fc420907513ea1d8c35a89ad079a333404881988203040412e80228203028c0c689bb14fa08f453d40a38046097405192fd1b6e3dc43218b2314ea008c38a836d02b60a1406083990bea336c08084b90dea4d6c0f992192dc208ecb07927b2c3a04cc8db8c988203008c05192fd164629d438a828501da040414281bd0182584409e89cb05162782080cf710dae36dc32180230e2a0db40ad873919ee1e941238b608147008c12e80a30182042a051c02304ba03040808db10146336c0768a7d10de27ca080c0c102120404254810d0bbe2762086c5b310de17f432589fa8203030497e85d3020229d408489e30bbe12a454e89fd0bda174c1b6828501820e640da828b0d0e1a8ca81863d2abe2ce454385fd0a9e1dbc14841099532277c54b85b30bbe4e244cd88ed0db5040697e80c1021212a4080836d050a06d408641018bb641d4080410d821227f454e854903460a2c7cd86a3088e3e82084c3d11531036655d80c12396001453a85db0bfa24dc450828501b211d407684a3156904066b389fa81db030453c402381da04040118ba9021103b6080808901d90426080808925f904060868023021217c46e292c9024a2ae45e186fd020203046d88cbd1372270c4df89bd135a176c2a08286821b008c08485f11b8a4b240928ab917861bf408080c10bea00148e589b9138627144df89bd0ae64fb42ed84bf0ede04346cd8d9f08d22442084c285018217d4076810919ae04d2084c02306de32c47ef85d122aa4bf430f87c51616035434181bd16e63b4c90f8175219d03b6060810902960c642d880ec8297008c6df85ed14e9042606085f50212472c09ac4b901aa1a0c77841098a0a008c1b780c10bea17448aa92fd1616035466d86831de21214496913d06123be2080c28500460dbc060839902024c3ca628cbd02950406011930f259217c46e2816301820404002831917ae080a080c28502c6047c1af85b50bea14149f6857302123c7449b8101114232a453340ed800a0c9c1948a0d141d008e076818d026a008c0768089050a17c41b580c1073206a40b494c50efa45b42f883be82d312a45498a750bb602242fa834f06be17f449b88a12122059c0b495ab01fa024453e8b7f230620fc30793fd150906a609a802314ea03b404482850be20dac060839910662a6441484a31ace2a5ca62877d01761bf40d4413581da06340608135057e28444d7923513cd0afe4f980ed011204d415f923513750afe00184a3018227e44e1815503ee20a40608e0f277a1db444f8a970b6e531451c413581da02240608a9913fa28544e3815503ee0d742eb8f4d277a02f42c285db113e1c2454785b7028a28f2076c0c113b2282c1c68a7d0b66336c341813481cb271c54e81ad150d03061318261000628840608003031a1a0c06a80ed1b6229d41b68399193a0afc0a694d101ca3b6c2e981b51da6116c1f481a30d7d0afe06080ed193a36c40c685f5092a0afc2468a0a81db0984060818d01da5b8c16f80d50d06126c77840ed800603b40118a7507862882076c26100062884060818d070e4de437e80ec855b0ab45a440ed941603b4237938914f511be4c89089195e2762076c9fd01da278a1c3c3c314e90ab60638af48183030497e8cfd298a02ec37e92910f56098c044849f141503062fa80c12dc6001416f92fd0be237142b993ed0ffe4142060d2fd137633f404480bb0dfa0f0c53a8bd722de29ec04480c1047b1db470789f284770ab485c420da7ba12bc24941f5aca2142c6f48f2f03d23c92073c699095e50cc1e3856d0b06113c02d933b22e2039cadb41b5a3a206d40bb41c9a74a56ac59341c18da6349ca86937283531eac1428a11138628e40e0846f02aa) (ReplayFast.packedGroup 6 0x1c53e409d814204245eb80a101da293451c94a1013904265eb80ed0bba010c01184a9021216cc2fe893504ba4214046410997ae001c0118a5119aa047206cc0ed000e1ca453e40a380060ea2050ccdb014203b400388c714f9028666d80ed0bba001c050875701462a644fc80b58b6609e404e40a381da177400380a113e641d453e40a18006010c12e8a1b014651440578bd700860e6c00380ed0bba17d40508a51149a067469d810f06c212a4a31812b2afa1ad409d94dd2bb9028e00380ed0bba000c16191cb0bfa24dc84880b5225e028a05ac0b5000e042a05ac003008602d412e8a1a816b010c00380ed0bba097409e8a4c814728a45128b13143d001e051895d0086028c0a88007074e09b2051c0ed000e001453a80a3016a000c02180d904be4e7416b82df229244bc4f440d9808629b42d884a12292097c4fd40a3870a000c47f80a305a502d68e5800701da2b8c2ee80030bfa25044408a2101030e145f04007800e013e02182611489001e53c91f3009e001c0018cad1442010c0018151037a27cc5198077876e34d2027c04f000e29140c68003008605440de85d500ee57f49c283171fbe571c36b861f0f9a073c90b827d01020a7c03c833881030bdc1cd85d51062056c01185f517de133462585f3125901de03b8a7501da010c0a889f3000606f41bd80810e7a276453d828b0d46557c2af95770ec62e5407e8127052a2374ac840818952000c0218151037a54bc0d18f9b0bea02d42bc8447051629ea03bc4a90006010c0a881bd01da01dc25481a31f3603644f0808105163cb405a40d9895236d453d40b583463e8203bc9cb1b6a27ea003c0ed0006010c00291cb14ea001c50d8a25143e454c49a893b210a21f46958a19031a273c6da825d144e06f44f495fd062e1b0caab80d8800f001453a91cb0baa03b40218077000e29ac52691532bfa4e1449b8a831b6e1ad4466876309c603f4496825d0122292c4fc400780ee001453a80ed000e02d40c68023011a052c52140b5800a29d41bd85d5106203b4001815b008604241ca93851b6e022405a410993a652845164007a3e601dc8e585d501da17740018007037a32b418b95fd270a0b5c35a85fd126e24ec466887d0e6a19ec06c89d709d6272a06cc0ed0bba0b5c2fe893506f617540219031039a554c0914007800e010a03bc00514ea472c0768077152e29346da809d831a277a03bc00514ea472c03b818d149e02744c49322813b293c3bd81091b6d01de0028a75239603b40cc807701b2275c4f089cb126e16c4169835d119a2e6203bcdb514da27ec2d886c3013a01dc4668a4a8333010c0028a7501da066412e89d28333010c1c8825d0331054612e8b9c800f17d4003414ba28e454a050c00306f2286a044c25d0087282c07685dd008602240a580a1137616d48c78bab14ca29e4b718a7d2bae29cc0a881c513e505462d693bb2772526c70786b50a7e12640a88a56838b2eac1318a78836b271cad58a86821b043454b40a1829603b41c785dd008602241428a45137602842da918f20fe20ecb578b6b14ca27cc29f84a501fa0cf43738d3d14ad06be5da918f1561052e021818d01da0e3c2ee804301120a140d78a4506aa02840a588ef11e2421484888550f5606d453981c514fa16cc41f8841118e0eb43b186b50932129453d942514ad0716021808902ba008c2fa8831273a29ec5bc88ff14ea17bc89393cd26c6051422f80d300c24f2a0dad0ab12ba29f20d7c0ed0bba010c0448a4505be29942d883748333290c55b8a4e82ff090c539416f8046001453a85db0b6630141518acc826b04d4ad54125824a008c00289c914e2044c0f54125804616d42d88abc81eb008c4e440a194f252f451040818a922782021c9d900864bf203bc5df0409010e50580770086177c0ab8125010205fc5eb8a75000a32bc4569089212224d405080e701ea29f42d98f671106129459e886916222cac5c88b8f0ec60edc9ea40f580462f742fe85b31541028665788ad212201dc53d8a21271229f2040c077008604940cc81af195e031c8448935198205bc89d87ab0142039c063913b0f5652844158caf211224d466088ef115a1d34001838d02ae28744f78a2f14c20d74aa595f101022904137853f062e0e4c17940a1995e22b4848874d0046028452a8a6f0ada3d9c56980f482df008c0b780e714c506be0018077195e22cc4d381af2daa0f0c51341af8006008c1de41a980460ed20ccc12504c632b203bd2fd141604942fa874d00ee4c4c18c4077824a010c03b8caf1166269c3a6939d29ca32b4b718a6c80ef04942fa931302dd010e5058125008603b40ab8caf115a42440d7819900ee2f5c53a8c0d0b663d9cb1d88832a5e12945dc825517aa2dd45958b1d173501de063913b0f5632bc45989a70a0a34ac60685b31ece58ec523853f27da01dc5698a34833332bc456909114fa42ac5104175804616d42d78acc808705d4021812482eb282c3a6831905ae1d34455963a82df008c538874d142d049609289d882d3008c4f2414b86aa2d3a092ca0b195e22cc4d38023060d03b653f80238046013a06cc25726462bb2051c5b1143d008e01180a2818324dc1e38258804703b4060814b12ea29d40118125191a29f412285b30bb61a4c06c828514e6066436f96030f21052e06085f102b6))) (q (ReplayFast.packedGroup 6 0x2f62046c5b50a7e001c28293ed02b22a742e580c111110226084802300ee06b42a4855317ae29d40448a7d05de1db470789ee8113001c07289f529ea383a03bc00500ee29d2011c109004654d4b5a808901421e6c53a40778a92463c536404f8216010c130810b009e0dbc04095fd00ee02345eb80a5014600142e8915510921ad43b180b50bba02dc66d93b8816f27ac23389f4816b0d7c2da802313fe026447c40a3811a2f5c01180bf0bba2a2c7a689f6811b176c2a080a3231e299c65896e301190296021836f2bfa14fc00380230bea0c5c087826104ba02fcb0085dd011a04047ef861f0c3a1f340e7882515662d5c03c408d8a8227d47a68a8280ef010c085804f2bfa020400385f50e0a0294ae3808d17ae06dc08789b300ee26b2046c705137d013e0858043072a02040038023011a013cb718263000a51e408982df27720d34052404f809e16d407680b72a5e17745eb8a75098204042e885b5106214fc02180b502ba17bc2d58cdb08ba117c2fe89371142059c07e88b909fa0f3c8b5934728c64f3c65b8673265d02de01185050a9206cc3408a3b09525c1a027c007069a2f5c05289ad06ba0d3447b80f50a2226cc4e28271261a0c0c2a989a3009e26da046c10b00860984085836f1062020429f80ed0bba02345eb80d90202174453a952f0e7a02da080c00523964ee44fb40d9811a042c1b78831010214fc00385110b9a029439e88f7016f130405a815d028a17bc2d591fb08ba1f742d140a5800a26fa046c0ed0bba042c0408007008614142a48681138a3d3412e89fa8113008c2a48a9e8103020408380d901da177408685b50bf624d449b9085114242440468101011224bc0528a75016e172c5e58130814b008c9de80a4820317742da85fb126a421451e93bb1a562f5c4fe408d8bba16d42fd8937126a42140038023023a0a345e88101011a2f5a08eca51147a0bfc5e840d9820e0204003810b021a16d41af8125062e03642ee85fb126e228484892d502ce024407e811d01122d8c4a18a5f0d6a1d8c9dd89f12b12364c692411d8bba010c9dd812281b30204083810b021a04942da811d0112036453a8005098215842e593d90482265c0b441258b6a010c092812b0bba17ec49b9091125e0974098d3bb13f504ae0d48bd700462a7cad289fe824b16d4021811d0bba17ec49b88a125aa0264091c25d13f904760118aa0821b042c0868089000e010c4d6862704c2270a086c107000e271a083c107021604242ee93bb011227ca084c0071375041e083810b011216d40038023024a27fcb71888f0a05036601185db277627fa040c00701022b2c02180d90bba17ec49b89411142220408481672b5606d4146926905f227d412e821a8213001c04080d9137a001c56585dd0bf624dc450887903690366040810701460424454899d00462e2c55040818102001c06c85dd021a04745eb812302560d543028131047d04ae06c85dd0102043408e8bd7000e04ac098c5af12b504ae04080d9021a04742ee812317ae17442ee85fb126e236c00389b3136a26b41b788490ec6085208ec11d034204ac09a8a348257068400389b2823b047409a8d01026224d208ec5dd000e047449a90851a5626ca08ec00717e22ac4b718140821b03642ee810d023a048e5eb85b50bf624dc45095ab12ad04760038a37021a0364040810b2dc62f5c2ee8007008617d44de89bf12fe047408789c4823b17742fd893910f61dbc403410f853a065a086c10d01b217740878135148e4eec04489f4821f001c0858a3701021414044836f2dc6001c08f80d90ba220c402185f5021e3f7c18b9385032e21243e681cf05ee156c23f847904d2587c4ac410f800e26f42ee85fb127221ec49b88cd126a4214282800712fe271421389ad09520b4c49f876f100620041ae832d0e4e0a24107410d874e042a051c02301450366040802301b2228449b85ff02165b8c447410b800e592a06cc0d9020e04265eb800702ea008c0e44107800e03d206cc00700462724051c1351511020600380051572020453a85db0bf624dc45080a3000a29d400381b5048a26f48c78a668147001c01186e5048a05ba040c007157202842ee85fb128222040408007157202842ee85fb126e228405b80a30086008c064826102d5032612f8042816f001c5eb80c88147001c55c80a10bba17ec49a90851a56028c4d9918f1461028e0038ab9014217742fd89371142010c051836f2396036418b825d2c0202dc23a8a5f25aa3a1c7498289137903668e58007157202842ee85fb126e2334450810d0112041c23a813305a60d745cc40b5800e4bf2051c007035e04d455740a1800e049204ec3a10276073c85d940305f5013e46d95770526557a003c0031442027439280ed000e013c0848043046a28cc17f8544800f03b402781090b660eb489784a5000e29d453d87cf014227642f7814514ae08c40bf40a1874e4aaa003c0ed0142013c08485b3225e1294250809d0e4a001c12280a3078629cc0738a56814716cc1c285dd008608d44f8954b2cea360c1d588ef0ee21da435d87b7210a24143858856809f013c04e40a18086097c04ec00701da010c11a80a1013a028c05a82ff01b2151454c40b5871628f204ec10b19b6001c54c809d13f203b42ee80b50ead042e04e80ed0bba042483a89f28213) (q (ReplayFast.packedGroup 6 0xc0409783b71e4d070e011819104c2273204ac09504c2282a04ac02302d6003c84e8a75038635d40fb819318f227240d18094838705ac011819306c206440e0c9ab03460d920b5c00f0046427453a819104c609840b58317032626b44f389cb26c222b445095ab199a27d404887fd0ad60704922416b84c609844f3800f0046427453a819104c6272c0b5830113d505ae06389eb04e20b2204bc26101a90256063838d06c208c45be9419012e025413a8273115a22c446688d702d6083c11c86bb03850d9604c9531290a49a21afc19104c20354130819115e6399a1aac3f902450d3e18182910e690d36148904a868312b48b8433d98fa218a19cc30b0e690cc67388e970a123a7a02ec5c300b90cb61fe868a86530ff41e0432787fa0f9205fc3fd017d0c6620d8a5686171a2452b4309883a295a183c41914ad01be0378a5680db01b452b43058aa2295a181c4a714ad0bfe20b8a5685f3105452b42f38842295a177c54b14ad0bae2a18a5685cf104452b42df881e295a16ec40d14ad0b5e2058a5685a7102452b42c5880e295a161c40514ad0afe2018a56855f100452b42a387fe295a150c3df14ad0a7e2128a56853b108c52b4293883e295a148c68514ad05de0ad81768003102400041b7862606da003c389000d06fe25781be821f04b408742598cd20962076c63f01d9042e08580228137026c01141eb8f1a008a0d7c52d2851059e96d96dd0101052631f8846825b1f1c6d885ed05220a4c2b28a9527360a742e4860b025a35aca38816724ba49540a487a7035d04b609682930bda159414e85c903d6182a096c293025a029452b412d852617b42b2829d0b9204b4305429d92ea36c40ca416785264e641a0939b152a17b43e387d70b863194260925502cd0a562098a56852725d4610429180461594511939b1b6209aa147d0dd21a22112146c7c112510a2e0fe836b072a0d42144d3e1032905de1b982af02ed0a1e33b806722490916ac982451bb6399201fca570d360fcc01f42798b4a1684293852905f506660cc808084df19dc33581228103020422c8a5684d3006c89190cb08ee449a12cc4312845000605f80031236000461942578bd6008a12ac18f004509262b18022848b037c06e8dca8487064401140cd88ae033452b424182ba16ac045818a8247114c0918a56847f00fc52b423d811653aa11dc3731a2908c66849530842b0f3c9e74205842a41c41029078842b08543f687f920d9085683987ef20c908163f9906a840717941c89089210a564442a96d5024e1eac8048a74830b0f4c1ec81851a3108062c896f883e7179c6be41f19c26142c6f5419f965e512a060c1f31ee2030400796e303e21d2c258819e83e31a3434980c11ac2528c3bf83371591030606081f11ac2003a0f8c1f10e7636ec99e826483e71b8c00741f18f164b020f5c741189d05262e486f9031e056c63c85e910661e346db939d1ee21dfc25b8479090a16ac49680f329be13340a482c483bb0f5c57583d483930f2400741c587464d620dec07100f2016c22741b784ee0e4c4a741a586d2329a030c061223d05fe5138a850ee62a72060c00f02fe2574060417f801e5b8c87d416b86ca0694363820e82d3174400740cd82d205ac066817f1c6d06d630d8bde835b06b495b41afa23a20720d6cc25007642520d4c6530cae19647e34085810a005a0d0c6e922e906762f3856524f9066634e8d7f0d4505d63768174832f065c6ee8ed903c23b2a0cbc1971bb2078c6eb419783de248a0c6cae70ce21c74357849282ff05ac2048e4882eb0f248e6416f9f365ac4b038e0a82d705a4066841f080e38e2066c423084203320b4c85f2cb21094207903682cf4f4c9854159920e18320abc43725b500a61b8802882970aec13b832282830c8c8238324827b0c2c3d48a1a826b3d047f7413388821a8a098c333294904ae2e382ea824b2fbc8bc41238246263c1f38b548247263c091841707fe38e2091ce2d0816405208ec6172cf9044e2f4833f03fa08042ca928e821f0fcc98d866f1799043626084c90241042e2e38c8a80d70e4c18b836904ee4fbc0358f32821325a464d41078e5e24fa080c6172ab9012e883804a81fb1b044b4893081eb124400740ed888a4622072c4d9051e22dc07240038006321a072c0030aa9030600189c0817f000c25540b7816e02fc06081e31e8e14247f540d999b2363c2848d68819750141f6844e8193019402b845281833ecc2848f38817f3ffc0f18fb6816f3de47368f76816b032c09d400f8006003a046c08d014102960019471001d028e2e38c7e81430e8c947408d91a64e52044c4832459020642683050102092420b90228103108cb4b404fa642188a021c0df1bf5008e0018a76800f055c1b0882904e20cc40bd40058bc63312001c0031442013c040802301da177400281090b6a29f40038a750086172c1778bcb126e1f542fe4043abae29ca003d5d70bba14fc2a38a7314ae172c2da83c705420b72002c0ed0bba008c02780810a7e001c0028a750a8e02248c7804301920b7c23a4043a31e17740038043239629ac23a81dd04ba04f2044c5dd000e271c4dc89b7187612844bb89ad13861a644c28263136901de88f844e8047013c040853f021216d401185dd00ee02240468a752a5e172c2608c1d05de090449b85fd094a) (ReplayFast.packedGroup 6 0x64c522968b11de23d4181809f2112421443e86092b224d5409387ab00f20c2c0378339287e395435a8207238e29d412c8538813f02f418190e8812329fc04880d701aa1a0c77f403f94fe003c046809f05920654131800f011a29fc2f4809f22de347c3ec87d3007e043c164819514fe17a45e4808d04ba0edca0d82230d0601e43518ee0807f003c53f808d013e0b240ca8d1f0fb245bc2f48bc90962182408982750906097492a8079007d09d61b5808d04ba08cc06a8683076e3e3c13a42c99a3e1f4c3ec916f073e32c42f4883302b651441bb80af021e12c43048113208e08cc0af96290072048434b847709d1043e2e2860b11be15d204fca7f001e17a42e2808d021e027c0ca9451015e0b243058491242613bc865832300f20ba46fc42c9801e12c4135409f821e023453f839922b60edc13186a3013e1824a0d868304eb589453d409f811a1a8c53f85e905d201e400785c50c162aac04f417b85220c0c82a410f94fe043c007408d94fe09d40468022821f51cc931408d82f602840468049001e51c40878c43025a31e453a8a790606053415a8f591ebe3d4c30482dd1eb5070e4d98a35147a0af450c417b801e070c658812d14ea1a0c0bd819314fa276452285e3211905ee0968a7518f205ec15ac9d9025e28ca0bdc683025a29d463c8a33141627640bd88b1115e235c47082cf0329070e0968a7518f20534132884b0326456c00389f301aa1a0c49e89d903863aec53c86c114f909d653f8275004602ec1298275001e51c463c812d0e123e4caaa80a1011a012467e8a7900de0c2c72a42ad9c7a40ec8218609053e410213ac023001e04b4a3880bb25a60644156826b001e51c463c812d0e123e4caaa83a5251e1efc13a818f0be2057441984b11a321ff4ad68d4d1016464c8b98e8302460ae4244813d04890ab60078c79017a0e94947827503221eac6588a7d148a28cc505835b076509d60118275032209b2142c079024509d6621819104c9099e2b78d1883d710dc21a8df8833b291451089d9059a28ca07fc0e314fd033e01181eb001e174465896132b8e030413a8dbb1fbe57f442581930dae047c06784ad09021824935807901fe19ac2308a7281ff187c41286c5237a1f2ca5d40cf801e09d47ef861f004603fc1b7802f2bfa36ec0f585d11962584cae38831033a033c2b792c7102a1b1403c826f0c061d62067c023033a09d4060800f1962099c1ca8fdf0c3e36ec36b884b03d61744b0995c7076e0a1453c80cf104a52ec0eb40cf8c3e2d5c33580790606033a142c61f242e1f340e7834504fa209417b866524da096a13ac00f1962030413642738b964cda027d357009d09c6a28800e84c30984138850b0a263b9a138cccb1d6509867758ef70a123af211ec0af032908e61d085eb291508c6057800e841f373c1498dd083ef3a646e6829f1d35079671982af1c79075672a83071c65074e7278e5505ba38f20e0c0e90e1a2f220dec999024506de2e184c1265e08f42d541b39aae08042f384872cad069602d924c8347179c893416b895e003a0a7c16d2b3904d600583d882070b6414c40c79e8a031c7f485132001031e284813481231bac53c406b8366040a021c1bd0101001e0b5800f004612c42e280070bce182c2b1806f001e0254b718263137629f470389f2800f003cb718a75012a025c003802309620644131826101220e4c0e0827706d20c4c0a7806b018e010c0d18785034a0ad427b90e280d702541318261036e5aec13081b71136074c5c9831306d20e4c011800f04c601ac13b84b10b8a053c24982770da61b7c074926528bd07065148a01136235d44f44091812e003cb718095004612c40c8826304c203540a68a7503860edc75a8eb1038202440708dd51906046ca0081df1d5d070673095592d7607540e041c3825e16fc51e8a031aea27aa0e0cdd51d5e0edc0f28eb083472fbcb5d924882d7008c0c882610d05031e0a68bef1ff2267a04bc02303222762035c369001e008c25881910b8a098c130839304ee01ac0a78d270925010e73f930300ea438a003c3b70046064413080d50086001c1318097034627ea04bc26104c607dc0218097061e3b8a04bc0c703462bf2021c1f7000e003c131802309620a14b1a81912dc609840b580431aae1bec0bf80d5096a3b3a021c16b001e008c2588263050a58d47cd81f7000e098404a80970236010c0e0835f2d7612d46eb8ee103ca44e476040978046064404b416b801e008c0c8826304c2070c0b5876d001e008c2588263050a58d400396e31aae1bec1878f7e83ef05ac1b08007001e098c01184b1050a58d40c896e304c2064c1db844b041e1db418781f71efe355c37d420f95c22b541b28aa283ef0984131800f004606441db844b038712c41429635061e0354021cf9b0236010c76141c181ba03846eb416b800e003c131802309620a14b1a81912dc6098406a82ad076e27f454e830f221902560c98022800f0984131800f2dc6008c0c88007012a278c0c989fd147a28544e381a306ba026463c82311541025600780230322427400396e304c229d44f1843d1429001e011819106c205ac0e1800703260702003c16b038607dc0078023213a025453a80c71aea001c0c989b28387003c0118191213a12c404a814d02d629d413182852c6a09840e18a030346))))) (q (q (q (ReplayFast.packedGroup 6 0x97c016802f80d6008a016c023001e097c0ce80c3005a00bc1bb815b106617a4165947305061bb424380d103310676011819d025a09f20cec023005e02540c78a75033a02321aac02301420c369b782ca8187008c3048271004600bc061856f0ad6025409e831b005a07f4a6f803b06aa098a01dc0230ade15ac1bb830d007602bc1dd4355804615942b79213225a00fa061c0c304e245040118271031e097c06186a30ad20ddc982802303fa08cc2ac939500d5030e04a802f063600b46fc8ec9044a088c07a402d804600b403c85692bfe09c2016c023018600bc04a83770b92056c1aa802d14ea0c6cad0955300b604f40638611063629d4063836b8f5629fc52283ab14f90da602d911e805b008c017835506ee17242f38271005a043429a805b2aa50d56011818f297d0d461a88022868329d40a687e3018d0c863048022805f00bc138430d804615ac2b78320847f115411f41b7903a1f340db42f180461824407856f06a900be011802f18f209f60c7825f00d5094e8a0923f104d07e605b81ed03be3cea0dbd0f907f208fa09fcc3f12c2316a068c0230b92056c23c8470805f008c0ad81fd07360ddc899818f005e003400580a9007200b401d8233001e1bb4068825b0ab21aa409184ad061900be04a832507360ddc0ad802f024246ec1a482f0805f008c04a8325001e056c1bb825f015e06dc129813f0736063c017928f00d500be01180af04be056c0fe839b06ee44cc04a866d10b208bc3ef91c711be00bc8a08ec90c1201e40fc823e827f008c12f85c902b6179c08693d3027e13ec408871a836f008c192839b03fa096c4b681b701de46ec84b926d08be068c1a084d4836f008c1cd82f705e20d2413e8121036e07641b186a306ca1824277803e86cb008c066849901210d8ea698022836f008c2f3855d036d0c3e18780228117002c97840838116020c8734361aa3a33321afc1d506ba50dc184906486bb0a7c18c902c83ab0754727428b85e60b1414a8e2683f707ec1458d7b053e3142145c2f3052631620fdc28b18a900fe0fd803e86a3182409143459ea6142c824433d86fe496204dc3a501350ce62f0838521064d52180c30113790cbe4f189e113b612744e943018a0a00944e389b5093a27120f2c1e5204e0c04727431d8dce003a078c0f12aaa3e4c38443178b8615a427784e509da5992189c477007613a4b3b42cd8cca1a8c34f930100920b32185c1e506150c360f2830c861f182480141e583ca0b7c18c9016861b1824185d43f286e0c06161904085d30ba480c8e2905be4042174c2e906320b0c81a42e99c6a0abc71f42cf8a4e4c6a166cbcd01424952164c2ff1cb50ad618693e512a223bc2bd9352855b211c27481518c2e054400883f68297052c192428b9aee0a746c64235846a38947fe82d7053a3fc4918900684eb5954154426384ea098c17f82f91c3909d67f08e1906123fd2131ce17053a3f9211ace251fce0bfc7fe402190360082109c21f0fca528c6b086e326ba1ec2108d31b25a64b7485d42079e5e37cc0f08f3a83f707ec15182d71c6507ee71e82ff202d07e6969931b10c9064e0c99025053e40a20c9c3090632418a0c8d3c123e105967fd8e2305ae3fba0a8c619079a118a094c33d10c1043e832829d20a1041e083902720a20bfc7274107820e40841798e32820f0a5418c8e4681c704b418e40c382a2003a05ec9bb21622882048c1d3055a0b7c1739064807f408472382c3207500be9a780af28e605d49d64025800e008c0c8802513e6064c01f40258046064c4dd8a79004a29fc425802e804b008c0c989bb14f20094017d23514f9009653c8023012229d407186ff0e0206444ec8391032626ec1b180cf005e36ec53d87630d6a4ccc04c89a32a2202f445088cd10da030c09493a502ca0844109857d004a0cbc3a988770c29038e0c989bb06c606444ec800f0b8a4dec4d188a1119a42444988a7d019e00bc6dd836f14f61d8c35a87af01324e9408381f902ca0844109857d263e19fc33e8025065e07ec3a994ab1eca31ec7b14091824e008c0c88091019e212c53f80bd94ea29ec4ec8d6d2da902460488023032629e44dd8a7d141648d412e89f28123008c0c8809114ea064c4dd89d914fa35d401f89f2812308d44258090813f1d54ada403f80d617a4419800f0b8a06541cc915b193e0dac3369263007e346c2b48563013e57a42d580bd0eb608ba05ec4ad0bd220cc2e285ab26064dc43ad83c901f22d6a04fc5a9001e17a468d84ad0b8a0edc61e945b2606088c221844110e100fe931806b032a456c64f866d109e488401f406b801e1714048809f095a01ac1e385690c160804b7f95750b3616742cf83411a4202b4920894b051501ae087800f013e12b40488a7f196217140ad945106ee02bc0c98175017a01ac305859b0bce31b4071812183fa0e6c8508c1681c729d453e8a4501c60eaa087d263012101ae0489263013e158c2b4856f012207f4007815b28a20ddc057806b073642840af835122660484a6f961d005a44a40ba85630ade12b48e6822f039e42e488f9319024501ae53a87e300d6053415a8f64817b12b42e2859d0b4e362c648860b21ce45c48c580e118d1027e0488a7f001e32c44ec8a7d14f21794931809f03264234522409f801e32c453f809114fa17949318377015e) (q (ReplayFast.packedGroup 6 0x4b743b292d3263619447ae8efb036241dc16380eb00fa072a0eed02f001e064c1088db32dba44540059677034611dc1a041ad831e06dc146845d18524ea2006d2b9036e08dc0ee800d00160fdc629861707a6139c0d642119b46356431f8bac83df064c7178e510c7e19a40f78c2f07ad07be054863f18ba36ccb6e9115036e002c1ec81ab034611dc0814193832638bc0f78e4b0526390c62e8db3042241dc0e3c1c7055a19cc98d823707ee002c0ee42ad815211dc167421183de392c1498e430cf636cc8818211036e09a42c4421194ea4b742858df483df07bc0d590cb0cf6440c2c441ef9332384409a819d09da39643b28ddf16ce47649698df520ee084472b419383de064a11bc2ad229d07be14e829f046e41340f792b90eca120c77a80db1d4107be14f829d046e41346d981b704d207bc7cf4237853a0c8411b81ab076b432c5634237864226647e68135033a13b482c876516ce47649698eef1eae41dc82b8211846e0b1c3f68a13042228ea09ac3f507e6185c09a4193853a19ec0c9832120390d7e821829d1c790d7619282a9064509d6192827506450a8e8ee835e83ab07541ae90650612409a0fdcf5105463d620a8c08125720332045c6f7064a098a02ec05d0116445202ec3a32572135426081b702be07ec2d5815107ae211c005805c8747450c1e98c3507aa185c61780cc80e706dc0af8072852b0a541d142618d0609821d9c07905150eae3a282c285d302a4247859b02050a2e174828b058b0ba41d58e2b054638da0c2c1fd1f2e19ac33291572cee432c006800b0262519a092c6670e9204940c2904f20720b7c03c8e44830b04943338185207e0b5c03c8e4c830b049433382c505e601e471d41258cce1d24100806314ea1d1430b8079007e06140af810304ae0494283903b05e638f2092d04120a2144c16b8f5b024a393a1d5c2e905ae0bfc80941b19faa3bec11b906e8313188c387818880931a8c3d680490361072e43588c103950ea62c98102852b0a5414983a8852b0eac162829520290eae1d5901a857f0c1c82142af857e0abc83243ad85ba40b21d5c2af206d0ea61d182dd060e404202ec15f00ba07ec006864e82c302a40b090b6874f05bc0cb80dd01be37446e381e31b91012631e804910410e8e1d1901920260b4c81143a3874640d415f904a87470a8c17c903c810758fc92540238106008a095c12b00450b3616680228733438401143959f2a008a185c30b00450c5e18b8022836706cc01142398472008a1c9d70b004507060e0802284cf099c011405d80ba008a048c0910045068e0d18022850f0a1c01142038406008a1c7d09d00450e36871802287174c0c01140e981d2008a1c4cd1b004508061008022830b061401141dd83ba008a0d6c1ad004507ce0f98022870f3474011417582ea008a089c11300450296052802286ff49f401140a18142008a1bcc98300450dd65e6802286df4a84011436da516008a1afd009004501ee03d802286ab310c01143499ad6008a1a0cd5700450c36638802285eb319401142f19a2e008a172cc2500450b2e84a802285875bb401142ab961e008a141d3db004509f668c802284df347c0114253a67a008a11fd1b1004508ce8e6802283b7212c01141c9a2b6008a0e2d0e7004506de2f3802283571574011419d8ad6008a0ccc5690045063e2b2802282bf170c01141378ade008a090c5e9004504562588022821b12b401141038c16008a077c6070045031e2e480228153171401140a386be008a042c603004501ae1ac831080cf008c2e28665243e180438e404b80461714332804a80c71b3c011403b8076018c72282f91ca5018e18482ff20a500ee8158e31053a407a01cc0ef020600cc042402d84e2008c0868063005a02541bb818f02b63fe401c832500d600ec86c813d00cd00ee011803b021a00b41bb81fd02b60b9485181c504fa008a035c0230076063c0868377005a07f40ad80a305ca180c851825f228a01aa051c03b021a0ddc016815b03b6187c956910e8077008c0c78833037900e601185c906ee0434aa98063005a02540fe80390636028c2b7803b10360662051c02306ee07f40ad82ab039e063c920852d0036056c0fe839b06ee44cc12f8233045e1bc43228643036d00e6011818f00c604347fc85c906ee554c016809503fa056c063813d073644cc0e7803901520b940af81ab0496028c12982328147008c05181210c46112408a960d1041048631d8643104502a61a4852d05ea012426a81c9033900e6011802d012a031c09e81cf0736063c031810d1ff217241bb955303fa15ac2b7803b00720d2417882f48073008c0168063133217241bb810d2aa607f40ad8121015200e41198609026e048a063c0230b920ddc086955300c600b40fe80c70ad615bc01d8999050608fc0ed860904dd0a0e6988c47058634b211fc023073617241bb810d2aa600b40fe815b02be04840d580390466182409b8262818f008c0c78063021a3fe41bb8a75005a07f40ad9277018e19d40ed82e51a6234e42848cd2821b008c0168377031e056c0e6827104be0d54035406794ea0d0418680c680c709c4011802d047e002c033806329be04342ae8628847f008c0c7802d0bce08fc8519145037908fe33a81db0fb606f612f802e833b49dc11f41998c1206f2016c023031e) (ReplayFast.packedGroup 6 0x10e14383fb00ca0bea020c7c30f9a06241324037a26a040a018c0250115007e0ce804300621a6401087eb02d61c9453a805b0656513c088846504ce0f1c1e58257000e097c73f81af027210b403892a9023601040cf801f29321cec0e180370352076201bc03701ba3ba40288eb883b318b419681e3129a241c1938ed501ba3f0a0e1c33103c63a2c74485091cdd007e0ca83732482503400f874b0eba1c3a0cfc0c10042067c32a413982d6008434c803100b6513c08883cb035e097c73f826704ae001c0ca80cd165e49dc09c91e30fd2067c3ae8373057649041d341af83b225b40664111835e1a64010816b0062016ca27832b0402030412f81110272478c29687e928964ffc11f83db0e96040c27e8251048e167c14c41118e2604420d7c699004205ac018805b289e030412f819f06f204e44c681108117095c0ca405b8d3200840b5830d104a016c324808b289608fc081859b035e31d40cf41af81160c3432480210d3220940c48783033f001c18d4189a7ba0622045c0210d32209418680c102d61c4c12f80070e964fc418d826709160a9c8fb825705b5016e34c80c1004205ac040844f280a016c1b4874b04be49349f882670b360712021c0310d3200840b5819f1f26053412b827d070e022c18696c50085022e195808b289d067e34c802102d6067c8789420833f05ac01082010d323114186806307d606bc04094bf02d607742cb819e835f00840b5820100c60fac1868699188a07742cb8341071e5b148f5819f84860e8418d8531054e0a6c90c408b9f26053411f8257020500c60cf80310796003a018c02102d600c4186819f0c9208fc08182570116001c0ca8265000e0084324823f0206515463a831a833f1a64010816b089e067c33780070e960c74132419f8d3205ac010844f0102016c018830d01160fec003942f03ba07cc89a82650636060ca858793053606ba018c031033b0e3c00740318d3200840b5832b289e067412b827d070e00c40cf83da833b147c0b58699000e0084a27832b011620341009135032a040c0ce8b2f2896070c107d48304c9070e1ed93e309f90676010820104ca0c6ca2a8d070061022e34c802102d60de4412819d03ba040c28f944f04ae001c0ca808b04c90146028850900063bca045c74b000e5154045822912c60a0a0cec0a9001d0596b288235053e081a0a4c14920820afc80b4149855e0592027c7450d261a34027859b0291055e0b78157032d06460af9142810700840c8821f0105063e03c81d082cb0eb4813415781ba037c10741498d1a1d241d4804e826f048408a94a31ac2084c19987211b32048a07fc16903b900ee1818a78806f412c81b85091ea900861908021103604dc0c7819d006e059401d90551c8e0c2409a9020807703fc09a803a81ff0bfc17c8e54807738cc14e902c806f0c84010881b026e00da010c321031e04dc01d96dd0042052201dc021026e055c0918b67026e063c0108157011a213c0918999263600ec17b80fe82af063c0ab813700420a120b2c18f02ad02167ac82f91ebd00860078321055204dc010803780f20462010c321026e067486588152426008401b8a7914420c0cb7d403784e2063c0428a7504aa04dc0ce9677006e484c865802101da203c40a80ef06420aa429f80c10d1a02340b287450565059609e81c30f760592159c49302fa11746e040b98cca4872042c137033a59dc01b9213101e205413880850b4206541419451066a0cdc1368761068d02161908137033a59dc01b80ef0926484c31f808504e2063c0ca930728a2442c9e8874501710aa60c7819d026e04d20fdc1fb1ea509c60c78024846f0e5c0a642359be237bc1838df2842f06ac040810d03560752108c211042e363418c8d54842f0a7c1848d508423316462a8307189107be22e845f0c460fc400b41dd836e092408141cb84da44fc135408b90ce09aa014c1ab004a022c0d581992dba06641908029029301e401f408b864200a40cc8079033a06ac091808b0292098c0b9827703960ccc1ce819527c2045cab382230565072e13b899926fa54120a4c1990642067403c80290116048c1918149073a072a0a4c199064201e4014812323b20664190819d00f200a40458195022e0c8c13b81ab02460fcc96e8d8504e20992014c1ab004a0c840cc8079033a00a419281488053066403c819d00520c8c0b98234836304840944029805213bc276827703ba0aec00d81b083bb066403c8333039604660ee835f02320b5c72a41dda0aa40ec1738e46839706ac0cc899923b24b74154411985a60d7a014c1ab09de13b40cc8079033a18fc3508c5f0cca19ac08c912325e200a418b814880530c94191814b2caa593401488d917de57ec1324119833a066431f86a10cca317c33581ab09de13b41e784d502320c9419181b102965954b26802911b2099412d80b516d906c60cd8e7f27c2085c6688194823306640ce84ed09de01e408c8193046a0884764934d02e5064e03c82b9029104660cc819d00f204640a4c6f7046903ae4198bc90b564f4c23580e900fb0f2411940458642011472d904505be419a036c3130291013e39f8189009e0992022c0451cb601f418c806c80fb0b2482d406d8642419a022c19303de440c81781dd1faa0114036858910e6432c89b8fc903360b2c78f8ea507e6))) (q (ReplayFast.packedGroup 6 0x3aa004cbd3001219bc077803d01e219348658eab11bd00f6958800b25a606dc5e99103007a0aac1348aab22a23f24165403d8906352c23b80ab2562019400592d317a6440c56e8df9055a068c93583b707b2471c85f837111b2038a004cbd32206002401e83212ca2044498d92dd14ea00c414f81f103c607d47014111a2062f4c56e8df90906120423b80ab015206dc9358131076e072c8e383351f82185c19d81a30b560f6413c8df906362cd41b881fd238e535c12180f58d06065a01ec00908ee006c155864d007a3b240dc80291efa188c33980f5036e068c4c593e681eb00943b280ab220609ac0e583a109060a22004c0a9001203d432690cb1d5600a4a4c810281eb2f4c078d1031711039e98d91d9036e040a004d103015211ec00484d501cd00265e99103186e05bc35a800924765944078876502ad03c61798bd30526316c0d940ef8c8a1aa2075d23101823c4a073cbd3004200a42ba90cb15ba145a06ccb7101b1031e92680808183008413e40b388a20a2a04fc0a90a5a0fec311801308ba53ba03fc3950732027a018d651040e142c7298fd703c23e9a008c345208100360038a4500620074008800d0fd601fc8b780a5805215d203fc03106aa003c00e80110a7e00343f580ab02e628cc1d888ef11e6422443d80a501660d0453a87b3262220144ec867b00fd02ce1aa8a0b0702007400687eb015629cc4468a7d12ba094c1099099026d029600687eb02e600c41aa8a0b0702007400880ab23b20dbc94883750682065457487f080ff03c408c403194fe01fc018800d015626ec1218a4506b202941a0831114e9029603f8243148a0e1400680311376213c53980b30b76094c83f89f280ff0294018c00f12ba29f4006809504aa27641c88a45182a282c12f89f32a9623bc158820314e5004605580110062031c03f4031801e004405580a903ba00c203fc1dd14ea003c05580c70206166c04a8011003a0804006895d1a42039a008c011036e09f400740118156004403f83ab001d01fe00880ab00fe095c081827d032101fe008802500fe29d4055800d226a040c09080c080ff02ac1bf825721de0652008c02500fe095c055800d0fd6065407592db25a6059c1fa83f3263605443a580110c3e0814876895d026a4f8413d40eb8156003453a82ef20a24104169906480ff02ac081827d02be01741d192db0529003653d800d02c6067403f801f004202ac07583a3006300c413e40eb94f600340b1819d015600c41c3407f803e008405580ea801b29ec01080ab1376031c081807f14f6007c01080ab0a0a0034075c167076500360558a7b004226ec0758505018e040c2ec859d04aa056c074801f01de5b7493b92d30eca4c6c006874b104a207424582fd09ee0a0c199833704b629144ec8d0d141503be00f80210156063a075c5050156008400f8a7305d603ac03c813503a103ae00f80210156059c03c82c481d302544dd40e7948a29cc53e849d14fd03065228a7d14fe0d6c18840b394e629f453f85b90ed659d2055c115001d01ce0d5807280bb020402e80cc80ff06dc53a407b8d46085a024c02100f2012403d82cd00fe079493583b7223a440c7958259286207f412d8131074208f2024c0210146008440b8049010f3e1c0f2407b804201e40ea406980420e2c1d986692dba3e1c0d6405f82562d0485a405ba81a066491d40518492007c37b81992bfe29d40ca892d05060d4c00f86fb003a40340bf863900830c4453f401d80820074007835500871b9c1324041801e00941248348803b010cad6812100861a540e0801f00a200740128172803b04840218695038201440a68355003e05ac392804100b60c8c7a48f43032a031c0818441089a3cfc6f68631003a11b4194873f04ca24047a5820929fd016e0218695004a01460b581dd226a017c0e4404182d601040ee800722690106021805b004a0104028812706aa010c090869503824bfc347816b001e02a41a4838b0c02113421a9241032a021c3118069016602aa02dc35501a90146021816b01ea0106220804080870d540b580410086016c02880d500f6091422180f480f705ac3a5805b000e1c3400f800f00fa03a40b9405180b60104003812100f60d5400f815d252203040288173074a0484060818b02d60d5402080ef10664a44124807b2bc24dc412080d300aa016c02196268183016c021804102d6001c3a5870d06aa007c060800f02ea08cc88d80e9088605cc12240c1800e0d54132405b800e0d5402d82648167186c265828101d2598a02dc231000e06540b58219044e088c129804104921d2c388870d024201ec419801f02ba4a441d2920d03621d7437d89a50c46125c93380b28087001c1aa801f00b6010c0ae826504320502021c0431ee20292021c16b0e960d5406a805b05fa01041248a75000e048403d801f001e1a0c4ec8195285e05c4057891d01820c7c0a6812910b629ec0738ebd025e010c51e40e78f6628ca060c83305aa09ba052c0070329016e003812106aa007c1918265038205d40074051873e0924090818b01de57849b880ea808728b426f8a3480830d24007401f814a001c00f816b070e095c0ca80e7001d007e007801f0d320304010816b071e099c0df859b04ae0654a2a8c6d00820c3441283150f4e187c13f82650736010c06692a9284d) (q (ReplayFast.packedGroup 6 0x66859802500320034038401980f200642218029004200ac01c8491032a008c136805127ba1cec37193ab06e64aa485c811c804750d403c844d005602a411480592aa5006603c803900320bb4011808f01160e32047c4f5058501c611e826c80470bb403c825d0116023a00cc02b00f200e4009844f16764aa400c825d1cfe075a00cc01300565684062803900f2113c59d92a9013a01c41e480a914ea09b400c80d903fa3b24a1a8eab0442331c0188493032a16a46dc945102ee51cc1be836b0045027612f8e7f003229d2015c02b00f20e240908257037a0edc006826c80570edc015408f838a0254aac40818b5230f41c5402b80420c8ca178081039e00aa040c021064a0c8c13b839b00f209242218039010209b41aa93dd0fbe3cc42484081a13e08bca95402b81020084191942f064a09dc1cd8079088600e4015838d0b4e0034952408180420c8c1928277073625b49518d850cda00340e54039821a01e2011c251221e19e200dc023211d006605b801903da079c7b682a51ed5006600c81f903be3f442848fc480333e747c885091e5d0056066810d06c9004e00980810792006c00a803900320434047803117a610a41368389050e2d4a047c01307d6009400980810036005401c8bd3003219dc1f783cb0ce619bc047809d0dde09b204ec10d01520272047c01307de19dc339866f01020f2c5e9801b002a00e400c810d0152023c04ed29d002e027c1368df9006a04c41358195013a524c18d409f84da0ddc8e3408f81022f4c009801b002a00e400c86771bf200d41f783cb27ce19cc21483c701520404047825506ee0a0c04f823b2c1a2074192409f83fe0adc4648299049e0352047c013010210a40ca825707110206009801b002a006408681c522f6166c2d38081071219dc0108cfb03d50206009801b0466005400c822f0102023c93581ea811f0714045c59b0711020693b8069821a02a40ee40398cd210ac0e2823308ba2d5c26d40158036004c0868015085610d417440158036004c01c83c9007a0fac33b8014807b02a4311845d04190056009801f000e00e45e980191bf20c941918add078e0f2400d842905e21e7c1e5810d01520054a4c929d013e19cc1f796d1032a0e7409d835c802b004c00f800700722f4c00c8df906460c9413b803515ba0f1c1e4801b08520bc43cf83cb08f64f7433983ef007a0054266848704ae210c1ae8d85067e0354047403d9bf20c9401a8add002e5b4401e808b090d00f619180f701e623640a540398026006c00c82332d0a2e240e2859b086e0e2200dc1a50026031c034803d00360434132803901020f24245870f0e9500e600d806904ca004c063801d003e00f400c810d005210a4124927715ba37e401a8323064a0e6c13b821f01925234387874b021a007c00e842904920e6c13b821f019252343879277015211fc9ee867307de36148c980390b56593412b91a304b5032693b879f2c7e06d41fd80c905f5031e00d826d00d30694009803d003201a4124927716a501a600c801307120a1c559403d8036004c08680a91d0a10ac21a80690079029e054862315861a72034c09503ba488a01ec013085619a400d810d015200f431186010da609b201ec69504d9006e009810d003600f43348435045e0b0a01ec1a500360064009810d0152020412492770456180401e801d290619bc12f8722807b00d46fc8add00420edc10c8227030e09aa01ac34b027d006e5e98019002610ac054810d015a029c21483c908fa006c93b8df9015e00d412b91f4806b004c2148388803706dcabf83ed0a5a134200cc0190336006a018c0a90c4608bc1e2401b8032004c214810d186e00c200cc01301c600f400c861707d60fbc00d810d00924304b1a800d0216040200dcba3021a08cc1c58147006a031c4b5845f037606e40108017052e484407d82d9046e0c8a00cc013021a01a4071803d0036188c3238233071608b42d480cb004209241fd80e70032087412e81868033191c119810d0192092401096352d7602541918019036a007413640e78026043407180690c46191c11980cb04920fec02496bb012a0992065c0cb018d01a6054806881c70434054866908561904311806988ba180403a838c807b004c01e8437049249dc0d34049844a088c119403d8d9a043404083c907963aaca158031a9320e22009c013006200f4881964f034d00f61db803100260024881964f007a012407191d916ce0bdc0b9832104c50126b278021010201a498d8824807b00c4b278013001200f401081d4807b00c4b278013001200f405281d4807b06dc018801b06460c9401e8529028a05840ca93ab058100f60188325052e0c8cb27801b002600240248211010200f4055839b25490126191964f042e440c8ec804906423a0c13240318026440c01880e323b22d9c07380790d8a0c8c1ae8049073a035407a40e78026440c1db86c481c701e4004801303a901261cd835c807b0204055826a8063004c0049103004200f496d931b25ba29d40b296510062142c183829f1c6100f6010801300120e3c03c80490101004e00496dd0cd206dc01e8641002602ac060c6a300d302ac024403d8d42030434f40138012445400580132dba3e1c88180a928620e2c248806903de1a8c31e800705ca039c0a782750325002600496dd036e) (ReplayFast.packedGroup 6 0x47ac800f021a0c1c16e829f1ea23d4c5e98df68003003c0008f510006006c00f8f5305ae0bb46fb401f8036000c0008f5109324454b6e800b068259da00dc00300023d447af829d05a637dc9768f52800711940008f51005201a41e3838904ae006c7af849900023d4401480311ec6000c6fb802b0199000e0008f5108e63d4ca0d8ebf01ba01347398003281a007a018cf5f006600c475f40338e5600047a880df1bee02fc239891902b23d4a018cf5f0e5600047a880d504963cf40188df708e63d4c0298002806307a47af401b80023d441e380ed1bee037c0708ebf1ce6054c8648f3703c23cf2000c01b00020ee424c82ff03f63a146fb401b803637dc0008031086a3d4c01080331ec6011c007846500020ee424c800d0096019c05080351e6e561447e8907064e037c3319108806b00cc7b1885b2c360002019c00f08ca000432e917701c2242473990db02a6561479b4031803637dc007806900020ee424c80b319d2037c75f401b801e02a4232800107721264226843907120b0c7a9859b0242095c24780b9003601d47b18ebf1e6e1974026958524160c9a000c00f09323d7c1dc80011ce612441c680e101ba117c6fb8ebf286a01540698f370496078c79e4001893202140348f5f0c560ee4000872d0e563d847b1822b00623c0c0138ae71e7a16347a9806106d23afc06f8df6806312640b696bb0062066403b403180665b240584001893202147af83b9001e01a40008df7024649dc018400189320214007806907720004a02861f0025000600784651ebe1264042843700023d4a018c1e91e7900ae06f80611d7d00a62218df708523d4c023843b1eb211047af800f08ca0384739805b1ec21cb4001401f8e5a3d8200ec389001d00661908f5a802f144c2838f5a802b191412b815d0b56121c6404013802a007c0148017003200740098029021a0334059863f003e0054348826d006a065400c801d002600a408680cd002a02cc31f86910152007c136803100562d5c7be80d706c6057412b83a11aca00f40ee8a74807b03345ab88370a0a133407c920c806b02bc018402b803a00a409083888053007c01a801917e61a8c33d8029002a0074009846500de29e404680cf009200f4015801d0026007c00c803517e6119400a80290cf601bc53c86a3011a033c02480630b4a00f429c82f5036e141426a87eb008618fc155806d2cee1a7c135826d03fa08240c28b35028a1e9c09e831b1c4237ec70d80e51bc90126415830314ea12cc71e82a1148a26ec53e835902aa04241b086bd0d6e170419c953301261ed4286814311dd010e00f80c1006900f600f8035059a00a400a801d0026504c3358bf30a7206540c08183039500ae01580b2806b004c00c801d06c900a600f8015005209ac13692bb005900a600f8015003a0064009826b04da07f401680af06e24eac1dd81e4803f005400e8019002602ac066801f024a00a2015c2f500c65a440be402981560334059863f009e1a8200fc01d0032004c05580cd0d1e02cc31f803d08fa062431180150e7e3df41324015804a01a401281b7003a02a400a827d0d46040c24c8243025a025433d8a79005e033c4f989bb01fa29f200ac019003a004c00a401d8642007401a8006803b0084003800d002d001e003801900260462003c02b000e00ac00e8071036e00a404180ab003e008400980432cee48bcb4892130cce1d140be81930a7a0c8c192814527560652021c02b003a004c00c80ab007d00ae010802a806b0924012401f8042007c015c6a30492009400b401f8052006400980ab003a432c01f401d8156110402b4017803a0c8c1928277021a0064054826b04da0e6c00b9417254a007c2d3838d04560e2a00fc26b073609dc952859d006a04cc081401d80320074135826d002e007c1e583c900862aac015404384d60e6c13693190d3a072c33382f7225602d40168194805737e401a90a11d91007e00e826b04da005c00c801306c604340598123010214fc1248bb114ea4284061805f14fa29cc4dd82bd1441005e1cd810d0032004c126824b039e07347be82b7045e188c03e83c9015a02cc040838b002e169ca64401d82e60064712826d0032004c1b1810d003a05cc7fe401d82e603845198a7b148a29cc1d8833d11e229f44508db9020a26ea00cc019003a090c135801d04ae057400c929b0086062c1a180a9005600a4ad08079049213342d5845d0072090c1ce80210646110c22694010e12007c391861703ae3aac0248c828057007412b802a8087006403c801d25460f2c96882330486010c02c401d80b2006403c808b003a110c003801f032a099439d80af0465007e003820e803b014402c8a752b42031400c929b00f2007400f8013011e4c74130408f80b20064003819504ca01644ae805100f2022c0038a75002600e459d92a9089e0f1c0df8019003a007c7be86230cf21eac3418a7f22760cba045c03905da015a038c021014901660288019004a09aa02bc01f0d1e1a54053405180a2092403c4051836e00ae01c80238152040a00cc039015201e40ee802b00f200e400c815d04ae0e8401182430472062c02b92972546398c1e58491071a169c028805927ba073c0eb405984da07f411482e303ad014622682e88047006412b8079004611341c4402380aa398c125802b03ad)))) (q (q (ReplayFast.packedGroup 5 0x76006801c80ab003408940538052461a028c00d21e9013e0148102809b395477e80db1d4d011e0018a7a8057011c015404b86424152024c00d00e601ea011c0290045011e02390f100ca4ac41ba402b80560d92023c02907120002022c00d01764a4478c95c105c21c22021c00d0052000c03984c10682242c03d403f80d2009201ec06900010076054801c80131304004401b803600d2018c2a3006100ee0b4828e80730664aba4035801a29e2019c00d181100c60d58392804300347c5401d849a0632001c029004200740014029836e0094006812104ae00bc136400984ae058410a400380060024010802900f20332014c02100060024014802b829230b400040298932002400180210121002600492dd0001007e52886c113d9006e53e86c113e5002603c80030042007c00d81b70152040c26a8001014614a423b85ab0012367200dc4b700b9000e01484bd0036008403c8002805301e400fc0210156000a00cc0a3010e000200bc37b1b6e3dc400b923b1f4a0a0a00bc1b702d2005c0818f7106f620c425b800101a212142948283253e0c2a00bcdb71ee2190c1bd815b000205a441881ab0a46146c98386ab0dea11e423f803f253e0a0a003c069001d000603c80010642005c33d8119000e007c72382f91c6619ec08c8019219603c200fc29d061240841da801986820fca003c0170cf604640008677000e0a740f48fce800f19ec08c86770c3e391c17c8e33000e448c5c4401780164154000802100230034351400b801a00ea000c0010007074408380030016004482a82f31ca9004614f82931c8d002e0e881070006043c7274003adba06dc1a081030152450a000c0030002393c83282e72082440c0f48fd28003000c000800b03a60a7c16f9042801700240ea84d5038d0026633829f1b55000600181d50002005c2858a75036e14e429b91fb098e0aac8ab8089008a002c004939e8017005c28581d5040a002c00840179cbe0a7c839401180220a7c72e8e051bce374c0724011a0e23ea47538f2104160392005c009229d000e00183dd015600440058a75002e2fcc836400b8156002a008c00307ba02ac0008509001629d2001c0ab00060044005c7ad0a71000e001800b222d000e00c80028037004c25b4019acee02ac00c8393002329d45f9801080334bc4b3b84771f2e135479596dd29f6068a001c0ab096e02ac0f286a32dba06dc14680128003339467180011eb202ac007810d00063d7c00c8f530cd2445c3518e852dba002c0108df7036e06b48938f5b063259dc7a8401980023d64007810d003637dc16f8018803700047ac8039001d000e0008f590032) (q (ReplayFast.packedGroup 4 0xc406d8eec805b00b40018010800b00144ec402d806a14fc0034025800a025a00dc30f1ff9005e00183950eaa00ea006c0030091001e02383030522012c8324005802e03a401a800f148a011c6918007000a05e41c1835b2cc20ac447888f5212221f453980471072003400d834e801b000c41c810d078e06640069241022e09cc0288232801b06641e3810d007213fc0a387630d6a20f2003c0171376011c0028179012a2914007838306b60ac453992bb005a288434182b4800b29f4002800f196227ca002c209004a29f40028007001a005c4dd400594ea005c4dd804706f629141ab8311000a29fc1b68a0a804b03a400bc02514fa005c4f9923500690096019802f001e00dc02180248067003c00b804f006627cc02a8d0e806700cc58d92351819015602388a9133a29f41b39317006624c458d404f805e076c0278001024e015444f90892b2229fa02ac01714e6343c4f9404f805e043407f8024802f005c007403f80e629ca01ec04706060d32017c1631a45005e01a816302f20654017803f008e000c00b801102f500be0bc802e806f066402b401f806a26d452889ed003e5052015c371074a02a40ae9291009e01540d885250079005e190810d002200aa006c00d002d00a60148036802b003400a402f801a00ba02bc0290711) (ReplayFast.packedGroup 3 0x2a404d811f049210bc419853f006a186c31087d30eaa1d6c00b8053087e0c7c23f8015008a40347f88fe70036007401386350b1a3efa009c029001a007c3e98012803f29f401680090046066400f402d84aa0012014c00504aa00240118a7f033227cc01289bb013229141c28359075e23c4a598a72803f00940238035003e00a419e89b3246a27aa014c035137a48d44fa400d804a001412a8009137629141ac8023000a011c1248a7525220102005c15d000900260018011004a002401680288013011c0168035007a0c145398047005a002c01a803d05de29d4148800f02ba13540068073034611f40048e4103ee))) (q (ReplayFast.packedGroup 2 0x2401181990056047c37d83e11e4602f410d4013800a000c012800d04aa0024011824914ea066453f8301148a01ac023400d9962002e0028003001a00a400980bb0cda00b40048023049210bc0cc800b034201fc1ca84912ab200841a8400b801600940028003001a00a400980bb0cda008c0048199005a) (q (ReplayFast.packedGroup 1 0xc004810d000200d41688006800300140018047001204340008181006a0a441908019090600440264009800a000c0128047001a004c53e800b04aa) (ReplayFast.packedGroup 0 0x7804700120434000800305de0c1401f8a748007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37545 : (runProg 6 (evenMask 217) (s37545,get4 s37545 0) p37545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h64 h72 h76 h80 h84 h88 h103 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4089 u12 12) u39 39) u76 76) u103 103)
  have u81 := (R (R (R (R Z4090 u12 12) u39 39) u76 76) u103 103)
  have u33 := (R (R (R (R Z4091 u12 12) u39 39) u76 76) u103 103)
  have u97 := (R (R (R (R Z4092 u12 12) u39 39) u76 76) u103 103)
  have u8 := (R (R (R (R (R Z4743 u12 12) u39 39) u72 72) u76 76) u103 103)
  have u20 := (R (R (R (R (R Z4944 u12 12) u39 39) u76 76) u84 84) u103 103)
  have good : Claims4 f s37545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3073 u64 64),Z7716,(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,Z5798,Z1820,Z1820⟩,⟨(R (R Z2461 u16 16) u64 64),Z6801,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3339,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1962,Z6070,Z1962,Z1962⟩,⟨(R u20 Z2643 20),Z6954,(R u20 Z2643 20),(R u20 Z2643 20)⟩⟩,⟨⟨Z478,Z3635,Z478,Z478⟩,⟨(R u20 Z1415 20),(R (R Z5435 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2187,Z6386,Z2187,Z2187⟩,⟨Z2792,Z7174,Z2792,Z2792⟩⟩,⟨⟨(R u80 Z755 80),Z3854,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),Z5639,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2302 45),Z6616,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2975,(R (R Z7521 u64 64) u128 128),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3101 u128 128),(R (R Z7747 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u88 Z1132 88),(R (R (R (R Z4983 u12 12) u39 39) u76 76) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1836,(R (R Z5837 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u113 Z2515 113),Z6836,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z272,Z3452,Z272,Z272⟩,⟨Z1343,(R (R Z5056 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u8 Z2045 8),Z6160,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2678 u84 84),Z7017,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z509 u76 76),Z3710,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5486 u39 39) u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2223,Z6436,Z2223,Z2223⟩,⟨(R Z2838 u103 103),(R (R Z7282 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z883,Z3881,Z883,Z883⟩,⟨(R u93 Z1593 93),Z5689,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),(R (R Z6652 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2994,(R (R Z7551 u64 64) u128 128),Z2994,Z2994⟩⟩⟩,⟨⟨⟨Z88,(R Z3182 u64 64),(R (R Z7781 u64 64) u128 128),Z88⟩,⟨(R Z1173 u24 24),(R (R Z5002 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1858,Z5978,Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z6857,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3500,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1368,(R (R Z5168 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2110 109),Z6216,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2749,Z7082,Z2749,Z2749⟩⟩,⟨⟨Z555,Z3764,Z555,Z555⟩,⟨(R u93 Z1491 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2243,Z6518,Z2243,Z2243⟩,⟨(R u88 Z2876 88),Z7344,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4916 u12 12) u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1735 u33 33),(R (R Z5731 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u45 Z2339 45),Z6704,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3028,(R (R Z7596 u64 64) u128 128),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3260 u128 128),(R (R Z7817 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u88 Z1236 88),(R (R Z5019 u12 12) u76 76),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z1917 109),Z6016,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),Z6885,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3575,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1396,Z5232,Z1396,Z1396⟩,⟨Z2158,Z6288,Z2158,Z2158⟩,⟨Z2773,Z7122,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3820,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5606,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2271,Z6564,Z2271,Z2271⟩,⟨Z2942,(R (R Z7391 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4934 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5770,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u45 Z2394 45),Z6750,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3047,Z7689,Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3080,(R (R Z7726 u64 64) u128 128),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1095,(R (R Z4970 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1824,(R (R Z5819 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u80 Z2479 80),Z6808,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3393,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,(R (R Z5041 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1968,Z6084,Z1968,Z1968⟩,⟨(R u20 Z2647 20),Z6962,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z484,Z3644,Z484,Z484⟩,⟨(R u20 Z1422 20),Z5452,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2198,Z6408,Z2198,Z2198⟩,⟨Z2809,Z7205,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z759 80),Z3863,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1565 29),Z5653,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2306 45),(R (R Z6627 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2982,Z7526,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 (R u29 Z3115 29) 45),Z7754,(R u1 Z45 1)⟩,⟨(R u88 Z1136 88),(R (R Z4989 u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1846,Z5857,Z1846,Z1846⟩,⟨(R u49 Z2524 49),Z6840,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3458,Z290,Z290⟩,⟨Z1347,Z5101,Z1347,Z1347⟩,⟨(R u8 Z2050 8),Z6178,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u113 Z2708 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z525,Z3726,Z525,Z525⟩,⟨(R u29 Z1470 29),Z5499,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,(R (R Z6448 u64 64) u128 128),Z2230,Z2230⟩,⟨Z2843,Z7310,Z2843,Z2843⟩⟩,⟨⟨Z900,Z3886,Z900,Z900⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5709 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2326 109),Z6668,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2998,(R (R Z7556 u64 64) u128 128),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3207 u128 128),(R (R Z7796 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u88 Z1179 88),(R (R Z5006 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1862,Z5990,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6863,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3510,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1381,Z5174,Z1381,Z1381⟩,⟨(R u109 Z2122 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2754,Z7088,Z2754,Z2754⟩⟩,⟨⟨(R Z559 u76 76),Z3773,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2248,Z6528,Z2248,Z2248⟩,⟨(R u88 Z2885 88),Z7348,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z954,(R (R Z4920 u12 12) u76 76),Z954,Z954⟩,⟨Z1750,Z5743,Z1750,Z1750⟩,⟨(R u109 Z2359 109),Z6718,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3032,(R (R Z7604 u64 64) u128 128),Z3032,Z3032⟩⟩⟩,⟨⟨⟨Z139,Z3318,(R (R Z7829 u64 64) u128 128),Z139⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5023 u12 12) u76 76),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1930,(R (R Z6028 u64 64) u128 128),Z1930,Z1930⟩,⟨(R u113 Z2604 113),Z6903,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3594,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1403,Z5255,Z1403,Z1403⟩,⟨Z2171,Z6352,Z2171,Z2171⟩,⟨Z2777,Z7139,Z2777,Z2777⟩⟩,⟨⟨(R Z695 u16 16),Z3827,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),Z5611,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2279,Z6580,Z2279,Z2279⟩,⟨Z2953,Z7491,Z2953,Z2953⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4953 u12 12) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5775,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u109 Z2411 109),Z6765,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3051,Z7698,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3087,Z7733,(R u65 Z24 65)⟩,⟨(R Z1118 u24 24),(R (R Z4975 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1828,(R (R Z5823 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2492 49),Z6813,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3401,Z247,Z247⟩,⟨Z1329,(R (R Z5046 u12 12) u76 76),Z1329,Z1329⟩,⟨Z1973,(R (R Z6100 u64 64) u128 128),Z1973,Z1973⟩,⟨Z2662,Z6985,Z2662,Z2662⟩⟩,⟨⟨Z495,Z3651,Z495,Z495⟩,⟨(R u20 Z1431 20),(R (R Z5465 u39 39) u103 103),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨Z2818,Z7210,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z813 80),Z3873,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1569 29),Z5666,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2314 109),Z6636,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2986,Z7533,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 (R u93 Z3141 93) 109),(R (R Z7765 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1140,(R (R Z4993 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1850,Z5956,Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z6846,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3464,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1353,Z5141,Z1353,Z1353⟩,⟨Z2070,Z6190,Z2070,Z2070⟩,⟨(R u113 Z2720 113),Z7057,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3737,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1483 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2235,Z6500,Z2235,Z2235⟩,⟨(R (R Z2864 u24 24) u64 64),Z7315,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z927,(R (R Z4908 u12 12) u76 76),Z927,Z927⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5715,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2331 45),Z6680,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3006,Z7578,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3232 u64 64),(R (R Z7802 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u88 Z1183 88),(R (R Z5010 u12 12) u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1866,Z5998,Z1866,Z1866⟩,⟨Z2575,Z6869,Z2575,Z2575⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3533,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1388,Z5192,Z1388,Z1388⟩,⟨Z2144,Z6250,Z2144,Z2144⟩,⟨Z2762,Z7093,Z2762,Z2762⟩⟩,⟨⟨(R Z563 u76 76),Z3795,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2256,Z6542,Z2256,Z2256⟩,⟨(R u49 Z2908 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z981,(R (R Z4925 u12 12) u76 76),Z981,Z981⟩,⟨Z1758,Z5757,Z1758,Z1758⟩,⟨(R u109 Z2363 109),Z6725,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3037,Z7612,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3324,(R (R Z7841 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1255 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,Z6040,Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z6926,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3615,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R (R Z5288 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2178,Z6364,Z2178,Z2178⟩,⟨Z2781,(R (R Z7151 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u80 Z711 80),Z3835,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1531 93),Z5616,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2290 u76 76),Z6596,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2964,Z7496,Z2964,Z2964⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z4957 u12 12) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1811,Z5785,Z1811,Z1811⟩,⟨(R u109 Z2424 109),Z6772,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3056,(R (R Z7704 u64 64) u128 128),Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3094,Z7741,Z35⟩,⟨(R u88 Z1124 88),(R (R Z4979 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1832,(R (R Z5832 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2507 113),Z6831,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3422,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1336,(R (R Z5052 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2030,Z6132,Z2030,Z2030⟩,⟨Z2671,Z7009,Z2671,Z2671⟩⟩,⟨⟨Z505,Z3689,Z505,Z505⟩,⟨Z1452,Z5477,Z1452,Z1452⟩,⟨Z2218,Z6426,Z2218,Z2218⟩,⟨Z2831,(R (R Z7247 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3877,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1583 93),Z5679,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2318 109),Z6648,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,(R (R Z7538 u64 64) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3158,Z7774,(R u65 Z69 65)⟩,⟨(R Z1169 u24 24),(R (R Z4998 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,Z5964,Z1854,Z1854⟩,⟨(R u49 Z2532 49),Z6850,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z3491,Z298,Z298⟩,⟨Z1357,Z5158,Z1357,Z1357⟩,⟨(R (R Z2080 u72 72) u103 103),Z6204,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2742,Z7062,Z2742,Z2742⟩⟩,⟨⟨(R Z537 u12 12),Z3760,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1487 93),Z5539,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2239,Z6508,Z2239,Z2239⟩,⟨Z2869,Z7321,Z2869,Z2869⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z4912 u12 12) u76 76),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1712,(R (R Z5725 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u45 Z2335 45),Z6692,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3017,Z7582,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3254,Z7809,(R u65 Z117 65)⟩,⟨Z1193,(R (R Z5014 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1870,Z6006,Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z6875,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3542,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1392,Z5223,Z1392,Z1392⟩,⟨Z2152,Z6272,Z2152,Z2152⟩,⟨Z2769,Z7101,Z2769,Z2769⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3811,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2267 u12 12),Z6552,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u113 Z2928 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (R (R Z4929 u12 12) u39 39) u76 76) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),(R (R Z5765 u39 39) u103 103),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2382,Z6735,Z2382,Z2382⟩,⟨Z3043,(R (R Z7622 u64 64) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3331,(R (R Z7852 u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5032 u12 12) u39 39) u76 76) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1953,Z6052,Z1953,Z1953⟩,⟨Z2626,Z6949,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z452 65),Z3619,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,Z5302,Z1411,Z1411⟩,⟨Z2183,Z6374,Z2183,Z2183⟩,⟨Z2785,(R (R Z7157 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z724,Z3847,Z724,Z724⟩,⟨(R u93 Z1535 93),(R (R Z5629 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2294 u76 76),Z6604,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2969,Z7515,Z2969,Z2969⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4962 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1815 u97 97),(R (R Z5792 u39 39) u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2457 u16 16),Z6793,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3066,Z7708,Z3066,Z3066⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3075 u64 64),(R (R Z7717 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u93 Z1082 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5800,Z1821,Z1821⟩,⟨(R u80 Z2468 80),Z6804,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3341,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1304 u81 81),(R (R Z5038 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1963,Z6072,Z1963,Z1963⟩,⟨(R u20 Z2644 20),Z6955,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R Z480 u12 12),Z3637,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1417,Z5436,Z1417,Z1417⟩,⟨Z2188,(R (R Z6398 u64 64) u128 128),Z2188,Z2188⟩,⟨Z2796,(R (R Z7187 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u80 Z756 80),Z3855,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1556 29),Z5641,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2303 45),Z6620,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2976,Z7522,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3102,Z7748,(R u1 Z42 1)⟩,⟨(R u88 Z1133 88),(R (R Z4984 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1837,Z5840,Z1837,Z1837⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6837,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z281,Z3454,Z281,Z281⟩,⟨Z1344,Z5070,Z1344,Z1344⟩,⟨(R u8 Z2046 8),(R (R Z6166 u64 64) u128 128),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2679 u84 84),(R (R Z7021 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z510,Z3715,Z510,Z510⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5487 u39 39) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2224,Z6440,Z2224,Z2224⟩,⟨(R Z2839 u103 103),(R (R Z7291 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u20 Z894 20),Z3882,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1594 93),Z5698,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2323 109),Z6656,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2995,Z7552,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3202,(R (R Z7786 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u88 Z1175 88),(R (R Z5003 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1859,Z5980,Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z6858,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3501,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1369,(R (R Z5169 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2115 109),Z6218,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2750,Z7084,Z2750,Z2750⟩⟩,⟨⟨Z556,Z3765,Z556,Z556⟩,⟨(R u93 Z1492 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2244,Z6520,Z2244,Z2244⟩,⟨Z2878,Z7345,Z2878,Z2878⟩⟩,⟨⟨(R u20 Z942 20),(R (R Z4917 u12 12) u76 76),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1736 u33 33),Z5734,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2356 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3029,Z7597,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3261 u128 128),Z7818,(R u65 Z128 65)⟩,⟨(R u88 Z1242 88),(R (R Z5020 u12 12) u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6020,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),Z6887,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3577,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1400,Z5233,Z1400,Z1400⟩,⟨Z2159,(R (R Z6290 u64 64) u128 128),Z2159,Z2159⟩,⟨Z2774,(R (R Z7127 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z671,Z3821,Z671,Z671⟩,⟨(R u29 Z1508 29),Z5608,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2273,(R (R Z6568 u64 64) u128 128),Z2273,Z2273⟩,⟨Z2946,(R (R Z7394 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4935 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5771,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u45 Z2395 45),Z6751,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3048,Z7690,Z3048,Z3048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3081,(R (R Z7729 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1114,(R (R (R (R Z4971 u12 12) u39 39) u76 76) u103 103),Z1114,Z1114⟩,⟨Z1825,(R (R Z5820 u39 39) u103 103),Z1825,Z1825⟩,⟨(R Z2482 u128 128),Z6810,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3395,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,(R (R Z5043 u12 12) u76 76),Z1322,Z1322⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨Z2649,Z6964,Z2649,Z2649⟩⟩,⟨⟨(R Z485 u12 12),Z3645,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u20 Z1424 20),Z5454,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2199,Z6410,Z2199,Z2199⟩,⟨(R Z2810 u39 39),Z7206,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z776,Z3864,Z776,Z776⟩,⟨(R u29 Z1566 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2307 45),(R (R Z6628 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2983,Z7527,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 (R u29 Z3121 29) 45),Z7757,(R u65 Z62 65)⟩,⟨(R u88 Z1137 88),(R (R Z4990 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1847,Z5860,Z1847,Z1847⟩,⟨(R u49 Z2525 49),Z6841,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,Z3460,Z291,Z291⟩,⟨Z1348,Z5120,Z1348,Z1348⟩,⟨(R Z2051 u39 39),Z6180,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2713 113),Z7039,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z529,Z3729,Z529,Z529⟩,⟨(R u29 Z1471 29),Z5505,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,Z6494,Z2231,Z2231⟩,⟨Z2846,Z7311,Z2846,Z2846⟩⟩,⟨⟨Z901,(R (R Z4904 u12 12) u76 76),Z901,Z901⟩,⟨(R (R Z1628 u24 24) u64 64),Z5710,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2328 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2999,(R (R Z7560 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3208 u128 128),Z7797,(R u1 Z100 1)⟩,⟨(R u88 Z1180 88),(R (R Z5007 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1863,Z5992,Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6864,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z3527,Z340,Z340⟩,⟨Z1382,Z5176,Z1382,Z1382⟩,⟨(R u109 Z2128 109),Z6238,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2755,Z7089,Z2755,Z2755⟩⟩,⟨⟨(R Z560 u76 76),Z3774,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2250,(R (R Z6530 u64 64) u128 128),Z2250,Z2250⟩,⟨(R Z2887 u128 128),Z7349,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z4922 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1751,Z5750,Z1751,Z1751⟩,⟨(R u109 Z2360 109),Z6720,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3033,Z7606,Z3033,Z3033⟩⟩⟩,⟨⟨⟨Z141,Z3319,(R (R Z7831 u64 64) u128 128),Z141⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R Z5025 u12 12) u76 76),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨(R u113 Z2605 113),Z6906,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3595,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,Z5276,Z1404,Z1404⟩,⟨Z2172,Z6358,Z2172,Z2172⟩,⟨Z2778,Z7143,Z2778,Z2778⟩⟩,⟨⟨Z696,Z3829,Z696,Z696⟩,⟨(R u93 Z1528 93),Z5613,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2280,Z6584,Z2280,Z2280⟩,⟨Z2958,Z7492,Z2958,Z2958⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4954 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1799,Z5778,Z1799,Z1799⟩,⟨(R u109 Z2412 109),Z6766,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3052,Z7699,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3088,Z7734,(R u65 Z25 65)⟩,⟨(R Z1119 u24 24),(R (R Z4976 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1829,(R (R Z5824 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u49 Z2499 49),Z6816,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3412,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1330,(R (R Z5047 u12 12) u76 76),Z1330,Z1330⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨Z2665,(R (R Z6991 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z502,Z3665,Z502,Z502⟩,⟨Z1440,Z5466,Z1440,Z1440⟩,⟨Z2209,Z6420,Z2209,Z2209⟩,⟨Z2820,(R (R Z7214 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z819 80),Z3874,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1580 93),Z5668,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),Z6638,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,Z7534,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 (R u93 Z3147 93) 109),(R (R Z7767 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1146,(R (R (R (R Z4994 u12 12) u39 39) u76 76) u103 103),Z1146,Z1146⟩,⟨Z1851,Z5958,Z1851,Z1851⟩,⟨(R u49 Z2529 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3465,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1354,(R (R Z5149 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2073,Z6192,Z2073,Z2073⟩,⟨Z2731,Z7059,Z2731,Z2731⟩⟩,⟨⟨(R Z534 u12 12),Z3756,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1484 93),Z5521,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2236,Z6502,Z2236,Z2236⟩,⟨(R (R Z2865 u24 24) u64 64),Z7317,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z929,(R (R Z4909 u12 12) u76 76),Z929,Z929⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5717 u39 39) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2332 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3009,Z7579,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3233 u64 64),Z7806,(R u1 Z104 1)⟩,⟨(R u88 Z1184 88),(R (R Z5011 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1867,Z6000,Z1867,Z1867⟩,⟨(R u49 Z2576 49),Z6872,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3534,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1389,(R (R Z5214 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2145,Z6252,Z2145,Z2145⟩,⟨Z2763,(R (R Z7094 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z564,Z3797,Z564,Z564⟩,⟨Z1500,Z5591,Z1500,Z1500⟩,⟨Z2259,Z6544,Z2259,Z2259⟩,⟨Z2916,(R (R Z7369 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z982,(R (R Z4926 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1759 u97 97),Z5760,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u109 Z2364 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3038,(R (R Z7617 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3325,(R (R Z7842 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1260 29),(R (R (R (R Z5029 u12 12) u39 39) u76 76) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1943,Z6046,Z1943,Z1943⟩,⟨(R u113 Z2615 113),(R (R Z6931 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3616,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,(R (R Z5289 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2179,Z6366,Z2179,Z2179⟩,⟨Z2782,Z7152,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z712 80),Z3842,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1532 93),Z5621,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2291 u76 76),(R (R Z6598 u64 64) u128 128),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2965,(R (R Z7500 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R (R u20 Z1015 20) u24 24),(R (R (R (R Z4958 u12 12) u39 39) u76 76) u103 103),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5786,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2433 u103 103),Z6773,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3060,Z7705,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3098,Z7742,(R u1 Z36 1)⟩,⟨(R u88 Z1125 88),(R (R Z4980 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1833,(R (R Z5834 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2508 113),Z6832,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3424,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1337,(R (R Z5053 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2041,Z6138,Z2041,Z2041⟩,⟨Z2675,Z7010,Z2675,Z2675⟩⟩,⟨⟨(R Z506 u76 76),Z3690,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5481 u39 39) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2219,Z6428,Z2219,Z2219⟩,⟨(R Z2834 u103 103),(R (R Z7271 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3878,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2319 109),(R (R Z6649 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,(R (R Z7545 u64 64) u128 128),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3179 u64 64),(R (R Z7775 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R Z1170 u24 24),(R (R Z4999 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1855,Z5968,Z1855,Z1855⟩,⟨(R u113 Z2549 113),Z6854,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3493,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1358,Z5163,Z1358,Z1358⟩,⟨(R (R Z2081 u72 72) u103 103),Z6208,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2743,Z7063,Z2743,Z2743⟩⟩,⟨⟨Z550,Z3761,Z550,Z550⟩,⟨(R u93 Z1488 93),Z5540,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2240,Z6510,Z2240,Z2240⟩,⟨(R u88 Z2870 88),Z7326,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z4913 u12 12) u39 39) u76 76) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1723,(R (R Z5728 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u45 Z2336 45),Z6694,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3018,Z7583,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3255,(R (R Z7811 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1200,(R (R Z5015 u12 12) u76 76),Z1200,Z1200⟩,⟨(R (R Z1894 u33 33) u39 39),Z6008,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3564,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1393,Z5226,Z1393,Z1393⟩,⟨Z2154,Z6276,Z2154,Z2154⟩,⟨Z2770,(R (R Z7106 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3813,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),Z5601,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2268 u12 12),Z6554,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u113 Z2933 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z4930 u12 12) u76 76),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),(R (R Z5766 u39 39) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u45 Z2383 45),Z6737,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3044,(R (R Z7626 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3333,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5033 u12 12) u39 39) u76 76) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,Z6058,Z1956,Z1956⟩,⟨Z2628,Z6950,Z2628,Z2628⟩⟩,⟨⟨Z455,Z3620,Z455,Z455⟩,⟨Z1412,Z5307,Z1412,Z1412⟩,⟨Z2184,Z6375,Z2184,Z2184⟩,⟨Z2786,Z7158,Z2786,Z2786⟩⟩,⟨⟨(R Z745 u16 16),Z3848,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2297 45),Z6606,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2970,Z7516,Z2970,Z2970⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5793 u39 39) u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6795,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3067,Z7710,Z3067,Z3067⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3077 u64 64),Z7718,(R u1 Z9 1)⟩,⟨(R u93 Z1083 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5801,Z1822,Z1822⟩,⟨(R u80 Z2470 80),(R (R Z6805 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3375,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R (R Z5039 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1966,Z6074,Z1966,Z1966⟩,⟨Z2645,Z6956,Z2645,Z2645⟩⟩,⟨⟨(R Z482 u12 12),Z3639,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u20 Z1418 20),Z5441,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2189,(R (R Z6400 u64 64) u128 128),Z2189,Z2189⟩,⟨Z2802,Z7202,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z757 80),Z3860,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1557 29),Z5643,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2304 45),Z6624,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2978,Z7524,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3103 u128 128),Z7749,(R u1 Z43 1)⟩,⟨(R u88 Z1134 88),(R (R Z4987 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1838,Z5847,Z1838,Z1838⟩,⟨Z2522,(R (R Z6838 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z282,Z3455,Z282,Z282⟩,⟨Z1345,(R (R Z5094 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u8 Z2048 8),(R (R Z6168 u64 64) u128 128),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2680 u84 84),Z7022,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z511 u76 76),Z3716,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5490,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2225,Z6444,Z2225,Z2225⟩,⟨Z2840,Z7307,Z2840,Z2840⟩⟩,⟨⟨(R u20 Z896 20),Z3884,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1595 93),Z5703,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2324 109),Z6660,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2996,Z7554,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3205 u128 128),(R (R Z7790 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u88 Z1177 88),(R (R (R (R Z5004 u12 12) u39 39) u76 76) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1860,Z5986,Z1860,Z1860⟩,⟨(R u113 Z2554 113),Z6861,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3503,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1370,(R (R Z5170 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2116 109),Z6220,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2751,Z7085,Z2751,Z2751⟩⟩,⟨⟨Z557,Z3767,Z557,Z557⟩,⟨(R u93 Z1493 93),(R (R Z5562 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2245,Z6524,Z2245,Z2245⟩,⟨(R u88 Z2879 88),Z7346,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u20 Z943 20),(R (R Z4918 u12 12) u76 76),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1737 u33 33),Z5735,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2357 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3030,Z7599,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3263,(R (R Z7822 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R (R (R Z5021 u12 12) u39 39) u76 76) u103 103),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1924,Z6024,Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z6890,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3589,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1401,Z5234,Z1401,Z1401⟩,⟨Z2164,(R (R Z6292 u64 64) u128 128),Z2164,Z2164⟩,⟨Z2775,(R (R Z7136 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z692 u16 16),Z3823,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2274,Z6572,Z2274,Z2274⟩,⟨Z2947,(R (R Z7397 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4936 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5772,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u45 Z2398 45),Z6753,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3049,Z7691,Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3082,(R (R Z7731 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z1116 u24 24),(R (R Z4972 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1826,(R (R Z5821 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u49 Z2490 49),Z6811,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3397,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1323,(R (R Z5044 u12 12) u76 76),Z1323,Z1323⟩,⟨Z1971,Z6094,Z1971,Z1971⟩,⟨Z2659,(R (R Z6970 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z491,Z3647,Z491,Z491⟩,⟨Z1426,(R (R Z5456 u39 39) u103 103),Z1426,Z1426⟩,⟨Z2203,Z6412,Z2203,Z2203⟩,⟨Z2815,Z7208,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z806 80),Z3866,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1567 29),Z5660,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2312 45),Z6630,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2984,(R (R Z7530 u64 64) u128 128),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 (R u29 Z3124 29) 45),(R (R Z7758 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1138,(R (R Z4991 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1848,Z5869,Z1848,Z1848⟩,⟨(R u49 Z2526 49),Z6842,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3462,Z292,Z292⟩,⟨Z1349,Z5138,Z1349,Z1349⟩,⟨Z2067,Z6182,Z2067,Z2067⟩,⟨(R u113 Z2714 113),Z7054,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z530,Z3733,Z530,Z530⟩,⟨(R u29 Z1474 29),Z5508,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2232,Z6496,Z2232,Z2232⟩,⟨Z2852,Z7313,Z2852,Z2852⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4906 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5713,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2329,(R (R Z6672 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3000,(R (R Z7563 u64 64) u128 128),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3209,Z7798,(R u1 Z101 1)⟩,⟨(R u88 Z1181 88),(R (R Z5008 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1864,Z5994,Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z6867,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z3528,Z343,Z343⟩,⟨Z1383,Z5177,Z1383,Z1383⟩,⟨(R Z2133 u97 97),Z6242,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2757,Z7091,Z2757,Z2757⟩⟩,⟨⟨(R Z561 u76 76),Z3793,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),Z5587,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2253,(R (R Z6532 u64 64) u128 128),Z2253,Z2253⟩,⟨Z2893,Z7351,Z2893,Z2893⟩⟩,⟨⟨Z979,(R (R Z4923 u12 12) u76 76),Z979,Z979⟩,⟨Z1755,(R (R Z5753 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u109 Z2361 109),Z6723,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3034,Z7607,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3320,(R (R Z7832 u64 64) u128 128),(R u20 Z157 20)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z5026 u12 12) u76 76),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1936,Z6032,Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z6918,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z429,Z3613,Z429,Z429⟩,⟨Z1405,Z5282,Z1405,Z1405⟩,⟨Z2176,Z6360,Z2176,Z2176⟩,⟨Z2779,Z7146,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z708 80),Z3830,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1529 93),Z5614,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2282,Z6588,Z2282,Z2282⟩,⟨Z2959,Z7494,Z2959,Z2959⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4955 u12 12) u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1800,Z5780,Z1800,Z1800⟩,⟨(R u109 Z2420 109),Z6768,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3054,Z7702,Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3092,Z7735,(R u65 Z28 65)⟩,⟨(R Z1121 u24 24),(R (R Z4977 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1830,(R (R Z5825 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6817 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3413,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1333,(R (R Z5050 u12 12) u76 76),Z1333,Z1333⟩,⟨Z1975,Z6120,Z1975,Z1975⟩,⟨Z2666,(R (R Z7000 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z503,Z3668,Z503,Z503⟩,⟨Z1443,Z5469,Z1443,Z1443⟩,⟨Z2212,Z6422,Z2212,Z2212⟩,⟨Z2822,Z7216,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3875,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1581 93),Z5669,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2316 109),Z6640,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2988,Z7536,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 (R u93 Z3150 93) 109),Z7769,(R u65 Z67 65)⟩,⟨Z1148,(R (R Z4995 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1852,Z5960,Z1852,Z1852⟩,⟨(R u49 Z2530 49),Z6848,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3488,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1355,Z5153,Z1355,Z1355⟩,⟨(R (R Z2078 u72 72) u103 103),Z6196,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2734,Z7060,Z2734,Z2734⟩⟩,⟨⟨(R Z535 u12 12),Z3758,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2237,Z6504,Z2237,Z2237⟩,⟨(R (R Z2866 u24 24) u64 64),Z7318,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z4910 u12 12) u76 76),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5718,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2333 45),(R (R Z6688 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3011,Z7580,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3234 u64 64),(R (R Z7807 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1186,(R (R Z5012 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1868,Z6002,Z1868,Z1868⟩,⟨(R u49 Z2577 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3536,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1390,Z5219,Z1390,Z1390⟩,⟨Z2150,Z6256,Z2150,Z2150⟩,⟨Z2764,Z7098,Z2764,Z2764⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3799,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5596,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2265 u12 12),Z6546,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u113 Z2921 113),Z7371,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z4927 u12 12) u76 76),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),(R (R Z5761 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u109 Z2365 109),Z6732,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3041,Z7618,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3326,(R (R Z7847 u64 64) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1261 29),(R (R (R (R Z5030 u12 12) u39 39) u76 76) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1948,Z6048,Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z6946,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3617,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z5290 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2180,Z6368,Z2180,Z2180⟩,⟨Z2783,Z7153,Z2783,Z2783⟩⟩,⟨⟨Z714,Z3843,Z714,Z714⟩,⟨(R u93 Z1533 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2292 u76 76),(R (R Z6600 u64 64) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2967,Z7512,Z2967,Z2967⟩⟩,⟨⟨Z1042,(R (R Z4959 u12 12) u76 76),Z1042,Z1042⟩,⟨(R (R Z1813 u97 97) u103 103),Z5787,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2435,Z6774,Z2435,Z2435⟩,⟨Z3061,Z7706,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3099 u128 128),Z7743,(R u1 Z39 1)⟩,⟨Z1127,(R (R Z4981 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1834,(R (R Z5835 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2511 113),Z6833,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3427,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1341,(R (R Z5054 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u8 Z2043 8),Z6144,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2676 u84 84),(R (R Z7015 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z507 u76 76),Z3691,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1461 u84 84),(R (R Z5484 u39 39) u103 103),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2220,Z6432,Z2220,Z2220⟩,⟨(R Z2836 u103 103),(R (R Z7277 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3879,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5684 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2320 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2992,Z7546,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3180 u64 64),Z7776,(R u65 Z71 65)⟩,⟨(R Z1171 u24 24),(R (R Z5000 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1856,Z5974,Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3495,Z300,Z300⟩,⟨Z1359,Z5164,Z1359,Z1359⟩,⟨(R Z2082 u72 72),Z6210,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2745,Z7066,Z2745,Z2745⟩⟩,⟨⟨Z551,Z3762,Z551,Z551⟩,⟨(R u93 Z1489 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨Z2872,(R (R Z7331 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4914 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1733 u33 33),(R (R Z5729 u39 39) u103 103),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u45 Z2337 45),Z6696,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3023,Z7585,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3258 u128 128),(R (R Z7814 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u88 Z1229 88),(R (R Z5017 u12 12) u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1905 109),Z6012,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3566,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1394,(R (R Z5227 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2156,Z6280,Z2156,Z2156⟩,⟨Z2771,Z7120,Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3814,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5604,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2269,Z6556,Z2269,Z2269⟩,⟨(R u113 Z2934 113),Z7383,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4931 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1765,(R (R Z5767 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u45 Z2385 45),Z6742,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3045,(R (R Z7629 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3335,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5034 u12 12) u39 39) u76 76) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z6060,Z1957,Z1957⟩,⟨Z2633,Z6952,Z2633,Z2633⟩⟩,⟨⟨Z459,Z3632,Z459,Z459⟩,⟨Z1413,(R (R Z5423 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2185,Z6378,Z2185,Z2185⟩,⟨Z2787,(R (R Z7162 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z747 u16 16),Z3850,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z5634,Z1553,Z1553⟩,⟨(R u45 Z2298 45),Z6608,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2972,Z7517,Z2972,Z2972⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R (R Z5794 u39 39) u103 103),Z1818,Z1818⟩,⟨(R (R Z2459 u16 16) u64 64),Z6796,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3068,(R (R Z7711 u64 64) u128 128),Z3068,Z3068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3078 u64 64),(R (R Z7722 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z1091 u81 81),(R (R Z4969 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1823,Z5804,Z1823,Z1823⟩,⟨(R u80 Z2474 80),Z6807,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3385,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,(R (R Z5040 u12 12) u76 76),Z1316,Z1316⟩,⟨Z1967,Z6080,Z1967,Z1967⟩,⟨(R u20 Z2646 20),(R (R Z6958 u64 64) u128 128),(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨(R Z483 u12 12),Z3642,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1420,(R (R Z5446 u39 39) u103 103),Z1420,Z1420⟩,⟨Z2197,Z6406,Z2197,Z2197⟩,⟨Z2805,Z7204,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z758 80),Z3861,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),Z5652,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2305 45),(R (R Z6625 u64 64) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2979,Z7525,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3104 u128 128),(R (R Z7753 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u88 Z1135 88),(R (R Z4988 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1845,Z5852,Z1845,Z1845⟩,⟨(R u49 Z2523 49),Z6839,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z283,Z3456,Z283,Z283⟩,⟨Z1346,Z5099,Z1346,Z1346⟩,⟨(R u8 Z2049 8),Z6172,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u49 Z2682 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3719,Z512,Z512⟩,⟨(R u29 Z1468 29),Z5493,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,(R (R Z6446 u64 64) u128 128),Z2229,Z2229⟩,⟨Z2841,Z7309,Z2841,Z2841⟩⟩,⟨⟨(R u20 Z897 20),Z3885,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1606,Z5708,Z1606,Z1606⟩,⟨(R u109 Z2325 109),Z6664,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2997,Z7555,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3206 u128 128),(R (R Z7795 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u88 Z1178 88),(R (R Z5005 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1861,Z5988,Z1861,Z1861⟩,⟨(R u113 Z2555 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3506,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1380,(R (R Z5171 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z6224,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2752,Z7086,Z2752,Z2752⟩⟩,⟨⟨Z558,Z3769,Z558,Z558⟩,⟨(R u93 Z1494 93),(R (R Z5563 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2247,Z6526,Z2247,Z2247⟩,⟨(R u88 Z2882 88),Z7347,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u20 Z945 20),(R (R Z4919 u12 12) u76 76),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1749,Z5736,Z1749,Z1749⟩,⟨(R u109 Z2358 109),Z6717,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3031,Z7601,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,(R (R Z7826 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z5022 u12 12) u76 76),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1925,(R (R Z6026 u64 64) u128 128),Z1925,Z1925⟩,⟨(R u113 Z2603 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3591,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1402,Z5240,Z1402,Z1402⟩,⟨Z2170,Z6350,Z2170,Z2170⟩,⟨Z2776,Z7138,Z2776,Z2776⟩⟩,⟨⟨(R Z694 u16 16),Z3826,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),Z5610,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2276,Z6576,Z2276,Z2276⟩,⟨Z2952,Z7490,Z2952,Z2952⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4952 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1789 u33 33),Z5773,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u109 Z2409 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3050,(R (R Z7696 u64 64) u128 128),Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3086,(R (R Z7732 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z1117 u24 24),(R (R Z4973 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1827,(R (R Z5822 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u49 Z2491 49),Z6812,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z244,Z3399,Z244,Z244⟩,⟨Z1327,(R (R Z5045 u12 12) u76 76),Z1327,Z1327⟩,⟨Z1972,(R (R Z6098 u64 64) u128 128),Z1972,Z1972⟩,⟨Z2660,Z6984,Z2660,Z2660⟩⟩,⟨⟨Z492,Z3649,Z492,Z492⟩,⟨(R u20 Z1428 20),Z5460,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2205,Z6414,Z2205,Z2205⟩,⟨Z2817,Z7209,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z807 80),Z3868,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1568 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2313 109),Z6632,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,Z7532,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 (R u29 Z3125 29) 45),(R (R Z7762 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1139,(R (R Z4992 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1849,Z5954,Z1849,Z1849⟩,⟨(R u49 Z2527 49),Z6843,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3463,Z293,Z293⟩,⟨Z1350,(R (R Z5140 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2068,Z6184,Z2068,Z2068⟩,⟨(R u113 Z2719 113),Z7055,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z3735,Z531,Z531⟩,⟨(R u29 Z1477 29),Z5510,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2233,Z6498,Z2233,Z2233⟩,⟨(R (R Z2862 u24 24) u64 64),Z7314,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z926,(R (R Z4907 u12 12) u76 76),Z926,Z926⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5714,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2330 45),Z6676,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3005,(R (R Z7565 u64 64) u128 128),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3211,Z7801,(R u1 Z102 1)⟩,⟨(R u88 Z1182 88),(R (R Z5009 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1865,Z5996,Z1865,Z1865⟩,⟨Z2574,(R (R Z6868 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R Z347 u72 72),Z3531,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1386,Z5180,Z1386,Z1386⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨Z2759,Z7092,Z2759,Z2759⟩⟩,⟨⟨(R Z562 u76 76),Z3794,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),Z5588,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2254,Z6536,Z2254,Z2254⟩,⟨(R u49 Z2895 49),(R (R Z7352 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z980,(R (R Z4924 u12 12) u76 76),Z980,Z980⟩,⟨Z1756,Z5754,Z1756,Z1756⟩,⟨(R u109 Z2362 109),Z6724,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3035,(R (R Z7611 u64 64) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3323,Z7833,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1254,(R (R Z5027 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1937,Z6036,Z1937,Z1937⟩,⟨(R u113 Z2613 113),Z6919,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3614,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R (R Z5286 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2177,Z6362,Z2177,Z2177⟩,⟨Z2780,Z7147,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z710 80),Z3832,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1530 93),Z5615,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2285,Z6592,Z2285,Z2285⟩,⟨Z2962,Z7495,Z2962,Z2962⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4956 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1801,Z5783,Z1801,Z1801⟩,⟨(R u109 Z2421 109),Z6769,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3055,Z7703,Z3055,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3093,(R (R Z7740 u64 64) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 Z1122 88),(R (R Z4978 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1831,(R (R Z5827 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2506 113),Z6829,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3417,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1335,(R (R Z5051 u12 12) u76 76),Z1335,Z1335⟩,⟨Z1976,Z6126,Z1976,Z1976⟩,⟨Z2668,Z7003,Z2668,Z2668⟩⟩,⟨⟨Z504,Z3679,Z504,Z504⟩,⟨Z1446,Z5472,Z1446,Z1446⟩,⟨Z2217,Z6424,Z2217,Z2217⟩,⟨Z2828,Z7239,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3876,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1582 93),Z5671,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2317 109),Z6644,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,Z7537,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 (R u93 Z3151 93) 109),Z7770,(R u65 Z68 65)⟩,⟨Z1167,(R (R Z4996 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1853,Z5962,Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6849,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3489,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1356,Z5154,Z1356,Z1356⟩,⟨(R (R Z2079 u72 72) u103 103),Z6200,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2736,Z7061,Z2736,Z2736⟩⟩,⟨⟨(R Z536 u12 12),Z3759,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2238,Z6506,Z2238,Z2238⟩,⟨Z2867,(R (R Z7319 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z4911 u12 12) u76 76),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5721,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 Z2334 45),Z6690,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3016,Z7581,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3235 u64 64),Z7808,(R u65 Z116 65)⟩,⟨Z1190,(R (R (R (R Z5013 u12 12) u39 39) u76 76) u103 103),Z1190,Z1190⟩,⟨Z1869,Z6004,Z1869,Z1869⟩,⟨(R u49 Z2578 49),Z6874,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3540,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1391,Z5222,Z1391,Z1391⟩,⟨Z2151,Z6268,Z2151,Z2151⟩,⟨Z2768,Z7099,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3810,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5598,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2266 u12 12),Z6548,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u113 Z2927 113),Z7372,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z4928 u12 12) u76 76),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),(R (R Z5764 u39 39) u103 103),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2381,Z6734,Z2381,Z2381⟩,⟨Z3042,Z7621,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3327,(R (R Z7848 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5031 u12 12) u39 39) u76 76) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R u113 Z2617 113),Z6948,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3618,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5291 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2182,Z6373,Z2182,Z2182⟩,⟨Z2784,Z7156,Z2784,Z2784⟩⟩,⟨⟨Z722,Z3845,Z722,Z722⟩,⟨(R u93 Z1534 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2293 u76 76),Z6602,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2968,Z7513,Z2968,Z2968⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5789 u39 39) u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2456 u64 64),(R (R Z6778 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3062,Z7707,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3100 u128 128),Z7746,(R u1 Z40 1)⟩,⟨Z1128,(R (R Z4982 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1835,(R (R Z5836 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2512 113),Z6834,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3451,Z267,Z267⟩,⟨Z1342,(R (R Z5055 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2044,Z6152,Z2044,Z2044⟩,⟨(R Z2677 u84 84),Z7016,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z508 u76 76),Z3708,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1462 u76 76),(R (R Z5485 u39 39) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2222,Z6434,Z2222,Z2222⟩,⟨(R Z2837 u103 103),Z7278,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3880,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2321 109),(R (R Z6651 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2993,Z7547,Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z87,(R Z3181 u64 64),Z7780,Z87⟩,⟨(R Z1172 u24 24),(R (R Z5001 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1857,Z5976,Z1857,Z1857⟩,⟨(R u113 Z2551 113),Z6856,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3498,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1360,(R (R Z5165 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u45 Z2084 45),Z6212,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2748,(R (R Z7067 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z554,Z3763,Z554,Z554⟩,⟨(R u93 Z1490 93),Z5549,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2242,Z6516,Z2242,Z2242⟩,⟨(R u88 Z2873 88),Z7343,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z936,(R (R Z4915 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1734 u33 33),(R (R Z5730 u39 39) u103 103),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u45 Z2338 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3026,(R (R Z7587 u64 64) u128 128),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3259 u128 128),(R (R Z7816 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u88 Z1231 88),(R (R Z5018 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z1906 109),Z6014,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3572,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1395,Z5231,Z1395,Z1395⟩,⟨Z2157,Z6284,Z2157,Z2157⟩,⟨Z2772,Z7121,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3818,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5605,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2270,Z6560,Z2270,Z2270⟩,⟨(R u113 Z2939 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4933 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1773,Z5768,Z1773,Z1773⟩,⟨(R u45 Z2386 45),Z6743,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3046,(R (R Z7631 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3337,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5035 u12 12) u39 39) u76 76) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1960,Z6068,Z1960,Z1960⟩,⟨Z2639,Z6953,Z2639,Z2639⟩⟩,⟨⟨Z465,Z3633,Z465,Z465⟩,⟨Z1414,Z5433,Z1414,Z1414⟩,⟨Z2186,Z6380,Z2186,Z2186⟩,⟨Z2789,(R (R Z7169 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R Z748 u16 16),Z3852,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z5636,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2299 45),Z6612,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2973,Z7519,Z2973,Z2973⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,(R (R Z5795 u39 39) u103 103),Z1819,Z1819⟩,⟨(R (R Z2460 u16 16) u64 64),Z6799,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3072,Z7712,Z3072,Z3072⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37545 ok37545)
