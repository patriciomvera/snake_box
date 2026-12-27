import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s38347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1056865) (lf 7305793448880598712356) (lf 57349)) (node (lf 85835946946058649289785356) (lf 109961632350236) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228243487) (lf 1130517865075179532) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 9445480638052814864392) (lf 6241820701) (lf 6241820701))) (node (node (lf 13490004101) (lf 3211559) (lf 9076689904751377694788) (lf 13490004101)) (node (lf 7046897701) (lf 6715398563727063498796) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852041) (lf 1071941933532561430) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852597349) (lf 7969876222341210996748) (lf 7852597349) (lf 7852597349))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 1089971177462849682) (lf 9371765743541136310324) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085556937) (lf 1130522266074546232) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639757) (lf 8781587009179482718228) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615582834823) (lf 7379508360984463310872) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 1736788) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 1108013062084804712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041811574325428) (lf 1044936275599491104) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 8781587017975575740452) (lf 2483101701)) (node (lf 105014031999119) (lf 9371909845535072895004) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441222253529727008) (lf 936833944174329870) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 8523620447) (lf 7969885227341442498568) (lf 8523620447) (lf 8523620447))) (node (node (lf 42334217805837) (lf 3391803) (lf 9445804930211334963268) (lf 42334217805837)) (node (lf 11068532865973856059428) (lf 7822320301741961707564) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906181) (lf 138004682096672) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 1152999578522615822) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190509573) (lf 3375485) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573477) (lf 138550545711156) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 1130522266879852612) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438291503) (lf 7231862349700968775702) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 9298077831044803428376) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 138553498501216) (lf 516157) (lf 516157)) (node (lf 12691792317210304249880) (lf 1153059509691744372) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 135805189939383) (lf 1062958370958917664) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221798021) (lf 3326221) (lf 7231952430489609371686) (lf 13221798021)) (node (lf 10625756950164884652056) (lf 9371729702649489375262) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1026937276696404100) (lf 1130504671472320532) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 70925010214945) (lf 9003056017858387312648) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 95118293049477) (lf 3162439) (lf 8781695128555888640080) (lf 95118293049477)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656552321162) (lf 1062939682415673380) (lf 128656552321162) (lf 128656552321162)) (node (lf 15638257831) (lf 6051207677487115059220) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 7379400274593406222360) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 117659958689846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 1044943975603830854) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7315726417) (lf 8781541974282720559126) (lf 7315726417) (lf 7315726417))) (node (node (lf 48932092846101) (lf 138548666662936) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466523) (lf 828747552714588168) (lf 1466523) (lf 1466523)) (node (lf 1008925627771322520) (lf 7969669054559328321544) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 114852675792889672121417788) (lf 1062977062656868384) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 8781541992974418231352) (lf 13355786375)) (node (lf 100617059360903) (lf 112160789856286) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 1153059503249293332) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564942032) (lf 1107962482066194444) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11745353871) (lf 3277145) (lf 11745353871) (lf 11745353871)) (node (lf 16040452239) (lf 9298077843139431333934) (lf 16040452239) (lf 16040452239)) (node (lf 114912724033677) (lf 1130531060959739942) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 7305649324896429572116) (lf 1925227) (lf 1925227))) (node (node (lf 47832447000599) (lf 9297870665461944008728) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 139651399532616) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 1153059507275825232) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936101522781798484) (lf 1071946878649925664) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 119307280490633) (lf 9371720694350722990108) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 1098963530357309448) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 6789140484234552836104) (lf 1827019) (lf 1827019)) (node (lf 141304358953151) (lf 7969741127546529169444) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 155659) (lf 141304291885280) (lf 8781532974780047196196) (lf 155659)) (node (lf 103914386137229) (lf 8265060165114212745244) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 1130533258238197772) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 8707691939896383438856) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3326247) (lf 8781587035567761784900) (lf 1138699)) (node (lf 3154485291) (lf 9371729710346070769708) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 90170355646496) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 8707836057283482812428) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161207443) (lf 3195253) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412517) (lf 7822338320538517733428) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734856) (lf 1130533261190987832) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590573) (lf 9076861015148939018260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532435) (lf 100065759117336) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 1753174) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603593) (lf 1071986464089030764) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975031351) (lf 1153022668266995744) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 8560262117887677497380) (lf 4630618117)) (node (lf 999903581552459918) (lf 9372080982320913285148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940561512800755716) (lf 1130531059349127182) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8523603999) (lf 9076689871766028861448) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887797121271134789636) (lf 3408193) (lf 8560262136579375169606) (lf 9887797121271134789636)) (node (lf 11611234469) (lf 7822338316140471222316) (lf 11611234469) (lf 11611234469)) (node (lf 119311039013001) (lf 140747891277856) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986815079) (lf 7305649321597894688782) (lf 7986815079) (lf 7986815079))) (node (node (lf 83418980840614172431630340) (lf 3473789) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859493557) (lf 109963377180726) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632852) (lf 1130533261996294212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144045712696983726) (lf 8560027923010472411158) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48929945346069) (lf 123155503644696) (lf 48929945346069) (lf 48929945346069)) (node (lf 417835) (lf 1130480481410842632) (lf 417835) (lf 417835)) (node (lf 123709622509769) (lf 8781280757807751200776) (lf 123709622509769) (lf 123709622509769)) (node (lf 1112522164304265398) (lf 1153030364848504864) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543577607) (lf 3260687) (lf 8781478932684030279718) (lf 1543577607)) (node (lf 99517413499013) (lf 7527091324072197799966) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229558448218118) (lf 936833944576983060) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 106390194929471083827036192) (lf 9076870015751124008968) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 7527046286980775231620) (lf 3293511) (lf 8707908156658962727000) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 98967723868206) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 1153059504323035172) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 9445408587055846572052) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 7895909108658213191704) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 7822338331533634011208) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 1130534361642156102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657395038999380048) (lf 8707908120375079010326) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 48932092846089) (lf 7526983236581629083676) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056347) (lf 891797947497889800) (lf 2056347) (lf 2056347)) (node (lf 761883) (lf 747672307484590088) (lf 761883) (lf 761883)) (node (lf 141304224653501) (lf 1071986461069115424) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 8560262128882793775160) (lf 11208417415)) (node (lf 100067236438150) (lf 123155906297886) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729796874311) (lf 747682760361295894) (lf 57729796874311) (lf 57729796874311)) (node (lf 942181) (lf 7231862344203410636812) (lf 942181) (lf 942181))) (node (node (lf 14026924173) (lf 3318163) (lf 14026924173) (lf 14026924173)) (node (lf 131403384938639) (lf 1425454) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 1130534359494672422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 8707601874500905631764) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447049751) (lf 7895981166252251250712) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 138552156323916) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 1130533263338471512) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576213) (lf 882796790993436704) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 972861642219094152) (lf 95667980976156) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 1153006725885853704) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 8560027915313891016712) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 9076545771971115532324) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 7969885242734605287460) (lf 1204357)) (node (lf 990895282651873428) (lf 117658213859356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325151) (lf 1153059502712422412) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 7305793433487435923464) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3506477) (lf 8781623064364780814404) (lf 13624254603)) (node (lf 11745452171) (lf 9297969755648862617644) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 138001997414432) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 8781316789903305113614) (lf 16443580645) (lf 16443580645))) (node (node (lf 46730922074131) (lf 3211639) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987297813) (lf 116560312827956) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1130538758749208632) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413930598572) (lf 891795194289324054) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118209782210711) (lf 7896107267041817853976) (lf 118209782210711) (lf 118209782210711)) (node (lf 466969) (lf 2080894) (lf 466969) (lf 466969)) (node (lf 53332287332425) (lf 1108015261108060268) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086115580952630) (lf 1044942872669356064) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 8781695104366632828964) (lf 10000343173)) (node (lf 53328528793629) (lf 94568603549726) (lf 53328528793629) (lf 53328528793629)) (node (lf 112713432342661) (lf 1098963530759962638) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 8781587002582412951560) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 3522881) (lf 9076843028238220197958) (lf 95118293049483)) (node (lf 12684992677) (lf 1409068) (lf 12684992677) (lf 12684992677)) (node (lf 7969930299079227113608) (lf 882795697320525860) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927751) (lf 8707601871202370748430) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 9298077847537477845046) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1130537660042870852) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144045712696983726) (lf 9445471638550141501462) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 31337759301641) (lf 7896161310237346398232) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 1130484879457419272) (lf 1548459) (lf 1548459)) (node (lf 123709622493337) (lf 6124985639985762959368) (lf 123709622493337) (lf 123709622493337)) (node (lf 2072827) (lf 1071971067906097184) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 8781587019075087368230) (lf 2617368583)) (node (lf 125356406571173) (lf 9371765731446508404766) (lf 125356406571173) (lf 125356406571173)) (node (lf 118210990497927) (lf 1044920335634071572) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345490641) (lf 6051207673089068548108) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9961448981879698046982) (lf 3490125) (lf 9445795934007196483672) (lf 9961448981879698046982)) (node (lf 11745452199) (lf 100067235512366) (lf 11745452199) (lf 11745452199)) (node (lf 100344827885064449117683724) (lf 1130511269750145062) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 972858889278324756) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309074) (lf 6346391613663047041048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 123158724870216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 1130522267685158992) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 747687700647411744) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107194376) (lf 9297870667660967264284) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499757) (lf 972862740790706184) (lf 499757) (lf 499757)) (node (lf 778267) (lf 936823494652723208) (lf 778267) (lf 778267)) (node (lf 9445872513900345000124) (lf 1153052355081388064) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122313) (lf 3440927) (lf 9445777902016500924472) (lf 1122313)) (node (lf 1035927981531652230) (lf 7896161313535881281566) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 1130511268676403222) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 8560027917512914272268) (lf 1925349) (lf 1925349))) (node (node (lf 1155209) (lf 3514795) (lf 1155209) (lf 1155209)) (node (lf 1466419) (lf 9371900848231422787630) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1130538757541249062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 6789149498030877360148) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517546408279848181766) (lf 6641611576436974796824) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 9298113888429124780108) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 1130538760896692312) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461493) (lf 1044926379994693664) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237595) (lf 9371756723147742019612) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 85221546655756) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 9445471630853560107016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023841377) (lf 7674674287159932289060) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 80273610948740) (lf 3227907) (lf 9002902910864219226148) (lf 80273610948740)) (node (lf 18144022421519) (lf 116558702215196) (lf 18144022421519) (lf 18144022421519)) (node (lf 1441222253663977528) (lf 828747553117241358) (lf 1441222253663977528) (lf 1441222253663977528)) (node (lf 14832738461) (lf 8707745983091911983112) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3424565) (lf 9076843027138708570180) (lf 1155085)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 138004279394336) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 936826793187606542) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004497941) (lf 3342711) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 139650057355316) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771796639890) (lf 1130512371275055172) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1135037413527748780) (lf 1107967979624333334) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7896026205551489900690) (lf 7822338305145354944536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717040857240) (lf 138552693194836) (lf 101717040857240) (lf 101717040857240)) (node (lf 12691792317210438565960) (lf 1130537662861443182) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135805995245751) (lf 1153029265336860704) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 9003074047650059616292) (lf 11074117765)) (node (lf 2214830105) (lf 7527055295275178770462) (lf 2214830105) (lf 2214830105)) (node (lf 125908377182341) (lf 738675560972320788) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018385) (lf 8781623031379431981064) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13758472325) (lf 3227973) (lf 8560262142076933308496) (lf 13758472325)) (node (lf 15906349229) (lf 9298113870836938735660) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443753096) (lf 936838890701586468) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 8707908115977032499214) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 3506559) (lf 86321931657349) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 1490998) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 936857584546742342) (lf 134704738771093) (lf 134704738771093)) (node (lf 8657952873) (lf 8781478923887937257494) (lf 8657952873) (lf 8657952873))) (node (node (lf 31338296188949) (lf 117657945423896) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564843) (lf 137997836353544) (lf 1564843) (lf 1564843)) (node (lf 8265118743802991411352) (lf 8781316786604770230280) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2072701) (lf 1062968266563715104) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3277079) (lf 9445777892120896274470) (lf 4765048839)) (node (lf 1368103) (lf 109961766567966) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 1071941933398343700) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 141302345441489) (lf 936825693675978764) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10671480971) (lf 3424597) (lf 9076870070726705397868) (lf 10671480971)) (node (lf 11745419407) (lf 109962840309806) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871749) (lf 1130517866820010022) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108541542600) (lf 1153002877057499156) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1237015) (lf 7822131139562495524888) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 9298113886230101524552) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 1130533262801600592) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 936838887815544864) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462601) (lf 94568469331996) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 1062934733338279944) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 1071931485487104008) (lf 1810635) (lf 1810635)) (node (lf 70927023792239) (lf 6789149506826970382372) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 10268778631) (lf 3277089) (lf 7969885260326791331908) (lf 10268778631)) (node (lf 3825524745) (lf 9298122870339612098590) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745221) (lf 1044920335768289302) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 9076536751577721241612) (lf 1990891) (lf 1990891))) (node (node (lf 114358739894408) (lf 3309923) (lf 114358739894408) (lf 114358739894408)) (node (lf 16308936883) (lf 138550143057966) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 891813891691561016) (lf 5436448841) (lf 5436448841)) (node (lf 8389501005) (lf 9445561709443177447444) (lf 8389501005) (lf 8389501005))) (node (node (lf 118207768879251) (lf 7822203197156533583896) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 9371909871923351961676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 1071984265065775208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 882806686598234144) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269907) (lf 9297978754052024352796) (lf 1269907) (lf 1269907)) (node (lf 1040447) (lf 1130493675819008012) (lf 1040447) (lf 1040447)) (node (lf 8389402717) (lf 8560036922513145774088) (lf 8389402717) (lf 8389402717)) (node (lf 8658083937) (lf 8781478931584518651940) (lf 8658083937) (lf 8658083937)))))) (node (node (node (node (node (lf 90117) (lf 141304359002337) (lf 7674728330355460833316) (lf 90117)) (node (lf 85837127663781805736280084) (lf 112160655638556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 1044920335097200652) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 7231952413996934955016) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370117) (lf 3227943) (lf 9445624786226239815748) (lf 110511187370117)) (node (lf 7046733833) (lf 7379481350381815316524) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874249) (lf 1098963531296833558) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 8560172032700990390284) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1044936279022436408) (lf 14027432137) (lf 14027432137)) (node (lf 139104127639725) (lf 8781623037976501747732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118207768879239) (lf 98966247473176) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 138552693194836) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 1130538761970434152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1062950674377408544) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 9002947946860493013028) (lf 4630585349)) (node (lf 855771350710796430) (lf 123155772080156) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 1130517865209397262) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 8560181037701221892104) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887652997285959254020) (lf 3522875) (lf 7969930297422576746566) (lf 9887652997285959254020)) (node (lf 11068532857727317475340) (lf 7896107278036934131756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502109321) (lf 134150821412896) (lf 119310502109321) (lf 119310502109321)) (node (lf 9003074085041038983332) (lf 6125057700878335901710) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 139650057355316) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 1044942876092203076) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203773485231) (lf 7305649325995941199894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143619768341) (lf 9371864807339775852568) (lf 18143619768341) (lf 18143619768341)) (node (lf 499755) (lf 139653010145376) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 1153059509825962102) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050111280365782) (lf 1071965570347876384) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 7969822193439333613606) (lf 7231862348606289805445)) (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 882790749048438804) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 106390194929471084095537232) (lf 9445777875628221857800) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 112710479093893) (lf 3211591) (lf 9076843033735778336848) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 138550008840236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1071946881670430756) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 6789077440436839301140) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 7526974227183351070744) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 138550679928886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 1130531063107223622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8657936465) (lf 8781587010278994346006) (lf 8657936465) (lf 8657936465))) (node (node (lf 31338296188937) (lf 139648178307096) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056371) (lf 1130504670667014152) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 8781325793804024987656) (lf 778333) (lf 778333)) (node (lf 141304224719085) (lf 1071984262045827104) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 8560226100085774745656) (lf 10134610055)) (node (lf 127005875364007) (lf 9298077834343338311710) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 85222217744406) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564909264) (lf 1152998479010988044) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 783713206178758790) (lf 3293529) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96218744414351) (lf 9371864819434403758126) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 1062940781927301158) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 7674584206371291693076) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650327059) (lf 6715389545532692463640) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107859607) (lf 116561923440716) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 1044953871208480856) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724936101522781667380) (lf 1107975676205760544) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 119309428007061) (lf 95667980976156) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 1130537656016338952) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 7231862342004387381256) (lf 2056415) (lf 2056415)) (node (lf 141304358887615) (lf 8560036937906308562980) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1161938600137375748) (lf 141304291885280) (lf 9002893903664964468772) (lf 1161938600137375748)) (node (lf 121506572181645) (lf 112160655638556) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 1130534357749841932) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 8781478916191355863048) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3375405) (lf 9445669822222513602628) (lf 1006739467)) (node (lf 11745468587) (lf 7527082324569524437036) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 91269867290656) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 9445705820233207054348) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 7896125296833490157620) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1071957876786708536) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 9445804903823055896596) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (node (lf 466997) (lf 139652339056726) (lf 466997) (lf 466997)) (node (lf 48934106603545) (lf 1130534364192292972) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798732086116386390070) (lf 891820483057057824) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 8781623046772594769956) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 6641602572536254922782) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910847266820) (lf 1062934733740933134) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15101321431) (lf 9445624753240890982408) (lf 15101321431) (lf 15101321431))) (node (node (lf 10537246859) (lf 3440961) (lf 8707836089169320017990) (lf 10537246859)) (node (lf 11611234445) (lf 112161729380396) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035209) (lf 140754333728800) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 7674584203072756809742) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980840616371656237060) (lf 3506557) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 112162400469046) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 1071964473856475204) (lf 119311307530437) (lf 119311307530437)) (node (lf 131407344877742) (lf 8707601875600417259542) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143619768329) (lf 1245208) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178124558540946620442) (lf 698136016694919176) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509721) (lf 5534689829625983565832) (lf 123709622509721) (lf 123709622509721)) (node (lf 1144050110474928310) (lf 972891874627551264) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2617319431) (lf 3326223) (lf 9002839861568947552294) (lf 2617319431)) (node (lf 125906229502117) (lf 7896026205547059920926) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858438) (lf 1130517865612050452) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 106390194929469984315408416) (lf 6051171644292049518604) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 1171471) (lf 3342663) (lf 8781695132953935151192) (lf 1171471)) (node (lf 11142112669538808283150) (lf 9297969756748374245422) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162573) (lf 828753601303609382) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 738671705165398036) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283269) (lf 85772107743256) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508519) (lf 112163608428616) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 1130537660177088582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657395038865129552) (lf 8781695096670051434518) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 84628054252200188107210772) (lf 86871887822876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150015983770) (lf 1130512367248523272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 828737101985218568) (lf 778323) (lf 778323)) (node (lf 139104664527037) (lf 1108015258624950304) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 8781623057767711047736) (lf 13355901063)) (node (lf 126456052433063) (lf 1294366) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535120453641) (lf 1130494776001740822) (lf 44535120453641) (lf 44535120453641)) (node (lf 942183) (lf 7305649320498383061004) (lf 942183) (lf 942183))) (node (node (lf 1171593) (lf 3375457) (lf 1171593) (lf 1171593)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1098969578946330662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 8781388850795878055956) (lf 16040943819) (lf 16040943819))) (node (node (lf 84022336846697872777953286) (lf 94568200896536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418983) (lf 139651667968076) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 1130534362850115672) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 891803990382395424) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7969822186296669536392) (lf 98966515908636) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980091053) (lf 1153059502443986952) (lf 16980091053) (lf 16980091053)) (node (lf 1728667) (lf 8707601867903835865096) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 9445480653445977653284) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 8560181053094384680996) (lf 1138823)) (node (lf 990895282651873420) (lf 1277980) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1144019320927797406) (lf 698139315632504846) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16980353237) (lf 7674728314962298044424) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476787339) (lf 3359023) (lf 9076770969544670511172) (lf 11476787339)) (node (lf 15772016811) (lf 9371756731943835041836) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 114359611818016) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 6051207674188580175886) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 117659824472116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 1153022670079524920) (lf 16309215443) (lf 16309215443)) (node (lf 1067481769849749676) (lf 972859988789952534) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782145159) (lf 8265042148516679974936) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107974297) (lf 139654889193596) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332377) (lf 1130538762238869612) (lf 53332287332377) (lf 53332287332377)) (node (lf 113039213249465437307715638) (lf 1062957271447273504) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 9003056033251550101540) (lf 11074084997)) (node (lf 2214846489) (lf 7895981169550786134046) (lf 2214846489) (lf 2214846489)) (node (lf 117111478853765) (lf 1153059502846640142) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 9445669789237164769288) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3547567) (lf 9445777909713082318918) (lf 112710479093899)) (node (lf 11611185293) (lf 138550008840236) (lf 11611185293) (lf 11611185293)) (node (lf 8560226109437932765320) (lf 891802896575283236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 8781388847497343172622) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626131) (lf 3408255) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460773) (lf 9371864823832450269238) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007239381) (lf 1107993270875504708) (lf 134705007239381) (lf 134705007239381)) (node (lf 7449976937) (lf 7969741119849947774998) (lf 7449976937) (lf 7449976937))) (node (node (lf 48929945346057) (lf 116558433779736) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548443) (lf 698140414741495816) (lf 1548443) (lf 1548443)) (node (lf 119311307448473) (lf 6789068426640514777096) (lf 119311307448473) (lf 119311307448473)) (node (lf 2089211) (lf 1107999865461932064) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764852231) (lf 3326229) (lf 8560262118987189125158) (lf 4764852231)) (node (lf 125355869642884) (lf 7527172388865490616350) (lf 125355869642884) (lf 125355869642884)) (node (lf 126458200129735) (lf 1130531059751780372) (lf 126458200129735) (lf 126458200129735)) (node (lf 123709890961617) (lf 738667307118886924) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1215988393071165446) (lf 3178833) (lf 9445840970003470270552) (lf 1215988393071165446)) (node (lf 11745452175) (lf 9371765740242601426990) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 891803996086911014) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 860233) (lf 1044916484389994516) (lf 860233) (lf 860233))) (node (node (lf 7822230218758660702340) (lf 7379409281792660979736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 1638472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1044949473161969744) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 828752495148040224) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122774184073) (lf 9371657643955939688476) (lf 84122774184073) (lf 84122774184073)) (node (lf 499741) (lf 1130522262853320712) (lf 499741) (lf 499741)) (node (lf 104576584825608356753915930) (lf 972852292208558088) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513899808129212) (lf 1108019656671526944) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1677795333) (lf 3490079) (lf 9076861034940148318264) (lf 1677795333)) (node (lf 3825524773) (lf 116558836432926) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852101) (lf 891797948437413910) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990885) (lf 8707601870102859120652) (lf 1990885) (lf 1990885))) (node (node (lf 14026907785) (lf 3539297) (lf 14026907785) (lf 14026907785)) (node (lf 3691421747) (lf 117659421818926) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1153012774474874918) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 7969822183543728963604) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546408279781031942) (lf 6715398552731947221016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 8265105227498765598796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1153059507812696152) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664330421) (lf 1071947978161569824) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253979) (lf 100066027552796) (lf 253979) (lf 253979)) (node (lf 516151) (lf 738667307118845964) (lf 516151) (lf 516151)) (node (lf 1810525) (lf 6789149491433807593480) (lf 1810525) (lf 1810525)) (node (lf 8658083965) (lf 7969822192339821985828) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 1089541) (lf 3260675) (lf 7969930278730879074340) (lf 1089541)) (node (lf 86440483642843358226989070) (lf 9298113862040845713436) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 11806492702015303909408) (lf 882790748645785614) (lf 11806492702015303909408) (lf 11806492702015303909408)) (node (lf 16980353181) (lf 8781532959386884407304) (lf 16980353181) (lf 16980353181))) (node (node (lf 24740957888523) (lf 3359031) (lf 9445777908613570691140) (lf 24740957888523)) (node (lf 24741897609229) (lf 9297978762848117375020) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 129752774836256) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 1044913185855111182) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 116560312827956) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 936856485035114564) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 1153003976569126934) (lf 1957999) (lf 1957999))) (node (node (lf 7896026202252887867526) (lf 7896125281440327368728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717040857240) (lf 139652204838996) (lf 101717040857240) (lf 101717040857240)) (node (lf 103971162662587912732344344) (lf 1130538762373087342) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140204310323415) (lf 936857579513495584) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 9076861023945032040484) (lf 13221601413)) (node (lf 53328528777241) (lf 95668115193886) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026937276964864197) (lf 747682760227078164) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 53332555735073) (lf 9445705818034183798792) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11611119757) (lf 3260741) (lf 8707836094666878156880) (lf 11611119757)) (node (lf 15906218125) (lf 9371900847131911159852) (lf 15906218125) (lf 15906218125)) (node (lf 15772262603) (lf 1130517866685792292) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 8781695092272004923406) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 138550679928886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 1130517868967493702) (lf 134705007206597) (lf 134705007206597)) (node (lf 7449944145) (lf 9445561710542689075222) (lf 7449944145) (lf 7449944145))) (node (node (lf 48930482233365) (lf 9298122867041077215256) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564827) (lf 738675560167014408) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638552) (lf 9445399573259522048008) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 70926889558125) (lf 1071975465952673824) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9597689991) (lf 3326231) (lf 9076861025044543668262) (lf 9597689991)) (node (lf 3691372583) (lf 112160789856286) (lf 3691372583) (lf 3691372583)) (node (lf 126458200121478) (lf 1130534358286712852) (lf 126458200121478) (lf 126458200121478)) (node (lf 9445746397716005191888) (lf 1044912086343483404) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11745222795) (lf 3424599) (lf 9076897092324469669996) (lf 11745222795)) (node (lf 16040452263) (lf 112161863598126) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 972868789379727398) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108541542600) (lf 6125057704176870785044) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47830433718291) (lf 7895918115857467949080) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669491) (lf 117661166649416) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 1130534362313244752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 972867685371379744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280507017) (lf 7895981168451274506268) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 1130533257969762312) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 1107960283042938888) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186634616894) (lf 7231871364596804927524) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13490004103) (lf 3195173) (lf 8560181070686570725444) (lf 13490004103)) (node (lf 7046897703) (lf 123155906297886) (lf 7046897703) (lf 7046897703)) (node (lf 48933166948361) (lf 1130531059885998102) (lf 48933166948361) (lf 48933166948361)) (node (lf 133056612319460) (lf 9445471633052583362572) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 1204243) (lf 3342691) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 139649654702126) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 1130512370469748792) (lf 6510223437) (lf 6510223437)) (node (lf 8389500973) (lf 8560172037099036901396) (lf 8389500973) (lf 8389500973))) (node (node (lf 87421443301511) (lf 95667712540696) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 123158993305676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1130534363923857512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513849524) (lf 891813885987192864) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269899) (lf 9371765730346996776988) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 747682759690207244) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 8707610875103090622472) (lf 6510321693) (lf 6510321693)) (node (lf 8658067553) (lf 9002839860469435924516) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 155653) (lf 141304291885280) (lf 7969876235535350530084) (lf 155653)) (node (lf 85837127663781805736280076) (lf 7822338307344378200092) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 1130531059214909452) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 7969822176946659196936) (lf 6241755165) (lf 6241755165))) (node (node (lf 13490135177) (lf 3260711) (lf 7969930296323065118788) (lf 13490135177)) (node (lf 7046897673) (lf 95669054717996) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745161) (lf 1107970730551590934) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 7969930265536739541004) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 7896107282434980642868) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 1130531062167699512) (lf 15101206733) (lf 15101206733)) (node (lf 130307900154029) (lf 9445705824631253565460) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 139652204838996) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 1153049058358591592) (lf 1777753) (lf 1777753)) (node (lf 69826975260759) (lf 1071957873766367264) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 9076734923155465437220) (lf 1409392645)) (node (lf 999886538786652302) (lf 138548935098396) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412161093) (lf 972862741193359374) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 8707754990291166740488) (lf 8523604055) (lf 8523604055))) (node (node (lf 9887797112474035109892) (lf 3350935) (lf 8560226107782356140102) (lf 9887797112474035109892)) (node (lf 11068532865973856059404) (lf 109962706092076) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 135250333057056) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 6789140487533087719438) (lf 1892455) (lf 1892455))) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 109963377180726) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 1130531062973005892) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452463) (lf 7674584207470803320854) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 139654889193596) (lf 516147) (lf 516147)) (node (lf 119311441764553) (lf 630578716770140168) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050111280365750) (lf 1098987168514752544) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1105927) (lf 3211535) (lf 8560118003799113007142) (lf 1105927)) (node (lf 3557138469) (lf 98966650126366) (lf 3557138469) (lf 3557138469)) (node (lf 1630279) (lf 891797948303196180) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095537184) (lf 9076861008551869251592) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 112711552835717) (lf 3227975) (lf 9445777915210640457808) (lf 112711552835717)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 1107975678689460260) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911047) (lf 7969669061156398088212) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 85772107743256) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1062958374113345606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8657903697) (lf 8560262110191096102934) (lf 8657903697) (lf 8657903697))) (node (node (lf 48930482233353) (lf 9372080980121890029592) (lf 48930482233353) (lf 48930482233353)) (node (lf 1400987) (lf 882790748243132424) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 9445408580458776805384) (lf 761931) (lf 761931)) (node (lf 141304224719037) (lf 1108013059601661984) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 8781587028970692018232) (lf 11208351879)) (node (lf 127005338427527) (lf 116558836432926) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 738675561106538518) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214430691536) (lf 6125057699778824273932) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9597722761) (lf 3342681) (lf 9597722761) (lf 9597722761)) (node (lf 131403384971431) (lf 117659421818926) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 1130533259983028262) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 7969732111551181389844) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836371475) (lf 7527046284777389129752) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669479) (lf 117661435084876) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 1130531064315183192) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724904574675183108148) (lf 1153011673150554144) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 119309428007049) (lf 7822203199355556839452) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058205) (lf 1107970729612066824) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 7674584199774221926408) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 8707610890496253411364) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1106053) (lf 17249059040) (lf 9076680879959936892964) (lf 1106053)) (node (lf 846763051944411276) (lf 9298077833243826683932) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 1098963530625744908) (lf 12819226783) (lf 12819226783)) (node (lf 16980386013) (lf 9002839845076273135624) (lf 16980386013) (lf 16980386013))) (node (node (lf 9597722763) (lf 3391789) (lf 8560262135479863541828) (lf 9597722763)) (node (lf 11611234443) (lf 98967589650476) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 101165472088096) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 9076861010750892507148) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 112162266251316) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1130534360702631992) (lf 14430150867) (lf 14430150867)) (node (lf 139104127393965) (lf 738672804677025814) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488007) (lf 109961363914776) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639449) (lf 1835104) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348809) (lf 1099008061853302892) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386258998) (lf 936856480001851424) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 9076770951952484466724) (lf 4630814725)) (node (lf 18144022470681) (lf 6715389548831227346974) (lf 18144022470681) (lf 18144022470681)) (node (lf 117111747322053) (lf 1071941932995690510) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114603743) (lf 7969930263337716285448) (lf 17114603743) (lf 17114603743))) (node (node (lf 11610988683) (lf 3473729) (lf 8707908146763358076998) (lf 11610988683)) (node (lf 15906218155) (lf 116559775957036) (lf 15906218155) (lf 15906218155)) (node (lf 128107668906121) (lf 747687708499165220) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 7969732108252646506510) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657363) (lf 3539325) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 7896125297933001785398) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771155) (lf 1130534361507938372) (lf 134704738771155) (lf 134704738771155)) (node (lf 139654017663150) (lf 8781388851895389683734) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 31338296188951) (lf 138548666662936) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564861) (lf 1130481580922486792) (lf 1564861) (lf 1564861)) (node (lf 119311441666201) (lf 666607513789169672) (lf 119311441666201) (lf 119311441666201)) (node (lf 1024123) (lf 1044949469739221024) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764803079) (lf 3178773) (lf 9445561719338782097446) (lf 4764803079)) (node (lf 125906229436549) (lf 100066161770526) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229559387742214) (lf 972862741596012564) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 123710025179345) (lf 6051198665889813790732) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 25840603750411) (lf 3391821) (lf 9076843038133824847960) (lf 25840603750411)) (node (lf 11142328850567594852390) (lf 100067235512366) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551661581) (lf 1130504672680280102) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 828743699054985236) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 9297861658262689251352) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 9371864833728054919240) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1130538759688732742) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 9076861016248450646038) (lf 7986913395) (lf 7986913395))) (node (node (lf 84628054252196339615170568) (lf 7822131141761518780444) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548349) (lf 936833943771676680) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 882780298318970888) (lf 778315) (lf 778315)) (node (lf 9445872513900345131228) (lf 1153051255569743904) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 8707908139066776682552) (lf 13356032135)) (node (lf 126455515504774) (lf 138549069316126) (lf 126455515504774) (lf 126455515504774)) (node (lf 57730333745223) (lf 828747553654112278) (lf 57730333745223) (lf 57730333745223)) (node (lf 1594336947366314084) (lf 7674584201973245181964) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 14026924169) (lf 3408225) (lf 14026924169) (lf 14026924169)) (node (lf 1433773) (lf 139649654702126) (lf 1433773) (lf 1433773)) (node (lf 8707800064226900869260) (lf 1130537658029604902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 9076536755975767752724) (lf 16040943787) (lf 16040943787))) (node (node (lf 84023517438318590189256710) (lf 9297933715856727310360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 8265096220299510841420) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1098997066737025112) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 936839987327189024) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 972878684850667656) (lf 7896017197248293535772) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091037) (lf 698139315498287116) (lf 16980091037) (lf 16980091037)) (node (lf 2056395) (lf 8781388844198808289288) (lf 2056395) (lf 2056395)) (node (lf 2105473) (lf 7231952429390097743908) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 8707755005684329529380) (lf 1204359)) (node (lf 8117414155484147122316) (lf 138548935098396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8657510433) (lf 698140415144149006) (lf 8657510433) (lf 8657510433)) (node (lf 14832803997) (lf 7969876220142187741192) (lf 14832803997) (lf 14832803997))) (node (node (lf 13624270987) (lf 3457327) (lf 8707908145663846449220) (lf 13624270987)) (node (lf 15771984011) (lf 100067101294636) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906183) (lf 118757658394656) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 738668406630514702) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190509587) (lf 3277175) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 1474612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1153059505665212472) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413930401964) (lf 1044917583901622294) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717040857240) (lf 117661971955796) (lf 101717040857240) (lf 101717040857240)) (node (lf 48933972287513) (lf 1153051257381847148) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310421719) (lf 1071964470836232224) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221568645) (lf 3260681) (lf 9076843009546522525732) (lf 13221568645)) (node (lf 53328528793625) (lf 94568603549726) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377247941) (lf 698140415546802196) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 8560262102494514708488) (lf 17114587295) (lf 17114587295))) (node (node (lf 10537246853) (lf 3178821) (lf 9076861042636729712710) (lf 10537246853)) (node (lf 15906218149) (lf 139649520484396) (lf 15906218149) (lf 15906218149)) (node (lf 8560262138234951729288) (lf 1130512369127571492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798663) (lf 9076536752677232869390) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859460757) (lf 116560447045686) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 1130538759554515012) (lf 134704738771141) (lf 134704738771141)) (node (lf 8657952877) (lf 8781397859094644441110) (lf 8657952877) (lf 8657952877))) (node (node (lf 48932092846103) (lf 9371900836136794882072) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056381) (lf 1130485978969063432) (lf 2056381) (lf 2056381)) (node (lf 123709622395033) (lf 7969660047360073564168) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056435) (lf 1153035862406725664) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3162391) (lf 8707908129171172032550) (lf 2617434119)) (node (lf 125356406513796) (lf 109961766567966) (lf 125356406513796) (lf 125356406513796)) (node (lf 117661167575174) (lf 1062934734143586324) (lf 117661167575174) (lf 117661167575174)) (node (lf 141302345474265) (lf 882782497342226444) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1215997189164187654) (lf 3244369) (lf 9076861061328427384936) (lf 1215997189164187654)) (node (lf 16040452267) (lf 7527172397661583638574) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114897932) (lf 1130512369261789222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542600) (lf 1071938082556870676) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230220957683957892) (lf 7526983234382605828120) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 139651399532616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 1130531063778312272) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 882795691481792544) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462613) (lf 6715389547731715719196) (lf 101715094462613) (lf 101715094462613)) (node (lf 1024061) (lf 1044920334828765192) (lf 1024061) (lf 1024061)) (node (lf 1827037) (lf 1044909887320227848) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 1153055653616320544) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4899151881) (lf 3178785) (lf 9445831945212029468728) (lf 4899151881)) (node (lf 2617548809) (lf 9298113863140357341214) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874309) (lf 1130517865746268182) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 8781388846397831544844) (lf 1925351) (lf 1925351))) (node (node (lf 1712269) (lf 3162467) (lf 1712269) (lf 1712269)) (node (lf 12282405043) (lf 9371909855430677545006) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1153059504457252902) (lf 1712209) (lf 1712209)) (node (lf 7315742797) (lf 8560117993903508357140) (lf 7315742797) (lf 7315742797))) (node (node (lf 87421443301523) (lf 7379481339386699038744) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1062977065811017832) (lf 122609976533143) (lf 122609976533143)) (node (lf 134705544077493) (lf 1107976775717404704) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1286299) (lf 7896026204447548293148) (lf 1286299) (lf 1286299)) (node (lf 516143) (lf 738675560435449868) (lf 516143) (lf 516143)) (node (lf 6510321749) (lf 7231871349203642138632) (lf 6510321749) (lf 6510321749)) (node (lf 8658083937) (lf 8560118002699601379364) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 872488965) (lf 3293443) (lf 8560226089090658467876) (lf 872488965)) (node (lf 86441664369572614550798358) (lf 117658213859356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1441222253663977504) (lf 1130511268139532302) (lf 1441222253663977504) (lf 1441222253663977504)) (node (lf 1826911) (lf 9445615746041636225032) (lf 1826911) (lf 1826911))) (node (node (lf 24740957888517) (lf 3424567) (lf 9076861041537218084932) (lf 24740957888517)) (node (lf 59926403915789) (lf 9371765739143089799212) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 138004547862560) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1071934784021987342) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025331) (lf 117659824472116) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972369477) (lf 1130517868833275972) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735087) (lf 6125057705276382412822) (lf 8523735087) (lf 8523735087))) (node (node (lf 7896026205551489900678) (lf 8265060162915189489688) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416630936) (lf 138552827412566) (lf 12416630936) (lf 12416630936)) (node (lf 12691760790363645214744) (lf 1153059509289091182) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140204310323383) (lf 972886377069330464) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 9076870031144286797860) (lf 11074183301)) (node (lf 6509830173) (lf 95668115193886) (lf 6509830173) (lf 6509830173)) (node (lf 954875284611965060) (lf 1130494775867523092) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 53332287299617) (lf 8707908112678497615880) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13758603405) (lf 3293509) (lf 8781623070961850581072) (lf 13758603405)) (node (lf 103915460010125) (lf 117659287601196) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 972867689868099620) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 9076861011850404134926) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525703317) (lf 5829873772398985314328) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 139650191573046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 972886381565771846) (lf 121510330671253) (lf 121510330671253)) (node (lf 8657952849) (lf 8781532967083465801750) (lf 8657952849) (lf 8657952849))) (node (node (lf 31337759285257) (lf 9371909843336049639448) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 747682759421771784) (lf 2056383) (lf 2056383)) (node (lf 977398781112287384) (lf 675614713043927048) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 114852675792889672658419772) (lf 1108004263508508704) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 9445804913718660546598) (lf 10134560903)) (node (lf 3691307015) (lf 7896125284738862252062) (lf 3691307015) (lf 3691307015)) (node (lf 1646665) (lf 1098963531162615828) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 1062926485121400844) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10671480967) (lf 3178841) (lf 10671480967) (lf 10671480967)) (node (lf 12819226767) (lf 7896125293534955274286) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871693) (lf 1130522264866586662) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638249672) (lf 6789140490831622602772) (lf 15638249672) (lf 15638249672))) (node (node (lf 30238650343447) (lf 8264852997332330070040) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 123158724870216) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 1130537660848177232) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 1044925280483049504) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007063) (lf 94568469331996) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094009373) (lf 1071941932593037320) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 1152996279987732488) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186097745982) (lf 7305658340891777351716) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110511187370119) (lf 3309861) (lf 8707755023276515573828) (lf 110511187370119)) (node (lf 7046750217) (lf 138549069316126) (lf 7046750217) (lf 7046750217)) (node (lf 57729259970569) (lf 1062934734277804054) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 8560117989505461846028) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 100067638165556) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 1130517868027969592) (lf 6510223433) (lf 6510223433)) (node (lf 7315497005) (lf 8781532965983954173972) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615985504407) (lf 9297942723055982067736) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 138552156323916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1099005862830047336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 936849882931986464) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 882790748511567884) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 8781397851398063046664) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 9076626836764408348708) (lf 1056893) (lf 1056893)))))) (node (node (node (node (node (lf 155655) (lf 17249059068) (lf 8560172045895129923620) (lf 155655)) (node (lf 85837127663780156267462668) (lf 7896125283639350624284) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 1062934733606715404) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 8560117987306438590472) (lf 8389369885) (lf 8389369885))) (node (node (lf 900803497552822404) (lf 3309863) (lf 8560226106682844512324) (lf 900803497552822404)) (node (lf 1400875) (lf 95669054717996) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1153059503383511062) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 8560226075896518934540) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013723795) (lf 3178869) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 112162266251316) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206729) (lf 1062950677531951160) (lf 15101206729) (lf 15101206729)) (node (lf 139104127590605) (lf 8781695095570539806740) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488019) (lf 7379517368183718068248) (lf 100615985488019) (lf 100615985488019)) (node (lf 466999) (lf 123159664394326) (lf 466999) (lf 466999)) (node (lf 53332287348821) (lf 1153059508886437992) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260727) (lf 1107986671322202144) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 9445669804630327558180) (lf 2483134469)) (node (lf 999903581552459926) (lf 139648446742556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953868503918762827780) (lf 1044920335231418382) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376054815) (lf 8781541966586139164680) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887797121270128132100) (lf 3375425) (lf 8781587036667273412678) (lf 9887797121270128132100)) (node (lf 11068532865973856010252) (lf 9371846803936382615596) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668971721) (lf 138005219033120) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 7231862345302922264590) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840616371656237074) (lf 3441021) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103916265447573) (lf 7896107283534492270646) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762089264516544363790356) (lf 1062957274601717828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139654017663206) (lf 7969732112650693017622) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 31337759301653) (lf 117657945423896) (lf 31337759301653) (lf 31337759301653)) (node (lf 516139) (lf 698134917183275016) (lf 516139) (lf 516139)) (node (lf 119311441764505) (lf 8559919828922833928200) (lf 119311441764505) (lf 119311441764505)) (node (lf 1144050111280234678) (lf 1107994367903711264) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 8707691956389057855526) (lf 1006706695)) (node (lf 10773348927599370608644) (lf 7379517371482252951582) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1468220762355195910) (lf 1130512368053829652) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 106390194929471084095471648) (lf 9445795890026731372552) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 112711552966797) (lf 3260743) (lf 9076861048134287851600) (lf 112711552966797)) (node (lf 34637770711055) (lf 6715425586424339398702) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 1153011674963247140) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 8781325800401094754324) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 7822122132363240767512) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796967) (lf 112163608428616) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 1130533262130511942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657395038999380072) (lf 8781623039076013375510) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 48932092911641) (lf 6420178592157042720796) (lf 48932092911641) (lf 48932092911641)) (node (lf 2056363) (lf 1130511267736879112) (lf 2056363) (lf 2056363)) (node (lf 1007709) (lf 738665108095631368) (lf 1007709) (lf 1007709)) (node (lf 141304224653533) (lf 1153049056546455584) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 9445669815625443835960) (lf 13355835527)) (node (lf 127005875298439) (lf 117658348077086) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933703852103) (lf 1130493676490096662) (lf 48933703852103) (lf 48933703852103)) (node (lf 843877) (lf 6789140486433576091660) (lf 843877) (lf 843877))) (node (node (lf 1171597) (lf 3359067) (lf 1171597) (lf 1171597)) (node (lf 131403384971407) (lf 123156980039726) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 1071947981182058534) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 8560027921910960783380) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836371463) (lf 94568200896536) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669463) (lf 1671244) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 1062968269717995608) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936101521842143284) (lf 828753594659684384) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 828746454143238280) (lf 7895990175650529263644) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091061) (lf 1130538755527983112) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 7969732104954111623176) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 9002758795676143108132) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1138821) (lf 17249042656) (lf 7674737337554715590692) (lf 1138821)) (node (lf 990878240020267148) (lf 116558702215196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 1107970729880502284) (lf 17114325167) (lf 17114325167)) (node (lf 15101304989) (lf 9445561702846107680776) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476770955) (lf 3457325) (lf 8707836088069808390212) (lf 11476770955)) (node (lf 15772000427) (lf 98967589650476) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013063) (lf 107762541953056) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906709733) (lf 6051198666989325418510) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944596496403) (lf 3162487) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 9298077846437966217268) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1130537659237564472) (lf 16309199059) (lf 16309199059)) (node (lf 1135037413930598604) (lf 828744798566613014) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118208171532423) (lf 7822320290746845429784) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 2064508) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 1130537662727225452) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798700558169410289718) (lf 972885277557686304) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 8707908128071660404772) (lf 9463472261)) (node (lf 2214846493) (lf 7527046288075924013086) (lf 2214846493) (lf 2214846493)) (node (lf 125907840344261) (lf 1130534357884059662) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 8560226073697495678984) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758472331) (lf 3506497) (lf 8781695123058330501190) (lf 13758472331)) (node (lf 130303739125925) (lf 117659287601196) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 828752501791981604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986864231) (lf 8560027918612425900046) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 112162400469046) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 1098986071620747332) (lf 134704470319301) (lf 134704470319301)) (node (lf 139654017630382) (lf 9076536757075279380502) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 48930482233367) (lf 139648178307096) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548467) (lf 698139315229851656) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 6051198663690790535176) (lf 123709622493385) (lf 123709622493385)) (node (lf 1040507) (lf 1062963868517138464) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543626759) (lf 3195157) (lf 8781532975879558823974) (lf 1543626759)) (node (lf 98967590576260) (lf 9297978755151535980574) (lf 98967590576260) (lf 98967590576260)) (node (lf 127008023060679) (lf 1130522263658627092) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345490649) (lf 8781316788803793485836) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 25840603750407) (lf 3457357) (lf 9076861052532334362712) (lf 25840603750407)) (node (lf 11142328850567594852366) (lf 7896026214343152943150) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947140) (lf 882796796832153638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 891794094777696276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822122132367603810436) (lf 9371648634557661675544) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 117661166649416) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 1153059506604736582) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986896947) (lf 9445804904922567524374) (lf 7986896947) (lf 7986896947))) (node (node (lf 84628054252200188107210760) (lf 86871887822876) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499765) (lf 1130517864806744072) (lf 499765) (lf 499765)) (node (lf 1007711) (lf 891787497707929608) (lf 1007711) (lf 1007711)) (node (lf 9445872513900345131196) (lf 1108016358136594464) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 8781695115361749106744) (lf 7305658333200028598407)) (node (lf 126456052375686) (lf 139648580960286) (lf 126456052375686) (lf 126456052375686)) (node (lf 48933166964745) (lf 882790749182656534) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892581) (lf 7969732107153134878732) (lf 1892581) (lf 1892581))) (node (node (lf 1712271) (lf 3490145) (lf 1712271) (lf 1712271)) (node (lf 1425580) (lf 116559910174766) (lf 1425580) (lf 1425580)) (node (lf 8707854109071898132620) (lf 1107976778201088038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 9445471637450629873684) (lf 15772246187) (lf 15772246187))) (node (node (lf 84023517546404981246148614) (lf 9371720692151699734552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 116561923440716) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 1130537661385048152) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 972868784883023904) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972878684850651272) (lf 98966515908636) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1135011022027194524) (lf 1130484879725854732) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1663131) (lf 9002749773083725561864) (lf 1663131) (lf 1663131)) (node (lf 8658083965) (lf 7305739405685070168100) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 8781541981979301953572) (lf 1204363)) (node (lf 1302559) (lf 139648446742556) (lf 1302559) (lf 1302559)) (node (lf 1441185969646010400) (lf 738675560569667598) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 16980353229) (lf 8560172030501967134728) (lf 16980353229) (lf 16980353229))) (node (node (lf 7453250302387237781643) (lf 3391797) (lf 8781695121958818873412) (lf 7453250302387237781643)) (node (lf 1053937981860438154) (lf 7896026213243641315372) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119310502125705) (lf 127553751547936) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443613413) (lf 891790796242812942) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944596496389) (lf 3309943) (lf 15944596496389) (lf 15944596496389)) (node (lf 93091568025198314593222676) (lf 138550545711156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 891820488761327684) (lf 16309182611) (lf 16309182611)) (node (lf 9298226494919463764140) (lf 1071939182068498454) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7895918115861830975622) (lf 112160387203096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416630964) (lf 9371909876321398472788) (lf 12416630964) (lf 12416630964)) (node (lf 53332287234073) (lf 1153059509154873452) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310421687) (lf 1107993268392067104) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 9445777891021384646692) (lf 10000375941)) (node (lf 6509830175) (lf 9297933719155262193694) (lf 6509830175) (lf 6509830175)) (node (lf 117111747289221) (lf 85222083526676) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 8707836055084459556872) (lf 1843297) (lf 1843297))) (node (node (lf 11610988677) (lf 3195205) (lf 9445795924111591833670) (lf 11610988677)) (node (lf 12684992653) (lf 116559775957036) (lf 12684992653) (lf 12684992653)) (node (lf 8560262142083443769480) (lf 936838892849070116) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798631) (lf 8781478919489890746382) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 117659958689846) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 1153059506470518852) (lf 119311307415701) (lf 119311307415701)) (node (lf 7449976913) (lf 8560117995003019984918) (lf 7449976913) (lf 7449976913))) (node (node (lf 18143619751945) (lf 8265105198911463276568) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564851) (lf 85221278220296) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638600) (lf 8559955857719852957704) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056427) (lf 1044953867785797664) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3211543) (lf 9003056034351061729318) (lf 4764917767)) (node (lf 1026919682631049348) (lf 7896107270340352737310) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126457260597382) (lf 1130533258775068692) (lf 126457260597382) (lf 126457260597382)) (node (lf 141302345474257) (lf 891789696731185164) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1215997190170861574) (lf 3342673) (lf 9076870068527682142312) (lf 1215997190170861574)) (node (lf 12819226791) (lf 109962840309806) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 936839992360697894) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638249700) (lf 1107966880112705556) (lf 15638249700) (lf 15638249700))) (node (node (lf 7822230220957885309060) (lf 86871619387416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907527) (lf 1062963871671484496) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577880243) (lf 891802890870751264) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280507029) (lf 7527046286976412385308) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 1130531058946473992) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 1062924286098145288) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 1153056753127964704) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205143286557491204) (lf 3244321) (lf 7674737355146901635140) (lf 9740205143286557491204)) (node (lf 7046750245) (lf 117658348077086) (lf 7046750245) (lf 7046750245)) (node (lf 44535120437257) (lf 972862741730230294) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 9002749775282748817420) (lf 1990887) (lf 1990887))) (node (node (lf 1712265) (lf 3195235) (lf 1712265) (lf 1712265)) (node (lf 12148170899) (lf 123156980039726) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 882806692436803640) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792478797) (lf 8781478922788425629716) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615582834835) (lf 95667712540696) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 9298122895628379537484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1130533264412213352) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 1153012772662198304) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 516127) (lf 738667312957390860) (lf 516127) (lf 516127)) (node (lf 6510321741) (lf 7969741112153366380552) (lf 6510321741) (lf 6510321741)) (node (lf 1056895) (lf 8707691955289546227748) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 8707800041680603316260) (lf 1409359877)) (node (lf 86441664369572614550798350) (lf 9298122869240100470812) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1441222253663944736) (lf 891797947900542990) (lf 1441222253663944736) (lf 1441222253663944736)) (node (lf 6510338135) (lf 7674737322161552801800) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143932933) (lf 3359035) (lf 9445795923012080205892) (lf 42333143932933)) (node (lf 11068316684945203691532) (lf 7527172396562072010796) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455598217) (lf 130852286480416) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 1107963581577822222) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004465157) (lf 3219847) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517816152213) (lf 9371909858729212428340) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610181) (lf 972885282054144068) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438324271) (lf 6789140491931134230550) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7896026205551422750854) (lf 112160387203096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416614552) (lf 139652339056726) (lf 12416614552) (lf 12416614552)) (node (lf 12691792317210438467608) (lf 1130538762775740532) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204310192311) (lf 1044943972181000224) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221666949) (lf 3260685) (lf 9445804912619148918820) (lf 13221666949)) (node (lf 6509830169) (lf 9297942726354516951070) (lf 6509830169) (lf 6509830169)) (node (lf 1026932878649892996) (lf 828747553519894548) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 70925010280481) (lf 8781695088973470040072) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 13758734477) (lf 3342661) (lf 8707908152260916215888) (lf 13758734477)) (node (lf 130304812884133) (lf 9298122878036193493036) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 1044925283906158628) (lf 15772246155) (lf 15772246155)) (node (lf 15638257863) (lf 675621310113693716) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 6346382606463792283672) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 116560447045686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 1130522267014070342) (lf 134704470204565) (lf 134704470204565)) (node (lf 8657936489) (lf 9076680872263355498518) (lf 8657936489) (lf 8657936489))) (node (node (lf 48929945329673) (lf 123155503644696) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466539) (lf 1130494775062216712) (lf 1466539) (lf 1466539)) (node (lf 1008925627905540248) (lf 6789077433839769534472) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 114852675792889672658288700) (lf 1153040260453302304) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 8781532985775163473976) (lf 11208302727)) (node (lf 10847144912193109417990) (lf 8265060166213724373022) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 1107970730417373204) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564942040) (lf 1071933684510359564) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11745222791) (lf 3211609) (lf 11745222791) (lf 11745222791)) (node (lf 16040583343) (lf 112161863598126) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323589) (lf 1044926383417786406) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638233288) (lf 7231862348601457147924) (lf 15638233288) (lf 15638233288))) (node (node (lf 47830836387863) (lf 86871619387416) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091735) (lf 138551887888456) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415315) (lf 1130538760359821392) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 1062939679260966944) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094446217) (lf 9297933718055750565916) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 1130534357481406472) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 6125057697579801018376) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 7674593222366639472676) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10268778629) (lf 3162407) (lf 8781541999571487998020) (lf 10268778629)) (node (lf 3825508361) (lf 139648580960286) (lf 3825508361) (lf 3825508361)) (node (lf 57730333810761) (lf 1130533258909286422) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315726437) (lf 8781478918390379118604) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422724115) (lf 3375473) (lf 3422724115) (lf 3422724115)) (node (lf 16308920467) (lf 100067638165556) (lf 16308920467) (lf 16308920467)) (node (lf 1513262256791060552) (lf 972878684984377400) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68726792233005) (lf 8781541973183208931348) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171548823) (lf 9371729699350954491928) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 139651667968076) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1130537662458789992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298262528114529304756) (lf 972878680487821344) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 18143888187405) (lf 8265042150715703230492) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341879) (lf 936833944040112140) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 9002758780282980319240) (lf 8389369941) (lf 8389369941)) (node (lf 8658067553) (lf 9445561718239270469668) (lf 8658067553) (lf 8658067553)))))))
set_option maxRecDepth 524288 in
private def p38347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdee364806108b10de61bc83b706f5496e027821902d9496634886daa4af013c045800aa4ab1ddc17c8718a4a70344928c883249f244c423524d8ad21162925c011001a0652924c00d032d491e33b82d9248b0194136524391fa21621a1c06708ad0cfe1a183af067d4906304923f8c561972898c06d226148f60bf86330af948ee09e86150a8948e62b38452a46f127491ac6930da948ce2ed85d508161f9a918c19d1d9a06fc7bf419d837a07247684199833a00540cc522fa45e48c47ae827f1f0148c614182851ea548be6ea8dcb0502371a916c039049d48ae1fb862321e148a61c88984a44f04040a652258ebe28623c0c6090ef716bc32e47198f0219cc3bd40b3802e02cc88147158e3219c438a5223876a0eb440187e8a44324a4447c905111d487e10781012205487632e862d100e198a90dc289059d48663508256a42f0ecc1d6862f045148561b0835b079509c6204840d04e1484e2038372a42304040cb50fb859e1ebc87d520f8f661ec4404520d8eae0c023d5c7510ef91e9e3d386770f5544460fb91110be1481e09a9206a4171b2c13846658c12182c22146638cca175433152099276228e1d588b311450d561aa8935113b246c44e52078c2a107a902c7a50f460dc42bd520386ce15ea900c1f5042547fe317865ca3fb143c3ad51fb9186247c48451f9863605328fbc7df0e4d47d61468018a3e71f7c40651f1812213028f7c6b9089147b602c844a921723f448551eb85ea0f2a8f4c341073d479e01f814ea3cb1b1c33d51e38212158428c51e18d8e017c13651df923e20c28eed1c911a5476e46091d9923a20ba8ebc48308d22f2a46cc91b11b1475625180350881474e33d87b50eaa17c28e8c6bb0dad473e2d7880ea39b0fd420c51cb87aa1ef28e4c91d1181471e2ee85ef09d51ef63d687bc9d8706dc0d581c31d85471664b8c51036e068c5ea805d18f1470e8e08bb303462eba8e0c1b7035630d28dfc7ad07b61ef28dbc7b5236d46f63418475085146ee395828b079546e615683caa36f1d4c2f851b58ee61f428d9c101029d46c631a84110fd1438e20490e2a1e343c432251af8c2210b427551ad8f6618c43cf87e6a35707cc1fe815d043946061fa91808ed31dbc3b4867aa3530f7c37f87c0a34f191c878c41d0b8b23bc47888ae844f07dc11344d58dca055a268c4d10b8a1352413c6030df243c22adc55b104e21c28d2c1f10c8a148c10147d38c2e1f4a0abc7b10fa21f4c3a886970cf505460a8801102ad468e01991a18d3e467e1968254a33b00fc21e519b8016205e40b8814a3331bac260514180d645028cbc6470fba465687488ea90bf246c42f40018002456a8a0c5772281464e20787eaa3231a4c21d483591c220d28c7c36304dd14ee29c85ba8a5f14bc29d85f0a31b1b04136518b8d221b5a8c4c3670f51461e30884eea30b0bd41ba5183807e054a8c0c3d5083945fe00b8196a2fb04040cd47eb8f661faa8bdc041003145e628685f0a2ef146c2ce51758916459a894c69909ca110a003c007000244a240fc81f121930b66178c2d0be145ce3508041087d45c647488bca25304a4894859c90f7247c43d516f8a9a16728b6c7510f5145ae2b4848f08a945a624891678d7e115a8b2c569091e11628b1c521131d214e08183ca9047208c42951618032457e0fd8096a2bb0b5c16883caa2b71674895842a91c323f44705147802e067a436d14710d9456634d8712a2af1b9439351558f6609c436386cb0fd5454e3668456a2a31b2c137514f820e06528a6c1010329452e280865ca2930fa41085147926223aa0a3c147026a00628a2c13102820062108c6150421450e3088542a2831b2422d513f91b6191a89ec6cd08b544ee2868548a27322e441ec913107944de45d885191fa2142894d129109d44d63d887d2a267247c45b51318d9a09ba897c86311d92236492888c91b743bc4764827904e236a47fc1f511fd44b645e88e910f944ae45b9129923e237a870c61921c1439e33690e7116923fe30d83ed04251d2647f8748a24f226448d8926a24b1af436a46df8cde1e9236ec6dd0cde1b7a891c6770cf21c9a491c66f0ce21c9a480c82b1255209649186fb104a24043a548ff925e24c447f4903829610dc2a548299052240a887c3dd221d44868748920a23f0df488ec3bf05d521fe43f891d1169446e3d883eb0e1a1f5287fc7ad21fd44660f4831b03d944061f99100a22f441c20d51159152218e4928862a227441c20c51118212089a44bc925112d443e30386fb0f81443617a910b85160f8c1e5510983e2181c1015107a1de22a2882c3e50276107a881c213041e0f940a9510185e60d5287fc6070f7d43f60a181eea1c707dc0be822691eb1a74220472fa1c60e82396c72d0cea1cba458c93b083220b641688b09027204c47a866ca1f71f7449b8895920a225287cc40f100d224e4988892a1ef040400c50f583ee08a2879c50d0a8943c63a487c1120243be4928922a1db229c875c93110d921ce49c88f110e543a6498892ea1cf247447a50e5883a438e4978931114d43860fa80c707d2084a434c62314d520ae4158868842307d409e8210884319e433a81f7044e05fc0be87a8883f07d410843a188420e8420f50df83e217ec1e9823d0405192e0f9862307ee0872324c64b0b86192286ec4fb16cd) (ReplayFast.packedGroup 6 0x473c335524d8d7e125492652cd85b24632960c4e7087d4a762b685f0a5371494811527da52a243e81087938d621122039d01d00e619f495692c1204a4a747ef82791fe2012c33e866700e2403c96692770cee19d435d86dd121e408413c8ff1259a1b74812804b0cfa19a425090030d12408c47c90270fb249f49699021204a409c3ec8793253549f63348667068a1e4c792835906be4b7412f927d11114b6e16992daa5bb32ec65b82c505923aac96d83cb05720bba96dc2ad25b3024c14b52cda04a012c3348667203e1a14343902320064b1c80d92970aa2232446088e9123a245c417878f204a012c1a2834f259a3c9403b801f1dc60cbc0ea839aa58319f43d5529d8cfa1b0413786db068a4b64812929d1fe2463c79292c120061a1c93b901ea5831284245901b25a2403a94ec6c12582406c24a929ca5b31b04137881f06ca407c7f88687253a4b3c80152d78d12408a1b7c04d252d0dae1b5836f079501ce039901ca5ab0d641af83caa57306cc02492b8a5a306cc35a92ba9103153422d407380e61a3c95688809233229448c488180e6207c812868f00e2403c02686b524ee19d43608fdf04f23fc436e8881121f406c258929711922304474891d110e20bc4878397073a068403b801b003e499477184e70286110a487d01b068a097c16282ef05764994968488184f23fc4440890ea5a70d3c94dcf2503ba0e72487d2cd2535220636e84a120064a8481286b5009a1a3c65d8cb7068a4a6c48782c5080e097c4408889123e229445b88cb085249842618f250e260d648dcc2b9237123de48f88f70cd94b2e45a891d118247ba961c70f0e261f2c8dc47938d6a49842ac88c90f26473e4748916921f068465d8cb705de0e7c15c82ad05ea0f2c1af92c291f31f0c8e78776903f1a3c3d5c6bd0dad1bd640f88bc811f2474487407380e61afc80f86f520364b3c80180230f5640940478fdf009609e47f888f90dae1a44811874d0a3e160445e88b711d2247c48688310eca01dc18181a1073523e681286b720360d1436b86710d22408c3a68581117a23a447c8887122e19b412f878b0dc60b143eb87292041023e03986f50f564094967900320361afc80f826f04da4b041a284071fe2463c1ab8f250aaa023a3d5d2cf2006008c80d92cb1fbe012c13c8ff10f5622dc48f883125a349e403b52cb8d7e4b2c13752cf8d7e122c91a408f8366012465d8cb7004601dc418882f123e247445b88550b0210a4215816f2046133428d852101f639b47718037065e00640aa808f04120f2a960c26d03920b64755804725821b5a965d01b06ca0dc47f88f250392012495692c18d261a4480190232573008c2c0878d8f1a01da956c6bf0dad1bd69568073a01e013480f929d1fe24ae47ef86f50cee19bc35d86bd20421b8c9608073259a4b2c93c901aa59b06841ce52cba03e1aec81086b9068a47bc46188c9123e23a445b888704be0b2475592c7200610a426680e71cd94b1e25086dca58b32ec65b92a3085216bc3278655098613348f185f123e239b2960d0250d72013494d901b252e230c460891f123a23dc417866d00ee1d34011801f2046400c771853f065e1df294dc04d25424afa37ac6f5203649e402692c525723f7c35c92c7009a4b0441b88a511964af494d844aa58f49e41a2804d25763c941b392c5a04a4a5c460891d105e4b0603b802320061a4c36b52bb809a154c22588c1118e247447e882f10b24aea37ad2c103420e7480f92c125424ae47ef86b9009a0d1496290250dae19c434986912006408c3a686f5117a23a447c88870cda097c37192ca8deb4094811874d068a3f7c35c901f0852133473686f50cda23dc48f8881258e097c965d021058a1caa37ac6f5203d4b260db8f58a58f1ae4440825f0592039c75552c586ce4b0e9338f24a5834a8495c8fdf009a4afe03b8837114a232c8f752bd8ce61b5a95cc04d0d82463c1378f25068a0d9481292610ab22304463891d11fa20bc42c92b9203606cc95dc077000a05ba95cc04d2542499c03b529da01e013413c8fdf0d8209b494a82d9058a408475586b108922304462891d122620bc42380d500064a7403b52b78dca1c4a95ac36504dd4ace372872aa2fb07548be52b18d8249de34786d6a3bf49dc38747ab804610ac2c085210f56408c1978ee28f230a4c1e5478da3be22da335c7910cd61e32957c0230b011eae011842b0b02146c81186910f554ab635f849508ad4aae10c8f58a54716ec2df851b09424a8a94fc03f253d4aa636086d6a54f1b048c752a58a3614dc951c42b20054a8600d8023003e3b8c80185370d264a7e2508440a53b070c7ac529b8a9a1ea294cc08900314a5e35a855108954a5616d918ca5270b6c1365291882218d4113528f8a6e053a946c2b705560f2a945d13311854a261649020a50f22944655285801a0054941c539065e054a43fc87f04bd4a060d081e503be406c771855301fa05b293fc6790e5149f645288cb089115862b285610be149ee1b39024a4f307147ac52778cf21dda2c0c6890a3e10aa2bfc57f0bbe160293ac06d22a549ce2d392718a1a15f2937c02b24db1484215526b80ae118c2ac9263a4c2498c0b752698d3a14d48ea526783563d62932c021003a39b20b6c44b02da498e92188c6a4c31ad42ac844aa4bf076c92ec05d010d)) (q (ReplayFast.packedGroup 6 0x230448e882f2036379480780770046400c349839d23a24a24943484fa036403c94b884ea313403c950807725421ae465d8831106e247c45288b711961e4c22590210a9a1aec36b86dd0cfa19cc33886930d1e248c951872b2006407c31682df258a46243f341259bca3c9493388551e4a3f7c092900f0d72406c6f292bb069e213e9689024824b3d646f292a110aa01bc792863f201e3f7c35c8045001a005465b8077106220dc48f88a5116e213c4659261089640942a681251dc64ca40a785bb0c1e039c88148e58ea21e8a31fc1a1201e21547ef86b91bca1054022926503ba060c0c081d51eb2406c771801f00ee20dc45288cb11ca4a5c3c9844b204a408498187a720461f7c29190270c7e1682932d00f10aa3f7c6f28415008a3c94037929b24c94b4635e92dca4cb379480786b92036154c22588c1123a20bc0d0807701ce499294dc1a1254201dc0f18ee31eb23c940d08831106e247c452884f1196498481281258d7a03f495080e71cda07fc09286d70d261a4494d900290ab379420a804500d221540348f25263e406c20a900f25a20e72995d2f10f254b461a2836525a2409298fc0691e4a499c20a92a100d23c94807804500ee20dc45288cb24c240941b2839c90ab3c943608de5201e215496e52bd881a088a8f9c01f10ef4cac03b485583421b049508077265615342ac902506ca20ce95e87a8882b105403d86dc882b403c6f28855082a406c7f881c9135510567f8841500d209e47ef44159fe209e47ef8ff11e4a06c49508045001a00540328eab1eb2086403b8831106e20cc98f891f114a244c45b88cb10ee4ca49308793029e409481081fd0482105431b91f3204d4ca629c92a4a63f1b040228831106e247c45288b71196498481293290942400c995854d263e146c996c42b0ccf199c224532b906e22944658446a6531b0492c887e90ab21540348fdf1fe209e46f253258cf21caa931c559069a498a42ac1ed008a3fc46f28f2504f23f7c0328eab0d8206849508077105e247442188551eb2086499280651d5601141a2932782d60024069532584d60b1406b531f9dc64c7c81193238d124c86292842aa63f1a443a8877d0eee1ea417a83e706714c763dd8b5ea5731a4c34890032572408a98dc8c1123a23742ce40e5843229da039c0731bca407407293198d7e126422b5251a4a203522a5c1d3010d151e2a385d70a95238e290802b0b3a237c471891f11d222dc48b842b0cd21e3a98ac5d50af14c3e37a876493030864755487f9dc63fc4811833f061e2602072d00f00e6379480e887f01ca4c3c79292a71fbe1b7425684a520364c548015317a6263b8a98ac6b900b206847ac81bb1dc6040493d844b1186247c45b80f11cda00a4985c5812616408a989c1bb1eb14c3e98784ad20364c460d78f58a61f06840438031260f3b8c965c1a31eb149ee2a6855124f6066a2cdc55300ae112c460891d11ba230c48f884f03be4a047718f5901fa00ac29081250462166a072d01d00e63794807887f01ca129480184ad203603c47368029260e4a9c7ef86b901d64be481086bb0dae1a4481192cb0b014c3634891d0a60f40740398de5201e21fc07284a5200603c47368029010a12b480d8f2500ae154c98386b90896230c48f88b7109e16048118f5926123b8c985c32f073d4c2601480fd0a4207fc0925307a01e406c7928553203a3f7c360826f06ca15fc4dc53038a9a154481286bd22d94a1e35c834506ce097c8128889250e4a5a965ceab00a64b2a97fc0530aa60864225816d118a0024489884701a103960728f2503b2021c01a8031005e4c1a072d2ff1fbe1ae402c80e51cda4c0c043803500624c1e8018ee31cda32dc7ac930503fe406c4a08521041e18544c753059dc639b465b8f5903fe250410786150c1e1702981c1e503be01fc80d8ee31eb2154c07e802503fe112c461891f109e049428d85230a42408c80186910881039601780e5010e3d64755821925014bfe360918f04de4964792834506ca408c02b90250e9a1ad42ac91cf24c121fe7f8887f25fe068404380311dc64c060dc8f58a5ff12b497ed01b25f7071c7ac487fa01e21fc333867d25523f7c8e8902125f3016407880eb1cda3aac04582c925ef1124978c0d524fb493c462487f9fe203c493e887f1e494bbe30a820e90ff403c36e92f11fbe129480184ad203639b465b808501d63aac43f86bb0d7a408481282c9069615444bd92ef131521fe80786b900b200a497b82c50dae1a448118581070e21fa97bceab12f60b2481092f58dae4bce338872aa5e312b480d900f196e1b04137826d06e240942a892ef810a02044dc818b0032036c14880970bce17842bc527d81e239b47f8900f02b2015c93e8fdf0d720d2436e84ad094a406c80185530052112c461891f116e160481186910dae1af41bc857f168149f6807805701e239b4360826f068a4bbc256901b0aa63d6493e92cd118e3aac47e821910b205c2977d2eb200600a436086db0d1e407c2668429116a2474460927ca5db088c10c895ea5d71b042529234a5d300ac29080fd085605bc45a92d7923a2152960c03b2581473e46491cf0f1d14e629b853925ae400a973c32f0a721df2972c36707394b8e193831b07954b8645b8521123e237c2d052df8dc6439a96ec6d70dba1a4c25852d3917a) (q (ReplayFast.packedGroup 6 0x1b0c9a3535fa6be406a93fc6c30fbe49fa943d02520461d342ac928724c14d9601a84a324bd4d7e0b687cb03ca26aa43fc87f11694cfe22e8463010e00d48015267858a066410b80e11d561e4c462924f01ad465e93c8ff08f97403c3e59196a4c702142205197a0363fc4039914f00e611b477186ab02da017c8cb90250d96498c79285530896231c47e885925460d1413752639dc6465c812816d00be45428cbc07308da05b42a892971186230448f891d107623742ce851b0a46148481190030d3a00d422184c302da24667ac80f101d639b4755802503fe022c052485b8c42465a3e5cff11dc601cc80786ab02da1f2c231900324d2408c19f830f24c6076c79280fd10b640948a7816d03b63c947ac8cb700be1b2c0758eab1bca0864521485b8e9a0d342ac816f0f1e246442d52639dc63fc40b68073201e118c801926920460c3c19f89848f973fc403987cb229f09ec7ef487f923a230422447cb9dc605b49318f2503b621fc801802b00e61a0c02e900f197632dc7ac92c91d56243c93388c30aca247c45b883b085210ac261852520461f2c0b6805d00e632ec65b826f04d219bc33a86c705ae40841148733229e4b0c80f52c981d605b2933c02b00e61a0c0b6805d197632dc48788c3123e22dc41d84290856130c292902324ce1f2e1b6836901e239b40ff808b099a028c80f82990d2e4b0c38a86e90f960f2a933c16d00ba01cc65d8cb704de09a40cd866f0cea1b1c16b810720424b0c399901ea2a30dc48a8490f921e1e4c13686c7204121fe0b69269094621fa931cff11dc6403c0b680fd24c6409493c8fdf00be499a93cc27b00e5499e80786cb1eb209bc136834505b2243c75588c7043223f442c816a9bcb09c41114991a336230a0b6c0731bca0a147f8816d009a4cfc807416d9bca01cc1428ff104fa3f7c0b6806d267a3c94366826d05b23aac898835d196e3d64111821914d505b66f28991203649e44c892c91dc601cc80786ab1bca11c40b6854d08962314489884711822474417827d1fbe0a147f8926700d201942bf8eab00ee4d8c001935d858a0352933c0730da212dc6f2900f08e209f47ef82851fe24ad42bf81d5131926469648ee300e6403c3558de508e205b42a6844b118a244c423827d1fbe0a147f881e313223c941b18069229a09a410b82c505b2035c75549919bca499c039900f0d563794238816d0a9a112c46388fd10b2230448e882f04fa3f7c9ae80651d5601dc0028990a6bb01cc80786ab1bca11c40b6854d0896231c47e8859118a244c423827d1fbe4d74001800502de0d1413482c505b2035475552c99bca007c964935da01e01cc3558de508e205b42a691f3a6b2112a4c8d25b1eb105b60398de5201e11c413e8fdf050a3fc40b6836300d245f41348ee3121e007c46088c5123a244c41788471322068403b499180e6379413e8fdf00d20a147f8836304d20b6475582c50637066410b80d682db01cc6f2900f08e21aac13e8fdf1e4a4d7c0328eab0636406c0d98553089623047ac891d043220bc0b6800500ed0c6e6f28f2524ce01cc79291f31dc637941428ff126be078c00a900f04fa3f7c65d8cb7132214dc8c1831b064e45749ae936386ca4d6e365826a9323379403982851fe23c948f98ee303c6403c23886d1200612cc011899126b61564812535f9e4a01cc6f2900f08e209f47ef82851fe21b4495a90250ab24d7c25b8b5aa6bf3794933935ea6c309bc136835722b94d7e6f28073050a3fc48f98ee303c6403c13e8fdf256a4d768128559134d02ce30c80b2a3e73794807801f034a47cc9ad9024a3e701cc6f281a508e215648f9535b80e63794238827d1fbe0a147f883650d9609ac4879359918224744178076a4731b2491c53578ad24d0a9aac68324d94d4e88a8416a36f46dc2f881090a314d4600b8154a69f01b489e527fa4fe1e8a9a6c6cd08b14b6e37492daa6971aac224534986c60e729a3c7df0f45482e03483712415243e16d890ea68b154c225534380d611529a0c53703c616f299fc04b00923f7c792933d86c644c2048c0910be14cee033845aa56b1b2c95a51f78dca47da99cc6e70be147668ec8842a54703f40d4816ea53b077c95145738ae64a7299bc45d08ad4936035924ca66b01ac2bb8458a66718442a253318d7e4cbe0308456a63f1a242928764a607085c0cb52dd81d63aaa968c0a5059220e4962c0d5257b247442152bb802e038a95cc2c915a14aae0f092a38062021a94fc5350b7910563498414a03b117436d489f801205aa039d01d00e6213e22e86dc882b14dc94f41259262227c1d54073a03a01cc09280611bca01ac79286bf082a406c95c86d6882b125436e412580e6011480e900f082a049402e805f00b63c947ef8eab0d72213c94d901b0aa6112c46388fd10b23d6410c81af02e24a861a2839ca53712b436e5287869e473a940c1af25fd25d64a992bd12e9215607e81a90a4200ac09445398a724754801484fa5564a0231fc1bf0a461672092d01d00e610546f288551fbe403c31f8125109e018c0228f59036e3b8c943839ca51319d436b5287868a0d7c1ac86b9197632dc1cf832707964a1c12f8889114a232c3c990210d760b54376872aa50f32ec65b82c524cb0bbc8c4d28d01f1213e09280631d5618fc42a8fdf1bca10540229189109e) (ReplayFast.packedGroup 6 0x44ac2d0405582da02140e6901b02da215c0ef8ee31eb24b7407e8055022221740b6806124b6216447e888511920154088816d00c201cc356825f0592220242bc16d00aa0444030885711930d3c81286c908ad215e02a81cd2036044442e816d00c201cc94e80871dc600d480188178d0611e497441cd82da01540888061092e07340b6929d260d07360b692dd02da015408881cd204a0d3c0b681e50222125c030929d010e03c4771801b1eb239b407e821902d6495c40b88569183465c7ef485d90ba05b2440c2c72041084e0398ff10426453a42ec54d0aaa0dec812421382da044403086cd08ae05b404281110d9a05b4030826d05b20b5c109901b1fe23aac79281b5196e4bb240ac6cd265e05b23c5c8810b39155e015935484273c940b6811100c2125c10981e5255603c47718f5903464c1229cc061058f1b1422b421380e605b4088849700c23fc413d91531fbd073624b856706f505c6372870e822305c4088901b262e0734792810102da00c402e8073201e044480d846d0a7205c40d086ab0da209ec0438ff1095e49ec22588c1123a23740b681a11eb203c4109851b047e1662109c10102da00c40398cb7029e487c894860f0c36407c39f880f204d0736088901b262205c2088c16d00e6403c0888463200600d422e898102e2068465b9365010e03c479280151eb2068c7718537230610f42e0814f064e182c109415b8d324b02088c16d039a3c949b2900302b63b8c464817100e6403c35580f101d639b4755808b0222247c4618448822300ac45b88150856044400541cd82b63b8c965817082b705b40188171034226040ad8f2502024a0c8118073201e1aac1ce834506ce40943a681cd239e112a0e6c16d006205c40d0898102b63c940809283204632dc02e80eb073a0d9c812874d06be0d149b2900301e239b40148eab06fe16140868071039a2174498892f201e01cc355853925f2232465c854d0aae4844114862f0b76146c99488bd11d2221c486891704be1d843c582c70fde1f720adc171034205b465b815902b6016c755807b1eb2086452c82250c66211e31785be903b101c886415b930205b4464853902e201cc80786ab2556128c97c80f101d6400c8108f591cda3aac10c8029103a056c80f84cd085222d448e881124cd207603986ab0cee19bc36192e7250d056e045815b08962314489884725fe03420adc16102b6495c40e88e9110e097c97fc2c52565499e460925702b6112a4c0d1970a7305c40d08073201e05b47ef805f267e14e2487c035010d14e67ef89810a72499c4628913108e05b40b881a101e203ac7ac8e6d1d564d240458f250f970864069453982e23fc497e8ff102da3b8c018805f02e206848078cb70a724aac25180f101d6400c7368f591d5600a404581ad121e1f2c792498182e226047ef81a126924b2c79251e185b64782933c16d1112409402f8171034201cc80786ab089649842a68f2506c609bc13486c724ce40824c0c17126023fc2464c16d00e61a04341902324d2400a444c05f2569166e452888886e31f7c3d341718b3601cc0b6837103be3fc48a7816d00be01cc80786ab1192406c236859b06e2074c79285530896231c47e88591eb24bfc365826f04da0d1416c898102e14bfe0b688c9203601cc807846d0b360dc40e98f250aa61aac22588c711fa21647ac81df1fe240941a6817104324b721b8c073201e232480d846d0b361b441b88995095e465c952919700e611b40b680310d5632dc02e810124f6112c460891d11ba167428d91b301e2487c89486190c36407c4cf86f913810dc64648073201e406c236816d1fbe017c35583711e4a154c4dc857f0d9609b407582c51d564bfc7ac4371919201cc807901b08da05b47ef805f0b3600c465b810106e2230448e88dd22a2409407885511372167428d91b32206175c98a437182da017c039846d0d56112c94b854d204a0dc40cd48c982da166c039900f03c2232422e8463200614dc8ce91d50d324d7c952816d0b3600c40f0900f11921174039936b1fbe4db613d8ff0a6d705b49b4c05f010d4d7e018805d020246cc00c80bd0c32246625e84ee919305b40f089191fbe49e47f888c925494bb69768f58a54b05b47928cb701d63d64755821912be088c951c4090739232648c8fdf24f23fc40b681e1132a128c8018539006201cc3558cbb196e040497c80f101d640847368029073a0d141af83592546230c464891f11d222dc44392a50852097c8d98153099a0b141f2901f07960ab417752a382da00c402e8101003201cc3558cb70896153490882290bc218d404b82d50e594a861ab83ca923305b402f81e1196e246479280eb1eb23aac10c895f0446498e16b840904d124660b6805f03c2265425190030a7200c465b8101003202240788e6d0052243c3e5c8c3123e22dc41d92a5085246cc90f84c3099a07f430d901f01460a6438a453982da01cc33e86830a71166e039900f26be11b43e58ee30d5605b448c81d91e4a166c2a99003089600d4460891d11ba167428d852320461a74931491980e6403c9af846d0b0a1f2c77186ab0da2265425789191e4a154c22588c711fa216495092a2923324649729024923305b401a807308da154494b88c31182247c48e883b11ba167428d852320461a7422184c312314d9e0ff80a4a68f)))) (q (q (ReplayFast.packedGroup 6 0x22c06a82c505923d8497988fca04b017422a925f123a3d6c7ab8f5d169e154413d8f63102a3d42811c4c923794086234845f200d407e19a8540a037009429084c9084d403e26184c90996400480a90038d3210fa7f8c02523353f7e7ae84691ead3d667ad84671ead3c9602e845524be021c0e98f2516a518ee5a8863b0c7a3b9473781ff13fa083c10685d5075a0f3487a8b5114aa190431e890c9e4b000448e89810d2610fc261891d13021a4c07888fd1e4a1b0436c4f259eb23f747548ee11cd6405c0288f249eb305b42338ead1fc23b94737902b1e4b022c0ff802525a13b8e05580189d57448c9a34e6d820248440cd84091bcb18bc87a4cbb8c1e0f949004cb98c1e083a48ec91d202211a48144cb785b6263e363826c93032604808845f200926062398467200125fe76d81ff1cc924c6164925104bd24be31b85be924b3b9c2348ee0923f2144005491d88fe119c809491b8d7e116248bc697258524562fd91a491f31a5c47c49138d964812486c2372455209e3d68826921307d4881490583ee3792481c1bb261123f635d86d891f7040c8fc419d83860672478c7ad235123be3d891b491cf1844481420383e2080a10dc1f30435087e0f9821e840b07c4102420783e2081a100c1f1040123561c09100843b07cc10e47db8f5e1f6a459c7ad221d1efe3d687be8f831eb43e047dd8f5e1f722abc4790aad21ae459886a91a323c447748a591e22342410c8a51041212e452884a908322944204837914a20da467c905119d226648d8898875724941d548cd924a23322e9c9310ba5226e498889a914323f448a487991fa21e241dc91311a9206e48f883a90232474408466d91f619b22e9c8e70ba50eae45083aa8017206c00548199032002a408c81100152086410800a91d319e438848c983ea4bba460c6c508a51e4e0298792917b078c94248b78b4649021b7c46f06dd221e3da91fc910b01648f748818c5a488a3e9c7b10fa52176035916a90b301a48c7484380d64592085c1f902151d6e3da875a8fcb1ecc3f247e78f661f9a3f4c7b30fd1192e11b864a841b07d4106420f83ea083a10ac1f504291bc63db86f08fa31ec43e847cf8f621f3a3e6c7b10f9908960fb8224845707dc115422383ee088a3eac7b10fa9205e1f090fe902b01a48a8478b8d924cd22bac069254d0e5603292cc8647102c8d642298f6646c2109c617223505b602980591d450446270843e812f0efc1dc8374800305b4000900f0222014c96e40738a1a15e202ac17500310006000816d00aa01cc99e8ff1102a125c97e407382da4b7402a8fdf00e609ec7f8816d012e123480184972036117400081a100ba01449898ee3072a03c41a2825b1cda45340458029042e4c2c06881cda57a22d204bc00102da015402e84550ad2406c97d8ff1253a4c5a000c00102da015402e9153000205b402a805d08aa15a480d81cd012e3fc20e6d2791fbd025e0b6805503b2017465b8073010e4a7401a802f1dc6400c73685211eb211e40ff898f25de2502000c16d092e00047ef86cd039a015402e8031020200648a0845b0aea084c65b8cbb045244c4136902106d20a448c980f122ba025c2ec865d00e61ce43999027203e1f244054213842605b2114c16d00aa017494941cd82da125c80d80011fbe1b34039848d2006117402a805d1dc614842ab88b7123e237c3c5400180e608a40b6848d20061a0c24b901b08ba01540e68323006204041ca80511d56205c2a680010a36147c0a99023065e4db240bc055020205b4018805d0f0f4844335c0d900310e560b68055228240940e680730d5a09ec7f880eb01e23aac736808b00520e542a6930b117a23a4443891704be19ac16282c90fae1cb4810439580e61ab40b6805500ba116c90886c5042e4084164925304bd0c8e03986ad045205b42469003092e406c22e8ee30aae22f44748887072a097c0288322872b05b402a805d0452125c80d848d200611748a0902500e61ab477188e30a9a116c362902105920c8e9648eaa86370a641774229868a08a48988fde84bb0c8c1e5422984ba05b424b901b091a400c02a9141204a07341a58ff1068a0174964831b1dc645f42ba834502da015402e914d042e3aac1a58ff100e61a0c65b825b01e208a4736840d0822022c1ca897f01a20c0c1978787108a408c48f851f12121d9218dc34500aa4b24755845d02da125c80d848d200601cc0e685210aae22d445b825b123a247c42188df0b3a153418d41cd80e601540b681d926d901560b680551e4a07340278eab00ae403c366821380be0b6413641cd839a05b402a805f0222084c3669336839b205c0b681cd2036015402f8f2500ae0c9c807481782da073480d805500be0444193c6cd05c7125c22b41cd9e4a4c4479281cd009e3aac02a816d00be015c80786cd04da32ec65b913106ae0d7417183cb068a2224812855510b2115c40b8ee3064e0e7a42cc05502da3c940e68057201e44c41a2805f0d9a2224812855503be3b8c22b881780e61aa40b6845d091a238c80141cd9e4a4c447ac8f2502da0154088805f0d9a09b40e688171d5632dc10c8de512bd205e16c8054839b01540b6811122620d1402f86cd11124094792855500e6077c77188172006123422b40559e4a3f7c46081cd20364c447928fdf1182015495248578b02) (ReplayFast.packedGroup 6 0x22f42de93411cee146c920868108554066226815f169d403e027890f01a6022c72981ad1ccd3f7e0278f571cd60864045898d01a6068c0d792bd1dc240444698031201e24bc27f4f25801603c48d8844d0c7600047918f291e3a3c344818e5100a6221401a808b118a493c41d80d3132a08d427f87410986400c795490fa2ca3c9413d910e889b113400580010dba43fc8138061121d113636e844d00be4d340058001121e40827acc3ad06f90dee1bd80d4924b00d4349843e889b1b742264883859228ea2dcc957250a2622226d1b1000218ec005844d0b7244048a788831fbd24762f08660910724740788882923b086402790210116034c42488790b7e4d0431b8925034607fc12045b9a04200d40438015123a453c027834904f603c48b28fdf110606b404580d31092490c0b580fd124a14dc2dc814f0c1e24224c0c6ad0d72404a48ecfdd08d23f8a441ce7108d239aa226c00b0002220c22690251d5a46b42338ea89107260401a9368889b002c000863b236224744c086930899212e42588d6889b000480c8f590432013c48e88fd01e246a404580d3249e231444192a708ce3f8481586b90592113412f816112ae25dc2068222a54f40448e781af135248144ab400b81e2002a952cf270aa23cba949c44b250f231c470859ea50b102411151efa3de3d5a422c2f70215199e57281691599073617d810a8017068431d8001001607340f088450cce392c7538e8f1d2a13240ff89fd168e186410746678c76002c0e681e10002068442291b12306199c729821914aa01fc03c91608ccf000431d800b039a07840d0884523624a148c1808b005213240278b4f00fe01e48b08a55043205947ab8811104222d44658666a50b460c0278e691dbe3d5404580fd004a086493ec37b01a549060278e69200e3d54800808b0d560864911c44923f349f406951839ca23c8c79091f9011600a42648053014a20e441e91c91172199a422c845204e46b48c14845a3624904027922308be39a476f8f55011600940ff821901a62114424881b10f2029427b8240a447013c8008e6b1eae47f401484c901160864052922310714906791845f1e410dee9278818839b002c31d8001130207347258ea71d263ab41bd8ea900ae154c9418eaf00022604920528380521aac8119279a516112a915c611205b150c5a8c5e709d507360e691ad0002002c4c0863b16a240447938f5b04322d3c52a85590446089431a902d08121e9a5a8c001039a46b400589810c7649e49158f57239e08645a8927ba40a295293cc0011ca23c34790863d09922d445a392678c1613ac92dc5e10cb921fe01490230d5621fa481ce511e523c8c79086ab00a600a443f9022839b46c4000800b130218ec92d804f120600c4933922b0399499e0279001202639ac7ab900f0052408c0458219116a22e495e883d01a2498e053916b858a0c6a481c0010c76002c4c091b124b6013c4819005205239bc77280292046022c07e916a920748ac80090131cd63d5c7708029204644dc481525b9ca23c347938f291e42495e31e925389924946014902309fe20ec45c41cda00a40a47378f5b0f9600a40e69022a21b39447938f291d8247e4790808b0aae00942649139014926064c0806112364434802847520514906756863b1d2646b4754922b8aa62d3a1bdce9306f63ad42aa8b5aa4474af40695161844a177c8b051f99ca247e4786521f9ca2154c73752058c5e08928fece6b1eae07fc77051f983fe3b023e5ce6f1e4e022c3e5400b80162d4a8f7cf5b0aa63c328e7d0110c7a3d5a8decff3205209ec7f051b58a7e23d28d8c06108a946b6030891aa35339ac2338e6ea2c3088c11283b7077217840859160a34b18d4115400b8dba002a80ccf2708ce3c8a005c63b00024064030805f21fe002c7ef501980024064757902521fe07949a68ea504f63a8a80cc63b0002115448e8fdf03c207949349101067e002c8a78219234a46b42348ee1235240628d6d0331dce46a61878a42a34b498c1115197806a475421e866f04da09bc16b82d106ee0bec00c918f897a457a65accb3196a17c28a7cf2908d23c8a005c91d03ca44040f081a1229e11a40298f291ce23f8c773834901fa0864045802502d6490c005511f880e447a8b2cf2904323d728a7d013220209ec7ee510f9e3a08647a84f259e3e08647a94847899210a2333c667085118ee8a7805d1e4a00440cd81970812443c018802f006a000487a85df0baa18bc42385430c763d6c7658f550a4245944d2510f80ba443c48d8f25006a0044000898103b6065c0cd8409108e43d28c1cea908be3a9a887d14f00ba3c94008819b032e10240008035005e443c0189165131945ae40888b4a2cb000487a85d50bc218bc10784eb16a227f45a3823b1eaa13247295151839a034a8a7c07f1e49443e02e910ea24739942648fdaa2373fb42648e66a21f1154810d021202611d4800510d88fe11cc8034f258dba017422a8f250002021c92f81d903a624747f98ea51fea3fbc7a98edd0c7a014c355844911862314899883b0aae13fc7f687410986400c7fb5103a1d60872880cff508d23fba87fceaf08d23aa2813ceaf08ea3a9a812cead08fe3aba792d25f00023c94812805d08aa3d6c74a8f591eae014c5a785511ec61af440a8f51110a231492780f11ca6)) (q (ReplayFast.packedGroup 6 0x174078884b0e822fdc06b80d3058a022c5fc8bf51ce60e7c17783e3073a0ab496a4bf7a266014410b81970332484407d834504be03348cd8bf71cd200ac7264bf7925e009476f487f97ee22144639243118a493c028887f1fea3d747949165035a0d24993487f80a209ec078887e97ef2214462924f119601440ed80f110fe09ec42547cb80a2404c800827b1fde07943e58f571e4608645fb80f11cd52fde0459151125d1f2e800901300a2017407890071cd5131622e84a31fc240447ad8051110a2314465924f237a131407887ca898b01740ec80f11cde022c0698217032e484407d85b91dc90dc60b5800b0b0a12bc1b88ea31d5e3aa44c0816d001611740008e950c7a131474981af0aa64a4a43ac8e1118d131602e80011d2a00d4005845d0989153e94b853d8aa24a1a262c63d08922314463883b11c213fc3a084c31d621a64221851b0b4216640e381bb0aa23a9474784c51d690dc6005816b0b0a12bc22e800106e23f8c7ee80530d56112446288c7107623843a08fe50d323d4401a863d09fe130c221851b0b4216640e381af037615447ec8f1d1db63fa402e84c586ce45f21b8c00b02d61614257845d0002014426283712026221446288c71196493c41d88e11eba18f42a7884b0a7a3ca2425c05d01e239c404580d3042e065c90880fb1dce16e6012882086e30004005845d14ae21d401a85850b722fcc44288c5118e20ec47084ff0e761d143a084c306e247bc7af884b0b310dc65fb83710a7b06bc2a9859e86e316146338c651e5a3cc479586990dca110c38787130a3614f43e482bb055a166490092a511f60dc41b083ca97ef29542d081af03763b025f9c58500023d5c7918219254d16e62c280010c7a16e25a7c86321bd21d6028803500ba03c443a888511862314463924f10762384487863d09fe1cec3a2874109862d3c0809211042e4a640694b4f94aa16842cc81bb0aa23bac7778eed06ce0dc252ac51b08861a6434e8ee90a4640e2487c0511ca6022c0698217032e484407d8ff11d9521d62c291cf10ea39b45c648d38762480243ace6b011616148e78f5700a247f477081bb004a21045a784c30996237480a85a110971a642e9c51b088516e68f78b88898b05ac0058585095e117400084c51fea404c44288c5118e20ec4708f5d006a18f40e384ff0b42130c28d84430d3203c481784cb1ce1153e0d080350c7a13fc2cf85a10986154c28d8f290886074c34e8ee70a4640ca262c00b02d616142578a570989147634c8442898b0004005845d098a18f402880350a3a09ec7f78885118a231c927883b11c213fc39d874109863fe47fb86990dca1c4c22182bb0a36399c2d0808b035e034c78f821700ba484228ec00b08ba014403d80f104f63fbc76e8e67110a022c01288c51196208492780fb01fa034c9818f1e898b09ec7a9416b801611740008497091a05ac7f18fe101e229547ed8e65224649420b5c061000205ac757873b1cee3aca0b5c00b091a018424b800100a216e40b59029200a02140788e6f125e401c45a92bd0f963d6a0b5c0510016123424b845d0002243c52b80f11e4a3f7c086816b1ce245947ae808b099218f4069884b09fd05ae02890191ca22fdc5f98e53035e086426292bd25ae034c06b800904b605aa262c63d035e21d446988dd048213fc2d0859f07a6181410384c50a3a153c2e95019811624bc01484c9116a22e495e883d24c603527efc0f100a240647948ee71fbe39c280cc051221a406476592571c9940667ef90189e4b01840788f25006245f4080921106be43d42ef85d50bc200648af83b12402489c8d99023865e1502792c06101e2014479280f120453c967928e70a047401c72690199ca6403e31e81bb2031401e045892f00522d3c45a490f80161234000900700c2116c36288d78e764022420c4ff014a210446b45b980a2002c2468061092e117400091bd201e295c8118ff501e239c47928f29036a0d2448785b89e4b1324014808b1e4a2d3c28d852110723b9c052803103fa46ca792c08b09922d3c792502384f603c4811863d1ea53f7e015808b09923f7a811ce67223649422e9c5d310c140669708556a01f401c13d8fec9fbf03f429088111e4b22d42134e778d8a116a5a7d2bd1022034c07d9302964b03c47374a57810a002a52ac63d1ea125d620888bd8c6a43d231dc60b09d111362268ecb1dca071c76e444d889a3d4c0dd8ff2889b06e40e08f5a801739dc45e805f089a002c31d8087006a00bc018934d000229548c1487f9fea399c43f8fec92a704dc085492f8052408a45ec63b125e1134005863b117a295478e48bd8c76002c22688bd235a254c029800101e2221446188c52266493c4ba8a5594aa2632523ca4714ae05745934a4782c2057c5234a55969e05840af8b25250a29524bace51011603541648f2d11fa19f43498f210052211a4a9cf2319663f747ab821912a606bc4ba9010917b22f473bc63b125f3a4c226800b1d2a26540d78ead125e3a545ae823324f525d693d85be92a7254c4ba822304b610244c348bd801603c48d8844d0c760004792804f1fbe22f47f1910f1cca1aac0459222917b000431d800b089a46c479280f11fbe26340278885118623144639133249e490c807901901a6035c00180090116096c0b98e531ce2487c0d18e4d253a) (q (ReplayFast.packedGroup 6 0x1d342c0878f114222ea424c0b323c2000c00580010166237c7548a5710ea3ab425688491d5d21d640a8eb50d6a3a5402f845d0c7a15444258eaf0d8212942ba826f1d4e3a941a281c7136e238c7368e8e90974784424c73b1d6516e617a83388b431b2c13642fd85fa221a2ccc8b9125d12be149867a889b042c00c444b84321564533416ba5161e4a001c0b302d6000c00584ad0896117402f86c104da0b1402984af0f26231492780d501162c920b5c44d0016112c02980b300be117465b90310f262314465924f010a03c4425816a889b000c2258053000202cc005845d0d5611244619133089a24bc39d89a8895f32dc815444d895e128c226453d858a05b2257c00100be32dc46b444d8002017c43a40d78a7e110a001c44b00a61114059805f001611742c280d7084612bc360826d058a000c444844d1ec64a5c462924f01aa022c0788e52889b02cc22584450016161406b8423095e000c2ba888900be0004360826d058a014c22e85b91e5e4a5c462883b01e22602001c00b0166112c222800100be161406b8423095e014c22e85991ea6000c2d08f530b0a15442a781a1036a113429e8f0c8007017c360826f068a09b41628585088a117400185a19ec620548f78f0d036a02144dc400380a61ad494b8551118623144639133249e228406a878f000619a427d84288b3302cc02f800b08961114000858501ae108c25786c104da0b1422e863d0b72166440a8f1f038e02144d545998b32168479745b98aa621240b645a180a61ad42a79281038e3c7a2ccc0530b323ff40e385b91dda074c5fc45998b0a014c2a8854f0342113429ece6d170d035e000800b0b3214f431e80b30896014c02f845d01ae22242d086c1094a15d4136900d1e420b1435a92808b4340d42a781af03763ca4773836322f914f67aa84a51eb9035e00580b3089600042cc805300be117431e853d0d8212941368fed058a071c2a7900d102a168479080d70aa6212642488e1121d14f6000863d00a63fd40e3853d0a9e40d440a8f2922ca24142a98a668a7b1a9436584490a7a40d22ccc44b00a60004059800b08ba1aac22488c5118e20ec470897f00021d042cc4a558aa22e222ccc0b31112111400585850da212bc02f80010e7632dc01a80b300be002c22e80011ec240f431e855109fe243c5c3859909863cb40428e6d14a925fe355873b12fd2dce33a870e92ff014c22488c711c22314927805f12fe09b416280d5011626a602f8cb701e239d24bfc6c70d963fe47b0903d038e18f42a8859e92071e2459c416d809e05b2225c00b0896240c4bf9013095a40424bfc497093240a2481c00b089602cc02f800112fe32dc481497f80be125c43accb70e7640aa225c00b0166161402f8a5712fe21d47ab9013094a2fcc2ba844b038e3fba4bfc0b300be32dc00088df12071cec80b48df816621d602f913c8ba723742cc84c30ba516867aa82191e41112e00091cf17f240048088001239e3b8429089a9134a18243c085df0a850dc649191d082e71aec93b416d8432035a0b5d1651ce2022c06940b3801605ac24c81731d463aa40b686b90016126475484ad1d5a11740008e9501663a4c2a9890f10ea112a059c001001612b47568e950c7a129475384991d52117402e837101e2392c01484c90166071c0dd8ea51d1e45f41af92111cda0d9c87a8eb50baa17842a884eb16e502ce02e8c170b42146c2908e8f006239b4080814f133a02cc00c45a18b4244ac21348dd910a477427f43718342074c2dc8e8e82e7002c0b5849902e63f740298001095a3f8422e8f5106e23c742a9844710ea243a1b8c00b02e605ac2568fe1094a3f6c0008f510c7a021422e805d01e23994891808b00520dc44bf88408b7300ac29085a111be237489991c9265905ce0b585b902e521fe29084268b73002c22e8001110a231c47088c51076493c461881b1196014425685b910fe3d6c0788e6f011600a426480a501a608c427f487f8002002c028845d110a232c462924f1076231c47085b9010a230c40d9133094a020403d80f1120626042a9890f1ca621fc0458029099202948cd842703fa03ec28d814e921f18f40d7859e9207221446388e1118a20ec92788c32266243c31e84ff0992240c0e381bb223639348be8e6d06ce39e42a88b869207240c5fcce6d13512fde015808b09924d9a4c0cf0d1ca218f426484fe920721fc31e84ff0b4213242908e4c90ff3b2c80d8e528b731294256845d200a3d5431e887f00f603c4734808b01a6085c10c8f212422065c76f80fb0b7121fe0d085a10b3e154c2a88f21201a074c35e8edf0a46462c8054173801605ac2528499095a117400090112002021403d80f1239e39ac04584c902e62fcc1b8d2111cda04040cd840921ea17542f084eb16f505ce73580291dc247f429080a52272109a0b5c00b000205ac1b881731d463abc7568ea909463a9c22e80f11c9624bc3e5c8b523922212262c40b079505ce1b8816b0016117400084c5095e05cc7f18fdd1fb6014c3558449118644cc49780f11cc905ce22e87cb10fe11744c088851186232c462924f17ee01440b9916501a6022c0788e7082e711740788885118e490c462924f118644cc0288903248224bc72982190e761d1406b80d31cea39ec162825b001205cc2ac927f1cf12fde0f2859b00a2) (ReplayFast.packedGroup 6 0x391472580a321aa399c81d827504fe416c8398575170f2e1c7a64e67848239146c98d910d2a095412983e31cce3d34737905b04f241cc1548e6c9cdf01a440e4e6d9cce3d340d08d931b220c641e5835f0739399e1208e4503620694839832b1e11028e1208e451c96068400e8d931b2209f4142828320b641cc81d8e53002a01b40348065216a3d3475e81a501161e4c78488c30656206c127814d053207f40514e539cd24d84337825504a60c64154915d07960d741344e4b8482391400e8d931b22392c85a8e531d7a011c03b8831105e206c95e8e6721aa09f4142828320b641cc81d8e6b80da1b349b08e6985620c941274e678482391404580471cce40ec13a905b00da4d748c64e678d7e0904722801d0d2a094c14c80a70986399484e84c9218e124436c4e65891610fa729c2411c8a007472890d5072a416c13a804b04f240ec03b90730d2a20c412a9133065a436c35f86db259e125484e8581219d394603382411c8a09f482d82d91c9b1b341364e4b848227fc7224c6784aa094c1928bf985520f2a592c01d057927fe358804d003a4d6422442bd808e2c920b6c2411c8a0af481d827520b60a0c86a83951d7a011c13f90730aea3d3401090d913fe1a4c84e8fcb03562fe416280f5218e11dc0b691d900ed27fe1208e45072a3af402385751e9a1b0486c8fcb035608645fc82c513fe09bc1a280d1105e407403b4bf98aea3d341208e4503560e548c6806d216a3af41208e45008e03d4863846b16492fce1208e45170f06ac7e549ffa1b20e5475e806d216a1ac41208e450aea3d3436082c5170e431c2358793118a493c4ff4b878db211742538fcb2502433a15ec2411c8a2fcc83982bd20b609f45c34bf3848239141428b87a1aa0acc42542bd9b26364415e82b304a648b4337867106324d848ae801304d60a5c1ae83ca964b4d643c942bd864a0af252bc8111072029a4ffc16d1f9526de256803324bd264e34f825492630bd42038376923717542be490f8cde115a46ec0bf09d9227e0a190f2911305e4085487f80ba076404348798066017c40e484b8d2a094a068c04f257a4b5c44f80d09083177c32e42bd857a093a40ec6c10d2a174e137826d04aa207412942e38d420952120c0f7218e2104867824120b603ac75e82e300be174c78480f11f963a34425909d08ea117c5fb90d5216a20e48c6924d257a0b140b68f4c9097210486782e308ba090482d805f01d600d49759365010e43540f28469232e42d42d3934c90830b8c22e893085c7090482d91e121b2017c0758ebd05c642d40298793118a493c0788e8d011603dc46e90c68b3f1a8412942e390fe03dc863824120b61b3402f8fcb0b3e18f417190ce8b3f174c7848fcb03fe03ac75e90c70482416c012808b0132017c42084c30992427401a848d087a4d3446488b713fd09062e98f0901d63af44258889219e03dc07890c71f963a340dd81ff0c7a00944db90b50b3e243c7a68a57043220fc43c82408b3f03ac75e884b01ee431c7e580f11d1a222486785d31e1206ec0ff863d004a26dc85a805d121e295c41f88e113260764839827b0b3e43542a6891a9327250465c899294af174c78480f11d1a00940758ebd01163f2c0ff80f7218e2fdc052909d098645cc492903b04ee43524dbc08b00a2221446188c51036493c051916b01a926a61598252932306a44c7c00b0aa64c6a471c0fd011600944c8800a9113212c47184a3092e12a4256909d216a431c86a88851112230a471c84b0ba63c240788fcb11c641cc0f286dd21aa263c0d18f4d24be00cc13b903a931f3c247e58e8d03fe250413b820d20760fa41f289818066093a471c6dd04f64352425c84b11c525fe01580fd123e2152425c45d1096433c498c47f08ce435499890b49097117442586dd21a9237e3598930909711742348475216a42740308035010e079446f45d38062174c86781e1109642d40308497010d212e2e990cf006203ac75e805301ee03c48638fcb1d1a25fc4c0905b23c2212c3c990d89303174c86780f7218e25fc0758ebd01e23a347e580530062212c442497f88d2117c86a84152139212e04588c3118a44cc92780d304323d3492f9365095a427449790d48ba703ac75e803110963d340e9897f216a014c02e80f701e2431c7e58e8d0c7a119c045925d0ba6416c8f090d90f26231492788dd81aa0b1439d918d21a9174e045846700a6074c02e8031110a237446288c70992493c470909d01a6129410b90d52422153413b903b0d42174a4bfc05d1f9603dc07890c71d1a18f4043890fa18e11742468499213a494c86a484b9f96212c471c0f7218d212e42590d501d63af410c80f11d1a022c47190b5120b018498c48e3809e119c2a991f9088d212e0758ebd0432013c2c2847f01e23a34045884b216a1aac911484b89ea212c82d91e10e764362425c06111c6123442548e3a53a237e13d907291af04ec1f288a18c32107a425d0c7213a212c8674889a26624bc43fc0f11d19212e13b827b207641cc0198fcb201e3c2419580f101d6093c7468ebd053200a404584f3899224bc89c80a689db13b42ec84f290931f7c7554787805621fa174c1010f0d02ce174898e8017015c9a240038006237c7548a5710923a4c0058ead0aa6269c0d78e948017000c00584ad1d5e000442580b290eb))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5634786d50e254c06010801d17e94bfe22e8465058e350297ec6bb0e4d4bee5e4846317894be697c847d0906346a97ccbcd08ea2f12977c535087547de36191f6a5db07e40fa803d029d408e0fc81f50bba17ac0a7902302994bae2be845aa5d3086449e52e183f207dc2b48196a5bb1a6424d92d589be10fa968c1f903f60062966c1ff192d4b2e9658041006a2eea965cbc5006632c2964c36324954b162b38376a58707ec0fb80e2a5830fdc20d48ef8c260f9c47752bb8aa24c6c94b45d38d9a01b42e952a7865a0942952c0a104094a6634c86970a814a4e3db86eb0be14a1e30a8095011a17c41da9200a50b17ec791527f91fe00dc8cb418f8312063c00c527b8ed61dc433d5263881218cc0c88226a4bb19dc337877ca4af12e425886bf08b5494e204817d04454946319817f044921b6319817f044d0e8e204818d04450a9e436864485470a9c1d182a2a48710444065241a10e38bc23290a4a44711dc23a8e42a117422c70e84832135487e37384c0a3fb0fb43e850d58c3643528cbc61b232d449e6f5902f04fa3f9218bd127062d46d630d91b4a3f318c43f351ef827a2322895c3e5225523c62fb8f2f11e1477628f8b56a3b303d447f51cf881e1fa28dec60f220946d609d9196a35b02f447f51a98c1a18b44018660a32f0fb420f44e387da23fc27187d2a317141490e5183817a083a8bec62b0b5619728b5c62b0cbd459628a810aa2b701941344f498f164d341ba4eb99e92086475c45298a52249a8a8c71d229f101431487dca27318b432f512b827608323a4c4fb0e91448e34d82529fbb04347ee4eab8d2e3aac389511b8c061f02754c2891d51443e3aa8518a21b0d8c034914c9117049444582a0a20301a413450ff8d360942467c609119d134e26985cd0c8543de086820ca1b71a7c34d87d4a1b30a2415250d587da44d2867c60311e1431e1f68210a16b10641d28314a13b043429350738c56198282dc697256d14a646c8528a07b0984909503b87f21f6a81cc3db0ebe1efa81ac3e90176083409681391dd2176403c801923ea40c6075915ea0571414305865ca03b02dc80e502787161062812c71d0fb940760568018a0370bd419e50198a0a02fc3868f4ca02f1784277501589d6404e34c8440a0231064807d1070f81403631688030cbd3c861ed8f210f7d402e34e843ea00f1b1c135500591ee230a7f7c3e91fdd400636181569ffb43a43ee4ff18a22042a7f7c60f1dd13fa6286857a9fbf02ec47f4fdd8eba0cf21a9c25b06a53f2e05d820c9eaf18ac2d5865e9e9b496c2774f3182860cf2797c92b11a2190a3a4c7490fb93cae31790e29e5348841504895912a0b32786c40d1e193c9636484529e47046410146d58cea1b52790d12706293c7e925925e9e3b052420f44d181421342296c52d0be13c263c487da919f18ac78444d1884a17f446784d08bfb0f5c2fe80a10246081a786c0e11bc93c262d1865e919f233c4334eef8d924cba776c69f04a13bae26085f0899f108c2674ee981764802773c03f20053b9634b87790cf21c3a770c03d049d3b7e30792009db7074c9084ecb83821484015915a9d831a5475ec03304a53ad624c91ac841700dc0aa81f5041617c2759c06321ed3ac603192bb033d3abe31687e69d5b019c16341118d42126c08840b380ca02ca755c6790ef93aa6092888b0549391633b932498cf007c23d926c848300e412940a381464354633905b048209f472245638d42158a051cc6720b6090472280a304ea40ea051c0a30d2a474273ac03d1ce9034610c80d08ba71a8402085d29d4f00f434f833704a93a9601d843c9d471a8402084429b271bb414b4c6781460b6c36392f301460b6c363826d001a09ac1208e451b26364475190d5050a0a0c839903b06ba0d5c6334ea3a3a2028a74ac6790ce21df2749c1010656054a2b1c041088115762b1855d0be13a3e29b919c9d1b1a4c24e81109cf7010440e4e79807e46d2088c03b022139963498e649ceb1a54739c32b04a939c603691749cdb1a3421448478d1a211a735c4bb0de1392e35f86d897e70bd41bb4b8789421b6a0b6c6bf09164962051d0d904823914051801b02da43544278b871d1a00ec01c8037213a40ec784827504fe1a3482d90730d820e542ba8ebd1e9a011c5f98077057a20c485a9133085649b429290cf21b6125492c4b8782da435400d800d048239145c3905b04ea40ec020803d213a3c2472590b513fe06dc7e54e51894e1b72725ce51048239140258e4b00ed399e35f84950db539461208e45034a06fc7a6924d219d392e418913322d2459c863849509921e1c8674b87848239141ca918d1d7a0b14023808b265642d45c38077258a20ba5c3c2411c8a2e1c1208e450aea493483981c9219d05b600d800d0482391413e82850506416c839903b008200f401c909d1e123a3423e816d216a01347258f4d06c609a416282d91d7a022c9954e4b848239140d289fe82db1a0c1208e4508fa0a0c81d828520e609f482d8d931b22394499e86cd1d7a3d349b08047034a0ac4192807704a220c434f91332642436a051d0d9048239146c98d9102da3a340518e4b2076213c86a827d050a11c482d90731cd642d2725c2411c8a1174141827521aa416c3608e4b216a01b48b34e4b848239142358465218e48dc84e40a38482) (ReplayFast.packedGroup 6 0x364434887aa97b3301c6a2804d11c6349c03e8cc1005a2e1c22e86411aae01dc1418d751ca22f646b34c0780fa4e2a5ecc1c5193501f64718d27170e11743208d5700fa003400d8033007a2f6462a8c071a8a123c2488d671aea06fc2ab88bf106e09f403b8ce3008e393416c8c2a980f01f40198bd911c6349c5c386411aae01346038d67094e35d43558c7d105e47242244c7d970e19046ab8c071ace129c6ba807d00662f64026803d18aa006c22e81f700ee4dd414281a1034a341c9648c7c980f01f40198bd9009a00f462a801b170e11740df807700fa2e1c019844511c6161425a869517b23624417407d9b2a3a9c5c3845d00fa35d43208d57094e359c2488d4509562f640268c55037e238c69385210d2a4aec6034d958c82355c5c3807d1aea12ac5ec84911a8a238c69384a71ace1a5422e8d8d255e22d46c4d1c906de301e3d58d9080fb238c5c386411aae07e42ee85eb03f6301c5ec84a91b1215046ca92ed00fa00626cac6411aae2e1c6038bd90952359c4718d2709263514355868308ba07e40fd8c55005649b445a91c9001631f402e80189b132e1c3208d57180e2f642498d450952359c4718d270d0611748d18d071d4e3154765827b0aa2154c6718d91102a31f2603c6d1180e35149bc9374980f238c693802300e21b445c3845d088a12d49ba82851a0e4c1c62a8c071b1246846c69323116a47243c99390980f238c6938cb70d8e0b6c034826b26c631f41a280a301fa069493548e38c82355c47180f5180d238e3208d57170e121c6a2849f17b2013424e8d750d56126c6b3845d03f207ec6ca8cc122f64e0c62a937500ca01a461588e318f94e0e6ca8cc10d4201043208d57170e127c5ec849d1aea0a1412a832b1a0d36563208d57170e127c5ec849d27252e1e3208d5727062d4c5c38c2b00ce016c6ca4b8796a64e0c3208d57170e31f402e806b1b2b2f646a2847108de36546ba4b878c82355c5c3938781ee2f625c3cb8702b24e0c065807100de4e1c69392cf26e92e1e5a993871a4e4e0c036805f1a8a2f64238846f1aea359c34986c1170d4e1e5a99383001a4e3c5ec847d08ca35d46a2937919c64e1c35f86950db14e3e32080f71aad4e0e9c18d750c82355c0fc81fb01ee2f645a9847d1a4e45ec1418cc0a71b1a74977444988ca11229c3c27519814e0e3208d5701ee2f648b48d4516a611bc6cace511acd1ad62328b528c834e0c60380f117b24e3c9c68c2b17b2011c9c38cc1004219046a2846b1b2a341c35a844904ea0a0c4658ce31aea20dc36088590d262e1c03b8c7d0366359a35ac6b10d721ad46c48ce31b220b6c9b14d959b2a2f629bcc1f903f601b400c4641a706301c078938719822f641418d751b2a341c69393951a8a117c27a8641261b12c45a94d95a70e09fc660464199364e346158d27272a351422f85e509ea4e1c660802d0bba4c346ca86610c824de413a857519c54c365a983b30bba4dfc0d085b5057a203c6c4930d0fa94e569c18c0701e22f649c7d3872717330413a828304fe338c6ba938b1a0d4e369c180e7180d4e1e9c18c0709ea0acc01c85ef03ea17740fd80c90b3e13a29c1d38718564e349c1936f19c54e369c7938d17b213d42f785dd013213bc22e847722e6349a9c1d38d17b2012c12c938f270e30ac13c93751a0e1a5473a8c55272a019c0318d4518fa06944ff9382a72b4e3c73a8c550d2a4e345ec801d03f207ec8bd8d270992326c0ff81b700ee20c4899881b264602a46c68299254d4e3e9c68bd919824e3c9c9c2831ae94e46615936f85b24dba9c7d38718564e3c1ca8ce2a71f33049c6827517b14e369c380eb18554c2e0fc81fb26152c26188852516114e1e9c38bd909ea17bc2ee809909de4e340308d45271e349c0308d4500f62d4c49284691ae94e3e264845f00f62d1a9c6d38717b213d42f785dd013213bc0fc81f503f64c4c69384c91406006464d803103fe31529c5c5750d8217942f5806d256a115c22d84950af94e26034836304d1467e8cf8255065615129c3c071019602649c2c4f501f14e0e8e88d88a70316d42d58452a6ff07d40fb937da6f6272c1198944a6f708e41178956a6f307dc64d8c7d043229a29bbc629043d4dd6671827d1ae94b0e03392c2a6e7003407152f997aa4be45a95371940608bc52d536f83f607dc9b6c06501c54dae6a9827d19ad4d9e30383e10f814d7e876841aa6bb11f42428d1ea68f118c99f4d2b99be0b246bc4c1f984e11a460f4ae783ee4d1c695935505922b9a9aacc2708ea306a695cd7908ea34aa9a3ccdf08ea333a573ca3b046e2b9a99fc1f903f64cfc5a9534583f207ec5a9934180f64cfe0408018a66f34f45a9533580da3932997c8a9082d4cb644788aca65317942f5806d0d9a4cf422d845709124ad42be532799860a0c6bc532586fa0e72947c1f903ea4a3a990cbc908d211b497d8bcd25ba2f4298dc91f02514c6697d8bd4a62f1a3c36c4d3da6324c5c23184791a794c6668b8d2308da347a98bd3171a814b5634c8035093e4b5298bc4611ac54c5623484751a2d4bde355805301164bda989c1f903f600d400c531188be348a985c03300314c160fc81fb260245ec982519ba266466c08a8426a61344942be530783f207d401e832b03c60532977c49b25dd4c1600e802317f94c0e99192af1899)) (q (ReplayFast.packedGroup 6 0x684045937f17e1034e07780f500062edc5d38bab011639445ea8c0708ba123c2818bc900a630545dd808304ee2f045de80d300d2112c16282db26562f72225c00317662f242f285eb03ee4d8c5f285830895034e0298cb717ba1e4c99588c5058a493c13480d306c608645d94c1580a6000c34d8b87056a003495b871317ba19d499582c5059209b45de4c07800639445ea8bff8da62d4a5ecc2b50e2128266468285192d1b6636c8a0896f72dec13f827919592dee6658275195d2c266448283192d2b9e6818283195d00be142802e94bf297c66f8275197d297e13e828319592826681827d199526765de82771775210e1dd83c106fe0a1413c8cdf0d9a44c40368843258a1162441cd4108ca348a36cc28504f2337a041c281050a2eea017cbd504fe32fa001c641005e297c5a9808300be4c4c33380030d9a2672001c6410006020c02f8a5f16a6199c36c9313005e09bc441899d81ee25741409315000125765048d529107017c1dd83c112ba44f236cc05f2626454c69e46678d824c5a041ca5f005e190400180830dba199a017c003005e1b644ce888316a52676681805f262633dc1dd83c1133a11e4898913d19fe25762b492c49107017c4ae46d980be1a3c360895d0db100be001802f01d63062017c02f110601740fc81fb26fe01fc00c4883800619040418d030d1e00bc6368219110623f452fc45d00f64cfa441c0cb19960f141dd81f705d6220c685499d9a0633e42318cf685831a6c1608252805f00bc4ce92b1191526760018c8d04e62672333ccbf04e6337a041c083050209ec6564083995e09dc665402f8006323464b82811339000e2f285eb005e07940ec8a5f00064ad4989857d256202149a69336800700bc0ec81e50bca17ac00180830d1e12649848eb48107297c985802f03ca199c5738083010a03dc5a9847308f2354a573ca5f2625199e6608cbc8107301c667400381d6297c01780030dba020c9684003805e021401781d90bca17ac0f2857b14be07e40fd866716a634f496a917b000630ac660846718f9297e03c802e933b1904644466799be334c66d84f788da2d4a193c2c90cce28ea017c02f03f207dc32084f7064e319402e8197032a0d9c1b180f10a9a0d146628cad17ea2c2465f80f7000226743728a5f25c21b1465e847f16a612343938cb10fae4b4c4974a5f8a9a17bc2f285dd0bd632d42bc846900b24d949418cb0933b179402e81f703f206541b181970bba00044ce865d0b524d94970902116a5267600083c5077603ac98982eb15ce4d12193c4f7064e00bc1e281f5077607dc02d805f00ba3054634827718f205cc64082eb059228ec4bb822d13c50c9e01785e50bd62c245ec8bff064e0d9c1b1899d0af24d944ae8b5301ee31f46838a09a62235024cec02f09ee2c245ec8bff064e0d8c078864125c233045bd899d010e2d4c07b803518fa11cc603499d84ee300c66085ef03ea17942ee81f709261234275865d18fa301c264863d1412297c116899c96f717bc2f285dd17f6337c60f8493091a13ac66b865d199e132431e8b7a983f2d4c07b847f19ad0c9e2f285eb18f209dc63492b50b060c9c2be4bff83f217942f581f7032a31e413b8c69256a44c42c14bd983f207dc0cb8c7904ee31a489e931318de4d1c6394b098dba257604092d089ef190401781f903ee318c02e8197032a0d9c1b18c8909ee326a320c033170d13de36e85e50bd612642568578805f307c00d8035006600bc01886410ce219d427b82990e0a1c0c9bf8bf11912323c34680f7192613244ae824710fa45c4736892f08ba1b6464b495d986e0c0c1888ee5194513de60f86410cea19c458480f7001a00bc0188033006a25740408b530db203ac27b84571a792c2660f802f0c821b940188033006a03dc2f785dd09d61c541d983c10bd62fc46448c8f186e324c2648bd90f860d042a48b0919452f6664f873d195125762f783b30bca17741e084eb0cc21c541cf87c30681238e347871289ef17bc2ee84eb16a6238c0d1895d0dba13da4aec1a303ea07dc5ff8bd9184113de0fb93550432257427b8954988b1a3c72548e39886312422f8475188a31443478e668c83307c006802f006200cc01a85ef0bca177407b808109d6238c337870f1aae1f0c33086dd073e0e7447785c11a8a1b2495a86409a8b05641dd83c11a89355e1d983c123d135161be86cd266d238e60f803100660ecc1e08d450d2e47a2320c64111c535161d983c10e1e47a493d839e983f307c9684ce38766177438a87130d2e1f4260fc06100be03ac5c380f70bde17942ee85eb00f61b746718c1f000232d465f8d2788d22d4a60fc1f718fa326c5a98c1f0432341c6a0845f12ae348c94791c49a0f09dc2348cd299c7018402f81590bca17742f581f70af619740018c7d19362d4c60f8219198206bc31e895c9983358c13b8cda9937322c13b8c9698fb335c13b8d5298ab1b0c3954bd983fe4ba2320c5eb0bba150c2f281590af62f646038c2b0c8232f413b8d629857350413b8cb2980f32c413b8d2297b3314413b8c38970f0ad489148e38bd617742a185e502b215ec66d8cd3199e30ec320c5530a4206a44d8407d8c82355c9c3807d19822e1c3208d5711c6129c9c948e391c6349c5c3845d17b220c4899882f2392301c6a280711ace12d4957836f1b1a) (q (ReplayFast.packedGroup 6 0x300c6068bfd26ba4abc3a686f481cb06cc023808b12fe348c697935d0c7e20d403b40d380364b2c5e88baf174e2ecc5d5885501fa022c027891e801700bc0688003133a002c9b78bab01a62f440418bb3256a2f942aa85e50bd615f40fb80e5176d034e0178003133a002c5ea936f175603445e88083176600340368bc926421aac5db9281058a112a005c0d1005e000c4ce8083182a002c6b180d300da35042378065182e32fc01081b3057a307c99340d381a200bc001899d010630540058cbf0042358c0d980490bca17ac95a8d810afa034c417807708ba11bc9a68d4081a747241b7913d1a81020e0fc85e50bd607dc034881506c64cf42bc819e801703441418cbd00062674017808301a630e40df84850016003401d8cb717ea4c9c4ff93291965002e02480d1050632f4001899d005e020c0698c39037e007c24285ef0bca17742f59379196a1aac9ac800a81a71a6465e84850bde07e42f285dd0bd607ec01f9379003232d403486ab18ca06cc2a9800b118e23848bb90130886137c25b4083850632f4242899d0bca17ac041806d0d9a4cf495a92ea810712d45a9402f8006034c041802f15cd020e5e0808317a9034e00186d901a2090c34d8b87056a00f401c800d003601041288cb70606034c077884325962f045d78ba717aa2f440e085570a4222ec428812b03fe2eda421cb09008e23146b18d031a46314423d81c900ee20dc45f87870986210c38a48c5808e4d741428c3f19ee33fc0df878d0aad210e5bd83b307820cf43e18843050a1ce468948438bd617742a18d631a4631442908b8081a71b649b780f881a3000c2f785dd01a60344462869b170e0ad401c804109d6210c36c936f17991b6636c8bd5177a09ec5e04bcd81a623145c38039000603e25bdcd0b050a35e2584cc27050a3062462c0d1000614f44628bc101064ac45ea48c58006034429e88c525622b9a462c00301a214f4958802e8a7b2dec5dd8bbd04e62f02068c0d1001a2e1c06980030bca0eec29e82bb118a1a3c0b987ab0fd61b7436b86c118420eec1e0880d01f216d40319324918b14f415d80d1001a2e1c069800311c6267229ec0d1001a2e1c069800316122674036806500d2307c5e69327182e301c60a853d00020a0c6a9453d88d61e4c462924f0e760bbc29e8c96979b2f345ea873b17b92c2658480d30bde0f141dd85dd0d1e05cc36e86d709421b0427580e705d60bba610cc21179a2f7439e8be898433084615873d19ce09d46614c2b800209d466b4c21998e09d46794b0981a200345c380d3000607d40fd80c911c6267452fc68f1085238e03280f881a3034c00181f907760f040fd8a5f01a22e1c15a803922f630ac42187130cea03e49b788e308ae116c2d685690ace4c92471c4b325f24dac4718d4104fa334a471c46b16a5210e94488e281a3297c069800303f607dc06886dd0dae128433a92d118561c4c17682bb02df038c07c40d181a6000c4ce80d1266a4b44001899d26de03e40b7803b096503460698003133a4dbc52f82ed01a219d49688713017203e2068c003133a32dc06985e526de0eec95a87eb07660f0406880f9101a201c3e1816f0b6a16a41cf845b068212cc01f928e82df000c0ad884281a3000c4ce80d326de07e40fd80d1003200ec07c40d183f207ec00c8003133a09bc1a2885905da0b14069936f14be0ecc2ee801b18561c4c38a86790fa24b9c421845d0966116c2a685ad18422c2460a91c1009201dc41792d701a205bc07e8c1298434dfc5db4a5f81a6000c33786710d321a3c34d869725a230ac4ce826d18420bb4671499d94be26745ea4c2b8bde177405c84ea9843210c2598c21101a30ac2d6845a98570ecc1dd83c125c20e741cf8341006e052c07c85bb26de1e7c1be4c218b52116a4f2c03701f1210e61592f881a7000c2f283bb01a6308442184a70a06141c4f2802f14be2b9c65b92b50fd63124337867104da0bb44068ce298930eec2f28c211086129c06989e514be32dc001802f15ce4ad43f585070a06126c07a83b30bba31a4176826d0cee19d49688c490e1d31a61dd85e51842210c25380d313ca297c65b8003005e2b9c95a87eb0a0e140c24d80f503f20ecc2ee81fb0e261c5400c86791893010c9738bf1901a1f424f2c8430a0e140c24784a708ba308406980ef01ea0f141d985e50776177434d82b5256e1c4c38a867513ca4a9c3e882ef101a0bac95a87ea93cb4c1436c826d058a28244f282850386309c6a082bd1af1279667c8d0b183201345f848439842034c07780f518921a6c5c382b5007a3944128830303f607e48bd93051086323c64b8c3704fa0a1423e8c8b191a4ad49538ca519461d3499186f58dea4c7a421cb530da62d4c0fd81f922f60f140fa83bb0bba17ac6918c0318a2309c97f846503fe35044218d03254e49d42a48d7d1a560bac29289e49893308406980f5076607d41e08e5116124b4461584df0d324bbc01f834117fe32fc6018c511afa07fc18889ea98572d4c615828308fa32c2615cb5314be348c93a8465180d3086069800d170e4b746108e5114be01b45a98c0708ca11c46914c2181a603d40068b87260203bc22e84a7091e297c0348c07161230540d58c1f264e0af460bcc270506305a60fc6c705b64aca60acc7905063192603cd41050632ca5f8c2bd2656) (ReplayFast.packedGroup 6 0xea41a84d578ffa2e8245ec635082222f26a9c3d50f7d35163cf87ea9a7317bc3784d3382860cfa610c3e318420ce2697c725232531be3b98c6e9a570ee41614d1f8076150a68dc1dd044d3116622893a8257060c228857e824f04ac002812690e721cc10e4d1792021f62689c5d5202d342e2f991049a0f1edc14783ca80ab05ec02a4d0399b6442267fc1751fe133e6876821c99ef169c286923a99e743bc3e04cef8c0e0f841018901102d219e447886699d701a41364ce78c6a438a671c7770679337e09981450031336e88a841c98ef184463b4cd7a1da1072669cccb0839333e19f859f0a8d332e876821e998f063c11348bda2aa019445e4cc58cde4bca661c12f00313306113911103351d6e17c875a8deb1bd45f64cbf86760cf401e8252997b0bdc00c4c2b8c2210b4615854098a31e746284755897612f414b456d8f66464c2f886c90eaa15b43d44cb585220baa659c40f0f661e743cb8cb1895e0f2a657c039109532b688a83a0850f0a1c1614ca385f20f2a351c7750d45326e339866f0f51324e6108340991b0f2c147867a99174d7c8d54c85a1da105a641c3e306322fe2640c03b088531f600b819a98f3017c1344c77885a13a2639c81f18aa08a2637c42d0b66151a636c319079531a631a84110fd531960a4821498bf1c9433d4c5d86320b0a628c7970cf52b9e30a8ae6989b0a3c7354c4987e6445a622c82d0835310e313821e987f1c8c7354c3b905a107261cc409079526a601c89a897b30f945ec4c3582d230c6313821c9857179c27440c787c605240638214984f1be488d4c2587220e82610c3bf0585306e18f82c298330f9420f485b8f5e216a0b6c47b02d9305e0fa9286982b183480c4c1380a64caa4aec40320490b06160895c889301342244c0f84764a1231fc63f25f530361ec8f2293ff11ac4ff4847804e211a603c3dd174d1f6e31487da94e30ffc53847d987c21f620cbc23f032d300e0168e6c97fb01ac9704bfb8bfe40e25fac47b255d2fb6015932297d307548864be580ba3b6a5f0c3e91dd12f6630a8f1c97a318348064bcd80ae49825e4d113237d035e34e80d68b3f01042cf4bc58c3647f2492c4a512492f06036934c977b010490c4bbb8f6207d41f687d50e0e1c042f885130cf52ece36187a8975f101487590e90c521f6c10e878302b215f25d5c5f709f6191a5d3c60525492e5e302935325492dee31785b10cbd2c26302841b222a4a92573c41f240202340a347db880a1f6a566c3e10c0e218c87782031fba205a538c6251e112956316840b0fcd25fe3fc86210c89247e05d912a918f02f48f748c582ba192a42ac61f0bf619122adc55b0439210e1f28210906b022c012931a9043189c0af821c903f18d420887e68fb3181c10247d38c3248023dcc70d0fa51d8620891a489cb136427285f084e309c411340d7807e035a370c4a526611b6602e810103a6066a35bc6c50e4d1aa634b91de8d171964402463f88e211f468b455785920d3c566453d88fe2d4a225c06301c50f062ac8b3685834c5469c84631a35065e0fa81f702e708f411b893c82db06fc8b141638d0610a2072c48700f9034e3fd913f0f8101f626f9172805f00e4160400b80fa00bc005408f8f86201a017c81f0bd603442f292770d7e15e401792b1011e034c072827519de295466940e58bde17942ee85eb196a295466240d399b609d465e408f8d1e0ad45c38083007249dc33a8713238e140c36e402f8d1e4aa4001802f17662ef40688bd10d1e17941dd83c10bd61eac2be837d17ca0d3c2aa8b36805f000c5de802f011e14f401e8b86811f034434781f90bca17ac0fb87ab03aa03940479023001a065c9568578811f0d14001868f0f562f9435b8e7517762f440fc81f5007e034c0a7814d17c2146c181868b0e9a1d94483808f0f1e4b3c2a88bc881cb17942f581f7229a06640358578805f000c0688bd1076617741e085eb175e00bc0418bbb01a60d045f085450a460c4458d40d380061a3c3d58be517a217942f5816d179215e452a408380822e1a017c003175e03445e885dd0bd6150c5e28521005e000c5e8868f0bca0eec2f587ab17ca1b5c0b986770d7e2f743f58777179215e43e1855117d21f645cb402f805e000c0688bd1175e14840158bbd0d1e2f843448581116a22ec48587ab17ca1adc3a6931f0ec2204c18887b90dc22f645dd402f800603445e8845d08c231145e4400b80fa034400181f903ee00bc00582430d362e1c15a803d00724a9c006801b00820944181808301a64b2c5ea8bd1175e2f84341847924da148445d885111c2242c42a931f17661d345f28367032a067c0d0916e81a7034c0728c51180635f469181bf0a421a2463388bb10a24b3409540e584fa4d745fd8c3b19d6333c95781bf0a4222ec428812b03fe322a069cd6304fa336a041c07d00161a6c15a8251060600bc95380d1170e010401e801b001a00e412180030bca17ac041936f256a15f4069844b01ca309c6128c131862306c9ae8163255d112e63c8c6f186a31dc6428c830d06319c290874d261d039602380e51ac6347c6268d6d26ba06943c6930281cb03942aa8d811a66317c3418c6702c744dc42a40e582c6317c0728c0e82c7011c2a381f70896314462e8c4317da4d7435492af0a3e21d404588bf14e2058c410444b81ca)))) (q (q (ReplayFast.packedGroup 6 0xf9c3ea4ffd9ffa23aa9cac3b7075a0cea9c9c5c50741221e17c8886a723133472c538f8c361f529c5c4b3085e19ea632c3e518c9254e28889528edb0be43b6538788fa421261cc1f718712c261ee8b08a707158c15984ec99bf337c20f537f87a608129bbd377211a1194854537988c638829bbc47108fa41e289ec3d522791c5e34d8716a4ab1a7492a48898a2a22229bad2fb0741145e28b8ce2a6df45cc21d919d0d3a0cfa9a6d34d08794dae01f833ea6c70f4c1e889dc95e3164c5784a058bf617dc2fa8a04a63f010498f535d94e6161c53b4b9787ba2e5a9accb9f0b0e2e6a9aac3e724f61f529a6c3e5028a00ec10653478a8615143ba843ea4173f8c96042718d96482c1384a79a2e60cfa519ca3314f21bfc52e53458172006299fc2f508160dca4a9c2f712a54cde34d8ebc91130bdc4445331847a273a995c3f708394c869b1932107394c261959308a65317e42fd85f714191db63b68886a5e74bcc2c7859716b54c8e032932322b51d8e3b18f528a67167c2a183370a8114b6299852c8f1731a4208878b044d32361f18c8ca64f17e42fd85f51435330e01b8cc2a64b218c60350a3a14642e42388e2ca6471684990c40b0fd505ce11f8172a0a71a6421d4c818d323202822c0311986021a7fac13f00853f8e1e983d107aa277a153c623054e0872665c3f719953f6662887ea98db0c9463644c58f660bd42624de98c3e19126f0c1e9065607b26efcde91fb2378413b82831bbd3f666f4828504f6377a6f0cde104fa3f626f4cde91fc609cc13f8dde9fc7411413a8e069bd33fd47f182791bd140a6814905304ee0a0c6fb50539bce09f47f05029a05238d413a9052a63f0f8c01d803f19254bbe977931b93724c5e2c389b2a62b0efc1d88340a6270bdc9894b578b26165c5ab5313825e042a988c5f90bee298a987c5f90bee2df2984d173065a151a983c3e503ea4c1665e83caa20f441c1d05303876e1faa980c6770cde1dda61dc3d51876354a97fc95f0b2629ca3e9c0bd0fa54bee1c38a4c86a70fec1a952f98bf217dc2fa8b70a5e726e42c68994a2ab0cf43a88ce3a2aa338a977c58f0b262e5263ec01318f94bb630a8be09cfb005400681549447301c88a887090cf028437e8866937f39f40ff8ef4845b288c11689bea0b72f1482d90d4a5d7167c87f922d09d90a8e37e80a1054544864ae9121184d4ba617992cca5cf1c943d447798d3e1de2778c0c10272083276ecef11dea09dc76e52e18d3e19ea96bc26918f201a40f340c38c3204e406148b1916229c2969d10723991ef63198cc6861b18cc938429b87ae0a6c18683050f79030e061820ea5a30f543e051d38d92474a966c28907ae0eaa446c00f002e054a184c88d07560c2415047b987d61ee2965c38d195a3032964c3eb07954b1634d870e850f090c14352b78b86080a800d00122694ad621b8042a55f4a4c62a50018e064002956c79f24e531161fc8c44a54f1d7c2ff811d1e414a96940890117f54a3e1c6910d18190d560b08354a5131d443d24d458816351288dc6bf0cf52e9e204911a90cf43644338ba685cf0f2c049c2e70125228e114881f084231521aac3ff0f120d5453847bd914624b43de52878d2a0952942c2d1012d4a0e8df85e7235d4a061ec86010246080a61ac3f308350ff61fe8c34a073218c1014767850641c2171c04105c51d8e81c8f808cd31d9c334876298bf0f4415047238e46317a93bc6c70e4d49b61e882a4a4d700340a74cbf87ce32fc3ea5261807e0ce2927c33d007a0cea922c629080a087291dc3e70ee6184c3ea5221880a4dda8a1c4370296450a90cc3e5243145be8b780330671486609d8241225547f65f5873f17b547a63618cb50031380613d8e00a3bf2f8c3dd8bdaa38b19e433a87a8a383169428691bf885a450a8d2c6970e210936126833ea2f31b2c3d44c45988a1f728bbd2210f7945be19c915504a5458e34d87108f231edc3c84dc98a1a16946e3c611085a15026c9c18d030e0062651c7b519452e8e3089178974337546e482771b8d024e0498d928fe72e843f98ba290e30f4420e41cb90e2217c0e54241a2aa090419c515586721a7c19e4c3985ea30e265fc33b0d3632fa8a9c031029d44fe43382a4a27b0fe43f9841c853f0a2414f5137898e300a88dc633032208aa6fcc79f17e537ce41589389bbf37cc6ef82811bf1403680685a106ed445e2f485db0a8536566ca8dcb1ece09f47c04f098d763c22886d1150835156e28586270ab540f6300903ca21318041e9903d8236080a81cc2771ecd409613282eaa047060481e5001903e40041145021802609a280cc3e1221121ce202862910e6453a80bc4631c3d403617a83729afb02646be4fdd844e018c87a4f23a1d229c278ed1d10dae3c2635e87ea87530ea47004ee98d1e1a4464940c78c2a031a772cd151b0e0a046644edb9a2a361c1428bea941328245db4ecb8d964912736c5190be13936313840514e205a44394e4b9c9609fc13c8f509c9737241398dc69b2b365413d82791ba936567b882851b9136465f5827919e920ce35e88329b1b0c7c1e54d89a09a380413f8fea9b030a047a84d7d90561f626bcc05d033535d60348cb69adb017c1374c3b987624b26b3c2f10681319630a8c649ac7003413443a99be209dc721435187e60e2420d42cb8596) (q (ReplayFast.packedGroup 6 0x1e9c0ee8be717722ed42ac81ff14390c9e9f48bcb08c62f1a127d1d7179e11c469d422d81ca03b48eb845d0bc60ef4127847108c62f1c5e7859f05c645cc2b18505018e03bc5dc90f50459093e07280ed23ae11742f183bd179634ec23e8d190b3e0b8c8b985630a0a031c07790f5045a3242076c3bd01da016c2f1805d0456017c072845d078e0f0c2f480f7069e155c1278695224a23f41be858305d6243c22f8c2319b231d41938d5a921f0f1c1de82eb0bc608ac6688c1d18e20c9c6964557922245ca127d3e3049d0d3e07b80e5069e1a5435093e31a850d3e07286411a8e03dc69d803308ba17b42ed8253056613bc8b993e31a8623f439b8d48849f349422f8d5481db11740198087078e17b41da83c30aae03b412792b9121e0b8a127c5ed078e1174019855701da005c04380e5076a0f0c1a792ab03ca40c480e8241049d40c62f683c72062155a076c0f301da457a2abc03308ba0f0c2f4801927d6155a95cc45d01ca17b42ed834f0b3e45cc05f84ef0dba1bcc95c93db1a7611b46aa53db88fe119c6a152b99a7e359423493da8aaf039422e85ed0bb6190407b80f109de45cc1a7c34f0aae34fc22f8d508aaf11cc2308d3a869f346468e84671a41039622e83c70bda176c1e185e9069e03942ab803300c24ae432080f701e203ac277915f22e600649f293eba4be4aac085490fa4d2243a95ccbef1a4a45cc07b891081cb0d3c5f7845d0da6349435082e322e64e7c6708083122235dc0728685257235fa488c5ed0bb6020c8f684ee81cb1b4c5f7834f1a4a4f743628d7b0bc6176c3db85ed07921a848e98d83273e3384352845d0ac60b8c0728d770dc64ae44888d7ea5730cb45d6c2791a09244628d83030e9a1e3e3b28813120d166e0418d588aaf0d3c5e393dd0d8a2f7c5f793eb17ad0d3e3db83c70bda1ed41e485e3077a176c1e192b908fa166c9cf91d30cf61b141a7806b00ce01845da837d05d62eb45df8be70aae2f7a1a7d2b908fa166c9cf845d08f211d49ff8bbf0f6a1edc33d86c517be178c2ed85ed0792474c5f38bcf17a61a94341885d08aa2ed42a6834f04f62f0c88d8be30e9a1e3c48888f70dc6500e8b18bdaa7ff0f1c2f683c30bd200cc129940301ee3542487d2ab03ca0cf22cdd2b908f211f422e869f0d3619bc3418343121e0114035806d00c22ed45df8bd317b62f8c5d686ad28022f7c37182c90b364fd45f3459b8e9a0d3c336825f8b36097a95ccbef08ba4ae45eb8061121e2fbc95c8bd708ba018401983c70bda0f0c2f4939f04a6095467093ff1aaa11cc6b29403a4be4aac0858019203a40c29ffc303010e06841e385ed078617a407680f3185230148af80510032411407d810b18a620d492f85211ac92fbe34a8beea57311ec23b845d1aaa35949fa8d8310ba31ec9ff913119c20d3ca0080ef257150063db87b30d6d4ae66148ce1078e0ef46bd82eb25714ffe9fa83bd078649d41be53fd84f233829fdc4b908ad4e7e3db87b5273d4fe65f1854123b94e8e2b1853727453a4e01e8e92a7eb1ed43d993f4a7ef118c5f653f58d92159c3d147318f6e1ecc398511b8f6a1ec4196877897df1edc3da911a803b007400f8beea7e71a843da87b127d94fc613d8ce4a7df133421453ed8a6a1dda8b1c7b70f62458a9f5c7b70f621ccc5ed9163856a458a9f4c47108fa34629f3cd6508e22f4a9f2d3e51a4211d46a853e588f211fc68e422d82e608b453d53e3a7c611a423a8d18a7c734ec2318d1ca7c333ec02c8ccca7bf336402c8d3a8e631b1439853dd8f6e1ed4350867aa7b735a496a8d50a7b3350c692846517ad14062b185011d454f5e3398518a33346642f8455d8ca615729eac7f92075034e27d86f901a54f4e34a82b504a10c3e18786f4a7a318445a8cb510a913d465d0828304fa3d424f2c03113c94f3e3fc897f0b8a30d242dc71d10b54f361fb8623234d4f2e2038fd8922b22a4457886321de234448a8816a7930f8c8858d070e55152e02e80310a9536266c4827904e637c28f6c2b30b3d3fee00e8076995f0acc6574f678d7247b27a9cf531ece09d46e54247805a091a7f6cffb1fda147c7f94e0da1be08f466d4e039c06147c70653c78bce17642a053c58c563fa27f2cfe51bd638241398dfa9fcb4f1413f82791fc94f167fb8275208d4f0e308854090af147c42b526b802a49aa5e4c3cf0df62f22879c6090b4643ca62ec3e3077e317299cc6070c86236c40b5299a5321c3c3db933886ab0bcc1aa4f3185ea0e4c79853c187aa1bec8078870a32b46543244e6b8e0239aa9dfc7070ede1f52904c7af051248244ae452997f61d7c29453bd87b2080a9ddc06523194ee61278251001a19bc13753b7905a0e82637c14318dd4e8611993a099ff04c467f4c3f852630fa5bdc60916f54ed634892a8981f0f646074bbb8c362eea174c06305d1034e2fc80d29e9301ac7a453a787a64e9a7fec6211ffa19129d9c3f907ea0fcc56953b19c2a11d471a53af92d6163c55e53ad87be1efa9d5c3dd040933ce1ea8cf2a753004c00680c8a74f44341024889825e22229d2c69d08854e8e29a833c9203240486753a187ee20829cfc6cd0cf532062cb8b6089cf139c640539d902a15e214ac2950de14c7e98f843ca73722a420c5379a6ee4de29ccc3d3234d4de670a93791c6929e653c8548a72f) (ReplayFast.packedGroup 6 0x1edc35d87b30e4d0c9e3db87b3064e4bf4193825f003603943bf824f1aee31c46708687003a1ecc49188851352230c602913301d91dfe00d80e5049e1ec43d987410e8a201c6cb44a981ca093a193c3270036097c07284a91af61a541278d8b098e1a1c00e87b11352302c01480ed117222fc41e88370efe2f7c0268077131e30bc1ca8ce904f2343473a8c5b036e32824c7c08b16d21bec053477f8d2a26a460585ed0bc6176c2f48ec1053203ac616870f8116029a254c3270036039412787411b150c9e00d825f01ca0c9c39b824f08931cec6bb434f81e23022193c7b70f6a1a5433d8695003a1edc3da87b10d821c3c39b8ce5110a230c89989a9181200a426484270852146c34487771b1d097e00d80e50f6e1ec412f8d250d2a0c9c3878d28864f097c692801b1a3a1edc3d9873725fa34b212fc01b1a3a039412787411a51093e3db87b1258907ae1938ad682db014c9a540ed80524fba00dc01b0b0a03b4222801d0f6a1ec407b84b5049e34945eb804d04be1a7c753911718a61dfc0b681bf0a420cb40f592bb1a0a360c13c881519c1097e076824f1a4a03dc00d8585088a12d400e85db0bd215048ee8d7e849f03dc1278bc704fa334463891631a5a1ccc694424f849e006c2c280f70f6a1ec412f834f0d3e3a9c19691170efd0d3e8b1801b0d5603dc1a78d8f08922f6a1a7c01b0b0a17a42ed854101da03dc22284b509520d3c00e85ed0bb61ec428f8b590df61be45508d31169112a600d858501da111425a8c710b0a17a42ed854109521ccc6cc44a9803a477212fcbc322c609f44288ccd0e6631c4686424f81da006c2c2844501ee12d400e85ed0bb60a145e3940322c6093c34f8ea71352445c5d884f1175214842668b48849f2f1c2c28445096a176c2f493f8800f07042a88007257501660da898e8037016400d824f1a020a1413d8bd319ba458c8f08d690e6635aa127c581049e12a400d805901da3b6c8b1873f10a1049e3d88d15263a342200dc01b01da360c6b28d2500b200743da83bd0f660f0c12f866f0f461e942a6856b18f60dcc553812717ad2a9e5538c711af52a9e68281b10046015c00e86b123e5097e00d80ed1b0601643db87b504be34146708279122703dc5eb47cb97ae0e6e36593fc84bf1b2c33d4059803603b488d80591afe367c12f8ced04fa03dc5f140598f96006c07680591b0616046d1873f22c6028a12fc7b50f661b2c1b287a480b31f2c076801d0f6e1ed43d985810736244c3558bad0f461e942a6856b068a0d9460e8059154e3d9c39488cb058a097a60eccd1187a31ac5f6805724f12eb600e80ed0f9616041cd89130d961b0c5d68cf50e7233a25d6c6c30f96007407685810736244c553c7cb2236160402c801d2696230c8998c1d0e7e1ce464849139a4a314c5f688b52392244c365888519c1244e3da87b30f461e942a683651ece33821cdc0ed003a1ed43d98bb90656078c770867d0cde1a6c1cd87a306ca153407b89131a4a2f5c6bb8ce100463d9c4619133056610a42668c04922747f413e8ce5107f1cfc67a47cb8036111400e87b50bc61ecc2f48d211ae2446c6b787cb189e2ee433787a324061e923e5c4450f6a17a43d985e3122633743e58bec869f0d3c5f146f5803a049e2548b528037093c00d8581024e03b4222801d0f6635946908d6b096a00cc41f91a31ade1d344918bb904aa313c18186f4907f1edc3d98d0104f649dc66e401b824e03b400d883f1aca35ec8b18d7718e2338455384a917ae34fc3dd8d7f22362eb269fc7b10f6634d63fb8ba4954f35dc00e87b116be00742f685db0f661fbc37d86f9154e2d34698c2b309e120fe00d8127107e1cfc648d1631b1531c63db87b324ed20fe3db87b30e4e1b1c41f873f04fa03dca01483fa2c61cfc672401b824e03b46c38d9d1a6e458c6cb87b31246007400d89a9182213340b188b523922f34643883f1aea33d241fc27d01ee2faa00dc01b0052094c1598c10824f20fc09387330e72458c6cb4c1d9b4234dc9fb8c60977300f47394bb58a0a2012093d163024d243e3a68812824f1604093883e90a334241428bda907f03b46b285811b0e1cd4345d1631aed16063d887b30d150d3e13e8cec824f1ccc6b441118f6e1ed433d40ed849e129c34a91630dae1af407681110bd2176c2a085e3088a15e46c78d291ad2049c0514111849e129c34a80ed0222458c8e886d70d7a0d3c35286e30b0234c46908d350d0a0dbc3a690048b031cd43d887b30b02201c6b945818e6a1a5436b86a50b0211265fa88b5239211222c0c7b10f66201c6d040ed8f6a1ec475380ec869f00746968d6b1b16366c011868706de230c899858124de36647538c5a864f1c745aa424f803a2d4a088c111045b12ac36e41118d2a11142f185db0bd22f1c0888be30dba1b5c25386bd0a822f4c2bc8be7024f147c2a88b9482231a543da87b11d4e3944076d1170eed0076427801c81cb17b42ed84eb005e13a200ec22d01da039422e93d917ae350c2cf82e322e6158c237846b05320c0c261851b27ce35540888537180a314c00e80a9993207fc0db80a9024e214441f422d81da039422e824f064e167c17191730ac601f427080c7045a0d3c23884851a8e34fc2d8920f0e7e353a1a7c143064e0ed43d983c317962ea45d8846d17a614d42d38f31067a))) (q (ReplayFast.packedGroup 6 0x2a40418365089202a40888581107e112413e80a88893006c2508e510aad02a600d82e30b3e47b43508bb901ca0c0c14c8d5518a6301424d86f5004a45cc2b18bd70986146c054434f8b02006c171832d08920d3c6c58d9d0f763662224c01b093600743d88b5e869f1ce43998d968223006c0728cd90aae128c13e8bce81cb006c27a834f01ca128c2ab40e581ca044400d93dd089212343658566891b123c00d834f09ea178c2f48557091a15e45c445678106339413d8d08891f123c2a6863d0acd123e00d8111010635a2224c48f069e006c35085db0bd2468c224463d869e006c24691b08acf044400d80831a8e1544051448f89ea0c9c00d43c98e9a4a5c8fd876481cb0d3c088801b01ca12940418d76869f006c1a781110792020c6a343c9879213d400d8557122212242478ea287930d3c088801b0d42020c6a38d0917de4e7c9f88d76869f044400d93dd01062f6c1a78d0910a209e46bb86c119c90d3e088801b010613d44888ea30aae4f7424784a11aee0d3c6c586c706c90d3e00d808302221a845dc8c5723da30244ff81b71939044608884f500364f742ab834f094a1aec39b8bde869f006c27a89111d46155c3d887b3069e178c2ed877a82230f2403884f500364f742ab89111d46123c39b8567096e1b1408845678d761b04686827919d112a65dc9332891f006c35080410bb617a48cf4449977215121e4c4f500361ec43d980e50942244475185af069f20143a087431b0d0c9e4888ea282231d0439b8d7a81cb13d42ab801b803a044427a832700e2006c5f7834f01ca1b34036939f0cfa1a7c65b927508b612e42b387411a4a35fc6bd8d830046131c21486e30d5e1d3487340e5869e006c5f7832700e2044427a80e5003a0f246928ce100461a1c2638429116a09e4682911b1afe50046bd848f0d661122247cc2919c20f1c1de8d7b05d60b2456d44499a4a1a1c27a8067089235ec37188130e9a360c36493f527f511261708730879304443a0834f80362fbc19384a91aee0d3c1b2c27d19c90d3e254801b069e123c6c5434f8952044400d8bef0891006e08884f501ca006c1a7824f1a8d0d3e00d834f1a860c9c3db87b304fa335493b87331a910d3e00d834e864f0c9c00d8bef069f044427a80e50f6e1ecc1278d470e6e0f22193c11100360c9c6a184a90e82351a193c11109ea03941938365069e093c5ed434f89520d3c34586a70c7a12a46b487b50f6e362c362867b0d3e363c28f8683022213d407284c916dd12a608884f509511a9e3db87b51a5234b434d86c50cf51a2e39d81108d07176c2f491171d4e150231ec01d0d150d96193811109ea03941278d76864f044427a80e5003a1edc3da85db0bd20c9c34183651a4a35ec26386c50cf61a7c6bf868b1aca150428f8d6509ea178c2ed8c990cba18f45b6468b892e2d4a341c1110e822f5a247c06d196d0d963a08110864f1cdc088c01b064e123c088891317de1a2a088c48f064e0d9400d801d0f6e1ed43418d191a861a1c34a81111cea446c6238d4b17da22d433d86a50d761af46a48d4d0dc6243a088c01b19f61a9c34a81108d5b33ec353c6c104f23352341c32706ca2fbc24794011af6124c39a8d8689271ec43d98806891f006c24784931a3250046964493891e0c9c34186a7092650045ef4493803a124c5a946a780361a2e07b8bca8d07123c00d86831a9231c413e8cd48d07008c247832706ca00743d887b30d06446ca008d990e7e36742c08d6b1942202c0e2863710ad1a0e2479401050a3432247c48f064d19a63a688f6891f1ccc1b2c01b06ca458c6a343c9a5fa35221b2cbef0d161edc3d986b722c634a46c586a722c603dc5ed8023003a1edc3da885104fa3394366913110b24b841a2836518fe363c0518b53091e35a42aa8874864f0394193824f1ab10c9e00d8d3b17de35544c7832719fa006c69d8bef0e1e3552193c01b1a762fbc6aa832719b201b43998cb71ab50c9e00d8d3b17de35543348d5d064e34741e4866f131e1edc3d982ed0e510f265f78d550d5a1a0c00e87b70bda1ed41e485e30bb6474c5dc867b1abe312c362874d17da4b7c6ad4669803634ec5f78d550d3e4e7c3bf432781ca0c9c60086f70cd23562387c28504f62f3c8f08cd88def1edc3d887168cd334743d884cd16fa347426686b0864f3474072801d005e00e49168d5904a60c0c34f8d5d064e0cac625852517da22ec48586690df21ac637d8aaa864f006c69d8bef1542355212fc6f71025006e00d80e504be0c9c3588d550f0a3574127870f1352300401c922d04a62a841958c4b27ee22d48e4801d0f66039c61187931246356a550ccfd050a03c45e749a98036039412f83270d6235543c2824f0e1e35643db87b313523b841958cfd04f6336439992771ab526a62668d5d0bb61ec42f48c4b0a92149455486fb16e11c3e00d83270d6235546ac870f131f1ccc6ad470f864e006c38782b318011c3e193801b1ab20a6412f86b11aaa1a0c00e87b70f6600a426680ed117249dc41e8cd904fa2f3c075870f18451e163db87b3049e35643998d5b24ee1dfe66c827d04f62f3c8d18cfc8d63006c072824f0d2a0c9c12f801b01ca00743db87b51ab21dfc6ad86b10dc619ec35e86c11abe33643c28caf18011e1634387b3099a03b445a91c910263d9c3c28b7e8eff) (q (ReplayFast.packedGroup 6 0x279400c80ab029926a60089248932b07bc1ac81e8931f263c4ca8e85098e3a024cac4cb099a42124c7d0bb1d1213248474923879e409a489c0e124a524462fd897f0b8a0dba487cb4f11d9242e1e7838d0835241e1ea890c920318cc24348f78c5a1f921b7c3d306dd232e2ed85e30cc1220e20587e890b71fd442d48758c42257242dc40310b5219e7ba8fcf05923a7a1eec3dd207921661d48275050641622b3c5671ec9215e14282811be121462019208907f11a42418e10902702fc27548058bfe142c08e85288fe303845d347cb990a4e8239ace1d0e6a38aa243c0e1090d1e1626484c71cb91dfe1fb88708ef70dfc5f9473588c6390a31fc63f0e691d967c693911f5d1cfe911908a8e6b220c98c473187ba219a394c0e112e91c5e9d090ed25811c3e2c790f08def17ec1e993cc8deb17e41ea93cc8d9b11c470946b38ffe354a357c23727991ab62e2841a8d4f4c94476469f87ea105a173c30105cd1a2e05e8c648d070fb410a4681882221b233fc619230519f67bd8dcb08e23e02334c4651ba918f61ed911317f5166e88a820286a30f541a8458988063ff22c0c34103c60cea2b3cddd04ea3dda2abce4b1ea5154e31093d48aa318ac2bd45278c1e197a280c40d10d913869bb846f090a11ec83d448f88c211b470b448d88f2388a243c40d21e9112632a85f0879311f480b439b9202301a1bac86511b2149a1b7c3f908350d962658f92869f026468b936686970d7495043278cde19d4389425f8d8248d2127c05f2539049e0458c1282231dcc79840ed87be1bec2fc87c081cb1a1c076402d805a3edc7d584691f39031e53b858914e502a60548f110aaa3e9a054c5530aa23c6203ec54320161512016c02d1f5a11b47cd402d88fe119c7cf401d8c12197200dc02d0855001e00d807d06ca01f4072811119fa02a46a8801b27ba1a941718303003a178c1de83c30bd2031c6aa8bef0d7a1b0469d8d5f0af20dd49ef80592576001c63a81c918961b645e740c780fa03940888cfd0152354400d93dd003a031c7538c4b0382049c6ad86c50d8e1b0c69d93df2576357a093c0e500fa112400d40c780fa03940548d5100364f741718303003a357434080c709190446054807d00360b8c35085db0bd20cb45dc8545064d031e36286c70d8634ec9ef83c91abd01f600d8127090e03dc088825f018e006c171807d065a3a9c9ee801d0f6a0ed43d883c319c60c0c28d828504f62ec45e58bbf000e1b2c5f3412781ee044412f824f003a1ec43d98b5d16c22d7c90782850fe22faa088c0f704be006c171807d065a4f74350811106962fbc9cf812686972f2c3568d428223097c063801b00fa3a9c9ee801d0222158c751849d09c2314c5eb8c05038201341a58ce10d96360c1b788cb106e3fea1a5c27917ad044612f80c700360b8c03e8ea727ba0c0c00e851b069612746298bd7000e04421a5c25f049e006c9ee801d0f621ecc5ae8b6116be1fc49078d870d82364212fc0c700360b8c03e832d1d4e4f7400e8c4101ee2f0c12f81bf1a0a2fbc35e86c1093a1ab468893e10ac6146c95d425f80360b8c03e832d0d422f0c1a58cfb273e097a1a5c07d1d4e006c171832d18822f0c06381bf0d4200743db87b5009a0d2c68892bb0a363a8c13e84df199a21448f287331a190d2e03e801b05c60cb41a593dc849f031c00d82e300fa0cb475393dd003a140428d850522e6127c24e8487049e0e6c6208d05178633ec0df804d25760d3a1cdc51b06060e6c1428bb117962f6c0038be70d861ccc5ef439b98a62f5c6a181c1009a4aec088c39b1b05031e063850500fa02a400d82e3065a123c68040c780fa006c171811101520cb4680875d01ca167c00e80c7091f45cc24f849d17a60a146b240c7818e1ec43d9842d14022d745b08b5f0c421fc499c411180360b8c03e832d1d4e1ed41da87b10786338a03ec01b015201f43508bb90bb617a42a2811080fb006c03e81118ac6140c751407d8152006c9ee82e30606007428d807d093e12742438111178634146808d0f19f61a0402683c9069f34441a5c6cb04bf09f46664111803601f424e849f27ba0444365825f050a09ec5df425f80361f2c9ee4127a7fa2f5a088c01b00fa121c24e849f05c60ed41e1833d028602a408885e30bd215e46b28bd71a86360c0e485511371044600d807d085a121c24f851b050a178c05485e90af2006c9ee86a505c60c0c3d8940317c62f9c5e98bcb0cfe1d342a8876516ea2e7412f890680fb006c17180a9003a1ec43d9917300fa03dc1a58111024e2d7c14291df176a3b6a093cd0f0f621ecc5da81268697006c03e80f70a3602a49ee86a5003a2fbc35d86bd06962f0c67d8d091a02343468886e306de230c68786850cd10d2e1e183bd0d7a1b041ba834f0bc617a42bc8bbf17ce2f2c5e9834b0aa22c9a1a7c6c10d7a1ab413c804d19ba33c40e492ba82230ed41e1833d028634146b28bd703922652054c01b05c60ed41e180a90222126c9d1411181ca0d3c0888d5c869f4fcc00d41118152006c17183b507861d7419e8537064d02a6072801b0d421edc3da811123ca02a41a7848d9ab61126399859a86cb146c193434f8152006c08887b70f6a1a848f2804125ba0d3a054c01b27ba044436080a88223006c0418449015204442c0836501ee47f21b2c01b0892) (ReplayFast.packedGroup 6 0x3e9c6718f7500823b5c0758ddb003e06fc2378b87195e212c94380a31cc20a6415882a91a3a20c4417881b23923d9c0548d211f6627fc2658fcf014e0b8404480e304424c12690c49d0db9347602580769a3334641ca8f749a3303ac13a8dda9a2f45d47d34d15850a376a688d1e10e763f3a687c0f11cc1343603180670151342600684549a0b0fb49c74a57844a088c2ea8a5683370044006819a9a0300cc9b44cfd87be1ff488387c098470fdc3fe8871184631d267dcc0f225e2f0a67ac3d321e133ce20787e699cb18c46724cf18702166a676c3d519ad33a61e98237114e22a487588630c9606a410145c58b8a21c2157c007055d2f0e11d8bc2913f169c44f4717879e1c5a2e9c0070ba52076003881c891f11bc24743c988ea0f221aac38506a933960c292ac99c7001c73d4ce1800e39ba43ac7f510e901ce2d18072979718cc5e54cdf847244225a4c6091691313625685e882230f9c088487983aa3a4a0b6c46902d91a3630b93be848f1a3412344dd800e21e226cc4dd09b12a4634a8a908e0b1c1462640ed8ff603b2184c3d706110a6e14e829a99833f7466046cb8d9647a266ec02b2335336e829931e99b30f9466f4cd5856a4e0a668c2392595320e0038c82999b001c729478b8c6a1e2a665cbd9269931b60038c6c99930fac8004c9d8c62464c1498bc68d5b1ab43224ba990062ea264cc7b12591324667988a8990f141c2da91fe8e5f1cbc8a84c8587a6383263fc62d0fd131ee1e98605040531d63fe93c098e314146174c6b87c60b0a630c5a90cc5316e17992a68d6717e43594c5787a6443488447dd8c421f72629c8031789313e2c988de989717e461d46838c361a0a623c7ef12b9310611892808f03141c3c04c3d8fba1cdc323419d833a06ec0e281c71b6506760ce8e05037236d20cec19d036e3bca61acc35187a06ac0db8ec4987b30d46da81a31b8130d60dd81c5035e36aa619c929125a223c416926d074e1062617c60b1e992e867a88ba11ee209d47ae4c2d8c4e057c0e543ab87564cba614c3d904724a3a611c8a70b86440a60ec80d2269304666583a0913f1dcc44f4c0b8d7e4cea604c4fb132d30162478e1098034d7c10e4bd7802600345eb4bef8c5e20425f5c3f514450a4e1498e6a97cf057c2c782a697c71034070822297b71bfc5df421b82b2086a5ebc62f00aa03741124bd38b1e19125e7c61f11bd2f2e28a81890af92f1e3cd87950cf52f0e2c78854977f0f54807841c976b1fe4485459b87a6166c1b74bb1a1d6192a0e5c23307ee072c10e4bad87ce1f425d4c62d0c1a1f9c26a87e896db183c89c42bf86c631e2157c2af057e0f2a58dc62d0e5910ae014842a806f023401b8eb295cb43d452bc3ad240114862cf933709d9135636184d52269006e34685210035238e033845491bf17d43224835a03220d43ec471784661c5a039c62b00e5204630585050cc11ea60bb818115ad1e8e36382db069609aa371c7a9098a1e8a352c03b09ce110c26dc69d0fa9136637391f089af11dc89b44a9a2d20034732425989521a9496784d922e6136c26b825901f20e547b546a589b245cc25e84d709b617bc020856305c6204409b917b0d4a45cc26b84db0dc5204626c856322e6135c26d85ef0bce0104171800726660cb435285d31b2913668b984bd09ae13642f3856305c6010435086dd1022021c00c895311124d0c7cd8fa10e823e7a408c05f15ca01847b5827b1f3d12a68b984bd09b6130c2b1859f05320b8c29b84a926ca254c8bd804500c2016c72b8ecf1e223a5c01280fd0116295a3c7c811107112a62b19173097a135c26d85ef05c6010425486a526ae254c8bd86e380ce03e2352c0071b9e3e7c142827d1ef63dac4718e528953158c29a9173097613642f3851b05c60c0c35092cf224a3e847d28fa70eb61a143a6867b0d4a1aec7d186e30f1d096612c9173097a136c2f380410ac60b8c3508b1b11be12a49678dcf04f23dec73a91a12665237e5b6804500ba2b94030805b1cae3c447cf8e970692022c47e88df1f452db6043801912a622249a186dd1f3d2c6e12c84bd0bce1b4413d84a915ca021c00c8953111207649a18f7a895336548d084a895cb01847bd91a309512a7e01280fd14ad207601e881c952300cc12a45298bfe14a22d0c03508790dde2d0837704d12a2e1c08c348f6f3bbc2bd47b58f6a1bec37c8a8a8f6b2c3c37e8a908bd3017c955454f809a11bc2a745258f6a1ec434e93ec8623124c18843c797161c74572431186222a7a1e1c47116a50c461888d4f000e33241418beb01ee349c6b04311800e33241888d8704ee2db2188c3c718c2001c66483b50bb60f0c2f486bf24b236841a083110f6e34dc2a4852516351ede3db87b50d2619ea5b6d27519e92d6623e8b528bdb03c427743c7800e33242f68d151dca09fc1398beb19ea017c33380f12556097c07b83c71ae634dc2398d608bdb001c66485ed17d60a0c54fc6dd1b0d29a623b8b528bdb178c1de929d00ba03dc02d8c87045635846198cab11962d4c10c84fd14d10f1e6cb8d61000e33241e385ed076a176c2778c110586132c14e8a9e820b041488883ad083d2d3e66d82048e2f0e3438b4b498a1a168c2a04b27877e0ec419c4ad7815e4d12553c0b51dc52a865508f0f1b9606947664aa19d8636cc0d18dbe93cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x847ba80451bb624147d386b91d822a441f1884f003e3e5c6538ea71fa6147c02c8f190db22f9404b8c38809301247c3404b845a3eca024c02104e63dd2022c01f1f2e011423d847700923ef2022c0211eea01147c3804b1cea014a025c0211eea013400f8f9700ae028c3438ed718ce012c01181bf0f19015e02680451f0e00847ba804b003e3e5c01182751ec639d49e98ed7065a06fc7e9878d17d901360108f75009a014e13a8f62809b3ef434a8e671f4e01147c38e751dae1a540108f75003e3e5c7288fb323a23f3c44288c30e6e1cf489986dd0dae028c7eb8bed0cee23e47e940499ca23eca022c021094900ae4428fa68043012402680451bb6007c7cb80211dae00ac1ca8e9f008e014c418913300c9014e42780768093008476b801f1f2e01146ed8fb308ee01247c3827f1ec601340158395195e3a7c73080470116132403b8831103633740524049808a376c2ba8f190092007c7cb8477009a008476b802b00ee20c48998bed011101360228ddb00423b5c0de81a51f0e15d478c4045803e3e5c0108ed70056329426e805f1ec6463416280f11cc20e5474f808b045a3ecc26491e11f9e0114053829d0146199c22e8499024e3e9a022c83d11721cdc42380a308ba199a010c6c1003e329465380210a9a01140268ddb189a017c6b680311d6a3ef48c68407015204040e98be506d2006417490f50522177c2ea85e10796457c10489e5203e46ca026c0451f66007c7cb802308ee013478c804900a63d8c73a8ea71f0e3f4c0d8868900ee20c48998429005f131c26480a3005e3982029c0451f6601c43608ca5194e09fc7c3839500ae09ac1ae835724c901362ba8f870d82014c675404580421b040228ddb0106129c248804d1f79020e0418e511f79020e0228ddb004215345e086c1009b02a42ba804d19d50116010854d189a12ac75a8fbd0a9602a2010c021008a020c6ed84ab049d020e00f8f970aea3c6403288bb11c239449da8fbd1fa611ec0d9851f0b39019600f8f971ca24ed47de8bf51fa5011600f8f97004239d47b18fb30106463499a804500be3e9c6ed8465088e230c89984d700c902269da8fd281073ecc02bc2db1f9e1cdc032402180421b72026c0531f0d00860108ddb1f0e01347d380532669013622e801f1f2e00846ed80231f0e1b04026805719d63c640d8887680af3e1c0108ddb00a73294653827f1ec600f4425928705ae0c7c885402180be00c48c682c50042152c080845d0932006406d8fa701123a7c02992f1088d008602f918d0d8235b465284dd1ec63c64498802108ba12ac24c8fb31f4e015c00f8f97088e230c899913700cb4ac4051402180be463465284dd1ec631347de801f1f2e0bb4370844508c215fc58282451545007e00f80651f8a10547de80211bb603ac12f40658042376c12a849f1f6601946888f7480cb345c12a80211bb6127c7d987410106028a010c01f093a3f140108f631cea3e1c652803f00ca3c6467084a480cb007c24e8fc500423d8c73a8f87194a056413c8f75103a019412c4021893a3f140108fa71ce23432010c021003e12747e284151f7a11bc13a827f1eea3e1c1ca85751d3e3c640d98ce3105d127624e801f132209544ff849b1f7a09f47ba85d31f4e1aac22e86a10f462ee475180691f0e146c02c8f1893ff264413e8f750ba609543688071003e12dc14185371d463d8a4c8c255003e10bc1418f6317722c923d1c01f007e329414282831f0e33347b145d3994a174c24ec2831ec5095600f82551f0e0af47b1828304ee376c1278f74857b1a845dc4255803e00fc142828104f6376c7b18f751a021a842b1814304a9007e24e8fc51322007c7c382bd050a0a0413d8ddb1ec63dd401a92691a021a842b1825304aa0ac41768f3118f10af600f8f87132212747e284a31a29007e4c8849d1f8a3b5c6528ca713fe3dd468c8ddb1a3a007c7b180410d4239a42e98ccd04a63e9c0328069055211c474f8f190f46069415e4d1d932227fc7ba8d191bb612741418fc49a3300d425181e526d127fe24e8fc513fe345e13b8f6293ff01045c380a3093a3f1413e88671bb5264624e8fc5194a27fc6ed89911f4e345c7b185d304fa3dd268bc49d1f8a27fc1418dda932327fc6ed849d1f8a2644592c2851f0d264624e8fc50d563b5c7de89ff1bb6121465282831ec601048d08fd30a46264413e8f191eea01a466649ff93fe3d8c24e8fc504ee3dd48f08fcf0e761ccc7d992d5014527fe32080a3093a3f14433c0f70e823eca370d2751f4d1276963849c857b0af47e744a584f23dd224ec9ff1f7a12746ed825f81ee3a7c3708fa70d26129447e8fcf1f66119c0788e61024e097c433449d9f7a27fc76b801f037e346474f86931a2e3a3424e88fd259e39847e78fa708de2c9268bce9f1f66120468b882f808e01dc41791c9110a0af47ba92951f9d346676b8fbd037e007c4ff8e9f008e346478c806b00d23e9c7ba846f257d346676b8fbd037e007c4ff81591f7a09647b18ce31a1b09d47ba4ce39d3e011c0368fa7015211bc43b4259801a01c4657825900de1b0491b80f884b332bc5c384450d7e122c73292370ac609648c349ff9dae27fc031805b00ce019478c8ddb1f4e3dd40d2801f258e3ef4686846f1a3a476c7b349ff93fe4b1c7de49ff994e329468c8f6322ea) (ReplayFast.packedGroup 6 0xfd420b88a90f5a31d437d828917920c262e48308905f0fd457a46e399461b8a2e8c389191517361f98a4a8b8720bc3df425b84b64132189d2d3184d023620484ab011a3792143c5d10b9e04941438312899f170c2e687732476151c37984ce9a4b16ec7df4d2187f243944ae4d1d873e0de268bc24b0675345602780cd153f218c87783e10c0e40641028c27153d04d609a91be882b105489e46a78d4e2eaa413c3d50ffa209a165c89b11260fcc12d82ca9a2310c492b4d0f8c222b5c21b902c80cf1b240334d0d881637e2680c3eb0f7210ec829869d0f9d1d8630987690f99019e22d914100ce1d8267fc80d11dd1e5e20587970fd533f6289875a84d71ecc3f4826b075a055c2f88cef8dce44d22c1cc690a1a18d43b085830af9338e3fe8bbe842b0fa405d821499c3140c9414cdd8c66063c1154c919922242a653c6bd194b31fc36b44d58fbe135263fc6910d1e3412638c42d0a064f1c2754c67870218f2632c6fb19f92fd610891ef075e0eb405a80ab17e92c1633f80bd0c32030c0968b0498af04ec444912b154e060c03c81e8812318cc286861503ea089487a8ae5031e0ef40484c4987d23f2a5ddc6330cd608946248ae482b70ee48af41498a1a185462b877324760524632815b0a911d563188d4508161e7c1f681f5098a0bd45f9837d065e1b1c17282130eaa2eea186c6310a1a10440c78c6904560c342c1c5830b4a3ab262bc61b0a1a1dcc0a485a50a893126055818e987b4b4c86748458a2a0624099884497f305dc0c08aa697eb33fc33580550445295e3358a56960b48041d6866b04462b940bd8b0500a919ae06e866a97db0e8c2048615044643d40c385e1154e097c59243a381ba0e8a4dbc9b712e92ee62fc87ff0c892c960a388c8960b178412f49b781ba26da551c3ed0c361a94341803f01ae110c34c8d04806f4a4447f9197006e25d2548c50523fd27fe253938d0f99279625d867a8f1725d4756878a89c746a440184e2936f03640a3867e80af18ac02b4991a28a006421b85428a5b14b43e649878ee6084a1d4c0c3075115562aa87da9263114c22a866f001a10fa47cc57b0d920d0a2e5c7d7068a172a470c7a70035234e684843c91770eec1d98ba890ef103c5d448678b5200cc33188598c1a201a427c389106308e462b45cb8f4e1e2400d434f885a172c3ae8c2b278e1bcc1a791ae905f1d743e086f3185520761f68ba890370f5496047f38c1e19723d1c6f9177d1e36305921c8f0f182c8a5473f810a07a239ec40b17511bd63198fe88dc31fcc3ff87f917491b6e3ae93ac87570fe43d7828907a20eaa36cd0711c8609e482c46bb8d76426c23290b28d7711f423890828d73200437b46ab8ffa46022e5c61119de205c086892b1afa40b2294c59317f614a449585cb11a2313a116c22d1ba51a267bc8f8108c63dea343c3d51892354a2e9c3890b3b0e044c2434d9efe0d3478944dd8c1a1f5212fcaa711a6457a128c25104bd135e0968aa6895718bc6c98226894f137c82944a587a2106224fc6210c4629fa24ec17d24a6079c06c80dd228904160fa81050be112661fa91a68923066c43f444781e21116148915e885710ac70282751fe510ae13982791bcd10a61db911c882b22bc46888a721d20fe43fb86210bf230f402c43df808246821d4c60b0cba178446380bd072b4054638437b880643ea1b2c60f22f90d5e30485bc8693449c1a4905504ea38f21a4c28304ee37ea18cc3e70ef90a761f287d284d70eec2f287e884bf1e1472a425987162e5a12ad08b0e7e431423e8e3284a31d943c28364849f36248268fff04ea383a104cfc704ee3dda0b5c27320b1049e838904d04ee3ffa054c3df219e1bfc79440a590b20ea47f5827d206d02263ff86f48107161c878407187c61312032d1e30be1017e2078c7e80b7249c4968899105a42d202cc5f90ffe2efa02bc50d0b4615f2029c03d0a8d01368a2914c809744c49ce40498c2e1f52022d00726b61f92019c5a9247d00be1b68369079500ae264845f18064a2c5e6401f809e022c1bd401b803e376c6538ca500363f141428f8704fa3dd41418f630056028c3998fcf196e0b6c803800d05de0d5c1ae8e6917f100ae34d82b5170e0944007800d064a0c649b0915d0cea0a5c1a5826880431f0c354401f803e3dd400d8fc523c203dc7e7873b1f65007e00d8fc5003e3d8c32088670145007e00d82771f89006e00f8f9700423dd40228ddb109e00bc7b1801b1dae00ac024929d01ee0184019404980423dd40178f63008a376c427801f1f2e12ac24c80339f663e9c44288c32266211c687402b805e01247b1401b80423dd40178f63109e01146ed801f1f2e00cc7de801b116a472436e8499005500ce022929b1bb500be42780451bb6007c7cb8695006624147d3802f1f7a12b40258ed7009a07948d180870db63f4c02d86bb17da3a7c0b58fce809b01146ed802f1f7a26dc78c84ad109e00847ba8f8706f20d24594404b808a376c0178fbd136e3c64256884f00423dd473a81e11f0e0de41a48391130d00be0228ddb120a3e9c760884f00423dd400f8f970b0a00bc76b8e751d4e01347e9854d0afe1a2428f8f6700ba0404461901d2266014a017c0451bb6012c0228ddb120a3e9c42780211eea007c7cb8885118644cc017878680a710ac730404d9f0e)) (q (ReplayFast.packedGroup 6 0xc049d98091070a0d4445788d10c8e19243108af086a3242c563835115950e164be897912e21a1c4b94091a4c60a542fb80910b060e14310864711e620b4485835115f9160e5c98b1717062cec1c683cf0b264f3a143c28715d217dc2c142878c6e203c1148c17171d041608282870ff22e42082c1050dd91f3e1fa88708ddb0a1c0cb86ed15be282c2fd85828ddb17dc14381970b062ba22cec6211721160e5c88621099d0a1e4008b67006e065c1438ae914262fac5584287806e065c2ce86ed15d217dc31b83f5050e284c1e98c29162a107464288af023623445c086490b0a3582267cd8714250a1e1fa83eb0bee25141e98499083a321445388a9115e043444b88cd11a219242c28d59099e143430985830ba6260c2a2898905e61d743e182868ddb207c3ca879b045210440fb83eb0b3a33246a187cf18aa184c3768e951a0e0c8416140e981d235f2180c1f70c6e0c022cec0b7015a36ca048c633135a167404880dd01b22b9c59283ad016a331a2cec29524c630f42ce8988987b21144c48983134a259c3af82f307d202ec87b8f20982f1c6c413498587a247320cbc237047e257c11f8237177630f431b9263020a0a540cb85d30732202483380e9130a2702074c6330a1a024460b80dd01d22c924c2c71920ea316c4c24197847e2eec0829263046e30f40cb8637052a174c4e08301133e25ac422897a86034a440c4863308220a5493183e9101e0c02082c637006e35ec0824c3d8ff21ffc4e1895f006e27025ddc23f15cb08f44a5484587aa30f2048c6150c66024405a8ae4852b18cc4228295016a02ac335818f04490a56319884509b2295c0c7866b052913661f281450419041631987b121aa186c47f927f09b204145dd4d7b8c6607d4404920f0c360fb447f919724fe2eec0999207020a145426c8d7a9abf21c45614295a1ea0ee46af8ae484af12fc14a403da14e430423190888073095c01e80390d05392e2d292708b0706443cf85828f4b456c3d24e3383b22e826f3c035088535362fb8de68f4b2e9c81087a48b131c742c4457f9a9a3cea180c7e706021fa2289c5130afd387642b8e429c071fec4e04e0183b2075402180c098ab1cb462a91f89bef17ac1e547c78f8e1c0c775422d9efe3dbc7008279045937d63188d449ac712dc258869323a1337634987aa8dbf19cc36f47a5974e358c66e45138a261e923b7c76f0a85378e36492888edf1dbc21f4d81851a457a645d0031cf21f52378c5f90bf6289228fc6131a861f543788768885710ac6458df71b0209cc6fa851f1bfd36066f7851f1bc5322e13f82791fce3f8428f8fda88573fb4645842b04ea380a645d04b2086147c82047638ec6322c13d8d8099173d741398f7082d700d49d24127824e05ac13d82811fd51b6636c8c8b1c1e09f4826416b82d640da709cfad1efa09ec7b64e0da46236b46e581c11ba538167bf8dd304f23dba5b9c66f16e538067db827b1edd214e0fc88529bf317e42fb89a09bef10ac6fb40b1803202c48af4ae18bf217dc5704df1890a11e47094de789f6216a44fc613113d376e19e924f23653586286880f101a1dcc91d86130c621c0c38485410a8a2f1c773857919fa358235ec6c90d7a12da66dc43b0d3a336a6e0c6f126a936fe09b91be9acb1dd46b24db58a1a15e4035927094a30fe41f98a509b67063c9484dab87e60fd45684da38c2e4d526d0ca010b2228626cfc10d238136763918c9c99df33bc0ab4d9b8bea28626ccc57d0af2060c16340c5886e03142764d91964636445cd48f982fe18cc47c923c9b2f17ec2fb8a0a9b234a045134d8f9f363eb423184711f1a00d46e84d8d9b1a19a66c784630cd1363e7cf847d1b9d36367c58f9108e237326c5c035007e07a26c4c03f02a9361e1e984989b07158c80982c29aff1a4c22143018f2a1ecc6bf83011a0e2f1a6bfc66f0ce619c418091ba9afb174c1cc8f7c9af73a5468240958dd602542604d778ce21f9c6bacc550fd1174e2e98d748317064c0c580189aeb262c1c68afe9ae72df4586899f023a2dba6b8cb43071227026b7c0b31ad5246e2eb891a8b8317047df4c1b877e306a6b5c2f506f92ed61fc8bb49917322c36c499386423262366c0071b1914a692083c90d9a41da1c2c3851631047608e85288e6b0b8c4c985408d771aec39a4d69a5261c126b2c43527853586227867a9abf17648af4d53851e0b0a28ac0170a2a3baa545c3cf151503060c18d52816302c40604d5d9386164c5cd4d5b830615ec03081e89ab32e042c989aa967b17d42fb8b6e870b2cf45c28385172535561dc8fdd23e904ae2d6812a8d0f0e043af86869aa705e400c4d5188a212c26a7d1f50795316e3af89b2870b0e1462d4153802a00340a94d4d834a3be26a5c261223d34969778d24969f0f4c5a74d4985f64a32060c0c1003127b61e983cf13d904d628881348a7714ec7df4d478bf617dc5034d438e121c0c33d475786d61d5c8bc4d3fa38a315269dc3d9040923a633988e89a6f00d40f747878b6a1e1a698c5b1003920be1fc882e9a5b10c42764d2987d23bc2533c62314cd236e2fc864711b6433a1c1c9f5070627b2645c2851c011d962ab87651b292f2615482b107951d9634a8f1c8b9b0fdc2e6425184a21d9257ac1b31e35292e752919d19710c2687787ad25a20c248e545c987aa) (q (ReplayFast.packedGroup 6 0x1c5c530415d965a2974585815d0c460f3c3bd423b8dd20d54048880504764a4463e823f06aa25d431a84110dd21ecc0488a390c2a330404a8cc7098108ee11d83a6900b2c94452891082c305840af8a488dd30d5429d86e909b21ba41aa853b01222c9401b8ae716ea2df44028b0c89b34a441d18975030e2a9c26c866a961f23443574a39964a35ca374c23f01222c945ba858f0dd2437432446e981222c943748b7492232c940488b65161e02445928b650d5e23ac47688f321d643bc416891101da2f4c51786ab05da28e25e9c6af11d643ac9d04b0f8bf24c4438b8b0e8a772ed411dc23b0a752ed6592809114162dd45da8bc2951b1abc374c8eb21d61ba2488d3a114c51ba69d08a60874f4ca40488b25074e2dd229dcb2514150d565f6823f17a6163c1aa87f90dd2024431b880d0a751ba65e98355164a024431b8801101a1ba44778a050d5e23b44318a0b19be2dba374ca8d12210abe91d87730dd20cec15791588def184c3b98cbe86ab08fc0488b251a4a17e45bb92f926521bdc3fa8bd9161e0d545738b309a4b2c940488b750fea31c237bcb25158e1fd459286f717a524465ba86af11e620b44888b0c9a4320b44884bed964a2dfa402c80516dd0e9e1d386ae8def1bdc5304bd381222dd4592c8011a411a7e1e8869e8dc71b8c1df93c895cf0e8c5f680d915ce2c940a383af016a2a9c6c98ff08d5f187c5e943e989f61aba106c3e901760832690c5f70122316c5c44d0d85da2bca674c3e31871316e30f823f18b533660498cc6999318dc692420da52225d40cd82e904192c9e1548b26998f47146344ad385221b32485c4cf12152a7654e87cf15a5322e070848707462f8c2ea85e1030e097c66c4c718c3e316e2c78bb50c8914ee5e2853b232d30f679188ea8def101437b4c3394e2293260dc61f1715305e20086f69803229c4384b3387f20fcc5994be789fa19225c9c5f918e92bc64078322921f2aac1e8823f14c22cbc31185d187ee17420e0c3d30bf6188c1fb81c10c8a1ab448782a6812302445b343a791da218c1d34ae3813a007a1d3ca0b181a2c3211ac6fd074d024611a8633090e0242528c86314a1034e1ea80d2874f0f4451183a715c508d611a895f046e20045c9823517ce23cc4168af097cf188c2fb8bcf9812191a578c77f12d52bb63ff8a2894630fe443846cd880e47aa11ac801046a29aa143c0db01be006211ac623046a2eac14382350c4623ac87591ab11e620b43bf8b9315310a1e5768091146223ac87582ed0c96056420381f50c6e1b343d883ed15e20bd43c883cb050e20343cf8df505ca35aa578c091046a0fdc17688f3105a242c4388a8e8d9b08d417688f3105a23b48778637101e0c8c57883f7227a357a143c61b21aa0c9c14341c187a6070436692c110c206d45d841c1a1be0f4c36681c1258128c64008b9302e62f3c5188869175528c60b98a30979f05cc5768bb591e620b46124b9385da0242518c8ed10c628c25abc3f710612cee1cf8f89071f0e3c9144afd848a28d2578cba5219e2b12576c2350c462eaa448c4fb11e1134e27d84d311224362452c23514c1134e2fb88d1114a134a575c7fb16f92b8e60380a1227d2b2e20187af25d12b1e2fc8b7c951b17ec5054a858c4229ba3baca590b2e257a377c6ef098109363ba814b049928de37c86fd146d28c65188c07139529464fd8c0715391d6e93d875a8ddf1bbc1e54a4196ae26aa4bec4fd14a5243e0d3890e8fdf1fbc890497b807e322a058d1f501610b2e1c382ca92f31fdc690472f8fee1cba4bbc61118e112460ec84908d7308bc35c49738ffe312a366c5fb19d104163fe8104833b0674706433186621b324b8c3e3183524562c38bce8957102425545cb8a9a172a402c58b1009244611f8bb48ddb1fe437648cd9002355a44bc3f714a10a6e3d6829a90370f44619477b87ee30021f0c3e112291bde11a8be68ddb08f448846c784621bda044c23701111a1e1fa83f71471160e1fa83f71479133e1fa83f907ee29021c2c5f907aa1ab21a8c3f507f22b8a180c5fb07a61ab2048d0dd01210a1e1f3927b0fa102464008090832f0e341e78416820b1be4968409195d202442fb8b668123065c42d8b91032e024431183f7020a0a1c570864711d623cc875882d043a05644bd88c507ee242c57c881b06fe2b446868ac8850f04149878091032e188c32388eb21d604144d588c50c8e23cc4168637101e0c8c3558b42820b2d9c57481971356024431185f70c8e23cc41687cf07ee242c47590eb118a08740ac810515321e7c20583a10ef62a3a082c0910bee065c1fb86230c8e23cc41689ab121623ac87588c507d6133c05d86831672041458a419381fa007a02cc6f900b102460488a6a83130a3414784c0820b07d4205879f0c6235143d982f5098a051409993c923ea1b1c0c98d6a80a745cc02940e982363212048c0910ffe04145c7409196ce04140cb8287060206240488a8515da2bac31088da81230fd414a809124c603a20c4c301032e0414143818912ee2a1457590cf125a0a5441692631b560d420c4c301032e04141438385171e0fd42088633052a4a444ba8fdd031203645538b250b0619242c98aad16220e34422458391da23cc877882d219e242c546438587ea259c4d686ff00b10c060cb8105050e17dc976829524c6) (ReplayFast.packedGroup 6 0x20041528b90853f0f4414f42a5854a46d431b880d11de08f431083f519ea39bc2c282cf171103fe40083ed01fe1b840b08091134625bc4a789bd07a22f6437e88ff136a02642c384d28dc31b8407fc3f50c6e26bc67f80fe8dc346b451343ed8c6e154c40688ef0dc246b414a83ed02c226e497785bb13161e9c3c490d28dc318849b1894b047e25e22a9c621047a099a054c6370dc2154c11e82a50aa608f411f80a9138a253c2fc83d5052a2f6414e89bd136a268c27d861f0b0e3cbc61340a98aa608f411f80a9135a1bfc1ea8621047e1fbc4cb46ffa1c2252a2a9c63710162e44396871d1fa1132e1e985fb12222efc26591a681ff321408d8b84815303fc11f823d01521fe43ff8aed0cda2712054c23d01520a963368a12815308fc4d7823f135a259c11f868517760f945ec809105120f442fc8621132e269c4d290cf0dfe211405485870a162484493892906fe090c47890e911b2223c2a982a514ba132484e85b88d0b08f411f829d12950b362fc85850b0e16344a385c3128103fe31b86e1059a03fc336d105225602d40558cc281ff03fc55842cf9ac204fc16740ff859a3f8c1fa80ff144e17ec63a8ba481ff1f3c45390e905120fd43ee871f0e42284c45390e90aa618843d788a910c606840f885fb190a4dfc092802501fe1d3c5c78c3b177e0f843428129104619b2167cd6102fe01fc0f442cd859a0a541f28bd90fa608344b3820d25f20b3c3e788af11a24c6c4bf42cf93460e9c4e242cd9fc60b34735897915690b365c887cf114e43a443a4051859a01441674e718b0e2bba737c61f1426399c5c04e6b8c422ad249fc3d1127d39a62fd8d9a9ccf161c67a4e658c6e4bcc2df8fbe93c3278453889d49cc33cbc0824cf58bf633d21ebcc4f16210a6e1eb840105350c1e1fb8306998f47bc09e8cc6932318444c84dff8f5204c456b436f87ee0dba226c07f03be113268ad22d17790c5e5fd875f02460c5a4bbce771ac50a8621682a1235d222e3798d128f970b2c45347ad87ee08bc8c088a7115243ac10f8d1504390c161fb822f0c0e31d2150c4bb09da46944bb429b85121bec3d682a1060a0a6c754430784661f2a150c7ad11160c1c8bb82a093cb13b48c3843513c937be6ff8def206609f47f34e5d872e377a72bce271c7e118c70d4e558d762d4a716cdf11c59394e1d78f589c830044006819e9c3f03bc4ba4e0981d625d26ffce0904ee0a0c6ff4e09a0ae09d47204dfb9c3e382413d82851bf5382682a82791c7937ae6f58e0904fe0a0471e4e099c120a0c8364deb9fee40bc1428dea9913325c5db8283191137c67298df11009394e239847f0902385a717c06322fe112a70fd06d1c1209f48234dad9da23afc0d98dac88db38bc851846d1c3d38b69d88e2c9c1b003c006816e9b67003c9b9499398422c9c4c94d058202479a1bbd15b18f203e2115c10b0cd608aa1b9c37706e5186e073897484cf0f4c4bc40978c3634149aa832f0f3a099c04b48a5a0a622926d1c1890be10146028927c9b3b07b419781e88deb1e9c94485a70d921bd26c3c18102ee40726bed0b12132430c6bdc45f16a535ce03481ec9ac34944444866a998701542eb85d5044e08941db80dd0cd6330c0854d5fa2de079a1b7c22f06dd347e9d480c9228a347a098c2fb02623fc26abc7a106f9351604285b303dd349669281c3035a370a692ce0b03563ce2443d1f7110e1c8a68bc5030b6630aa67ec32f0fa12d4630b8773029610dc5a847258c2e4e5c6d187710e4a4f2a60ec3e718392ef65de90ff09e13276042850301f10a4e1f3840f0ee20a4a3cbce450f2d30fe61f87010e0e36745e3876b19f930fe30b9397187e368c3b8872519390a4e3b584d50e464614149826324f5135630b84d50526314262fc7010e0e31425edc7071b452ed614487cf265a317a573c23904690fb630d8ae7074628e45da403987da186c86d803891f323e49284259845e096252bc3d507020c249cd40bb87262f6a058c0bb0cd6295c0bd80b099b304e41074cc797f2079a458c3f91161027e117809e969f20345da49118c0a2d3a04fc7f7013d0dbe1e98910813f18a41e9860507f20dbc9d3877b0b36229c04f80fd21d6007c10f4cc185ea0fac3ce8c5124f6345a63ec80f1145301603c801897db0bd490c48a38c6a10444514bdb90860bd4882813b07ca4554919421b8196086c0f44bd3825e04fc00c4bc58c3644148638bb5a1aa3aac5e24b65867e1f0c6104b259e1220d436b4aeb8f12262a563d0cf12d5134637e84d0951b0f9c5d44a5d93121e244d34a49873a1d8a51cc3e5183204cc55392008d3f43ac45383870d3d2446940838b26a50e9e30183a687570e0417983aa921f0bd41a048a59d460b0a41ac3eb0e121a443ea4805a10e42e423d8e2e8dd31c2426e46bf898246da341d37909c2301230ac4b90d7e12c229dc0fd10690e9e1fa8bda86ab31d44b542978c06041211dc80102c108365928aeb02c30d540ae853b0dd22c940488b750b1e187c01b8161165e083405d890e841b0e24341810d039629820aec23f02ba1ba41aa87b3164a02445da8b750476104431a820d252225d43948fdd18fa066c9838cd9052d08ee5638a8c82bb08ec1aa815d006e1ba459280910ba608fc5ba858f0c3e2cbc1f9830114150576592823f0dd202442e9815d161a)))) (q (q (ReplayFast.packedGroup 6 0x20c98b84d31381020e1fa861f019e25844ac83d50105070631b88cd0636139460b81c10bf22852272c58f0c3e1b8435788f3105a0fd43558cf513a10c6e870820c847720040288ae9004a0bbc11d831b12ae13944c3894b09b2267a272c3f50c3e15349778cf512890c6e4008bd912be438418d84e5136a35344cc44e58bea161c2c489ae863707d44d9854d25de10041f185f5122a0a9c479815902d220b41d0837f13120bd42058d0709c908ee177802515d201443fc823b130e1ee43f6831b0802208487588a718490c6e18d8c708ff3200487081608d3f1a7c1fe47218c6e200440687208fbb05845d589988eab187c32282a711e605a4416874f8efe258a3a4c23b13351c864778cc886f728d4144837b14fd03b641280ec8e3f01fc60246e38e3a29ba1f0c7ff07a608dc31183f50f9e300445483e121d6218c2a9864a8b232dbc2c88b4a8dc317e42fd89d0863717ec2fa89cc829305844ad40cf8bf217d453a40cd89f6236a012c80100a2009411b8a77047a08dc31b80cf101e03344e740cf847a08dc37189ce819b18dc1f28bd90fa60244444912b18ae02d455385ad087a01e45a986dd0a120952012c6e100a22ba40a480251426437435c402595d2130c2008623142617ec1e98c85083a229c45490eb10c6087c325937f019a033c07e8025103220f418d80a68dc30144535414982921b8414e891f02c226e2387c5f90bea2e0a0a4ca6b02922e2237fc5f521e20f4455e41498c46052437f88890276210c89588d718ae4be405a80ab154e161406080790c8a079c479837f276d1bfe0a480910d1610043118d590dfe22bc4688bb911be2e0a0a4c3e5236a02444508091029210043118d590dfe229c45790eb21d2234410e887511be05645c289a50eaa231459a46ff90e22ac2370c91f0dc11b8e8da86e1853a0242363c3f510e228d22bfc58d0bf213f42bf8643187a2a02361c7fb1121173e1ea85f90b0e24322bfc5f901da13f47974553843e14ee027853b040513966608bf289b313ec36344d38bf2241a14ac295086212cc3478f1c86ab387c9754353993631a20dec57f037a06c4764434f9b8a383c0d38dba85e30cfc7fa853524a9019e0338e7718d1024e4ba863508224b64049842118d108a631a8411106608a4634425b8b0a371c97942299e124bd210bc78913ed063e5638996816331245f08d29025a1764058415d8c421c7437e874880a3014458a410f9c8a0254736405180a22ba2074c4fb140502a63108a1680a30fd405484110c6a014401b80e90d02339c4ba92911fba22f406c817517a6015403f88a3061a1fb4177901d04923fd45b28d1b021e045e6cb90dd059e284a087c617086e10c4592810f1b4240a2087c23d174103a6028803707ea03a40488d970476267c4a589b909f6200426940e980a203a401b83f51002084c3b98e69021e4bbc18681171296316c50e4117847a33d2087c2130ee6045c208818f073a043a08bc70d006e4a4470f8d0511b9043e05f870d042607dc4c940e980a200dc074823b133e25ac4a5823d0e6103a6028803726c620040748a1307ea08f420e88af11a226ac5e18b8881d3014440080370c6a1ecc0fb8a13021e03a44d5410f8c2e0fd4642810d17021dcc91d850d09ca44ea028c63718fa18dc028880f119a08a40ae871b1382267c27d882680a301441f1863508221ecc0fb863721c2203c4668229103e1b0c08b86e3103e1e0c11490e107c618d420887b303ee063c08788bd073a0bc410b89f70712096a178c39d13160e1c12d4217847a0fd43558c85114e22a408d889b159a2cfc178838906a5045e31b88cd101e0fd44e08a25047e0f4c642841d023622bc5cc88d1021e2f0c5ce40ff8b2e2f9a028c637101e08a440f80510122154c26c8d3e80a318dc40782290e360fd410b829d00a217e407f894b13ba08fc63a40ff8c6e203c466821704521c6c14e805107ea17e411e8355022e3f8c07f834f054b13d48d34117847a17e4114863508221ecc1fa81f7021e03a4152410f974612ec62a40519fc618dc46683f5158627045128289047e17ec642841d022e043c45388a91126218c90d937f011601422a9c80102ba25146fc83f5047a0f4c20e88a921de154c0828c7512c9154e4d08beb12d90d3e30f8c75155d03a61fa80e8854b31d455642958a0603743358ad71a5908ae6368ba081ff03fc115830d053a0fd47f18a25129628742fc823f0e1d08ae07f8295142503fe1fa823d01fe0c3411592ef19e908ae11582a4861b187c5c4422b847a17ec2c293af25e61f3c1a788af173a2c3c4e040ff87ea03fc0c789ab1702213c59c418f88222e9c6fa879f032235ba07fc3d3047a17ec0f8863508221ecc1fa81f70c222e8c28684bd01fe161415285cf15622e3c1448c0118763214092875d021a0bc42a48437031e08aa152c23d07ea33d207fc6350f6607dc5d184bd097614346b28bc7061a36d45e5814b1a1d02a605488010c6e03fc3708fdf054a154c4068a2716fe365c11e83d309f612647da861f01de49445cf46e18c2e1c3460e455387ea058404889a3137a253c2fb84fb09a7187c167c23d27310a9607f8fdf0c6e18841528553101a1ee447788751b2e282c50c893909f6234432185850b0e0b3c50e43ed9422161c50742a59fbe18dc2a9880d12961ee40b040ff81fe) (q (ReplayFast.packedGroup 6 0x36346098fa8812f3b647c48fd5067e1d3413c859f1eee3e64898830f08ca3ea2041c33504b901de1488bd280470c0c04182ed004501b620382611ad5011e876877e804704dc0118047041a380c6fc807700da23b447990ef105a025c3bf896d020a259204bc95512c2433c4a84077841a02440a4899b12d226ec31180cc80db187c5e7404790020f9c3d8802301220c0c041863700da101c17a8721008e07d45ec927f232e1b343c892ef0b7604cc148801904c2025c7b7871318fe1a6c7db82771eb5011e011806d02c208d430f804700ee0dfc1d088af11a2070203bc2f50ded011e01182350c3e058427080910e4201b409b8303010618dc97785bb0c8a32544768863008e02e41bf807681730bd43d883e722ba1b342039285267e32cc3b882ae80ef187c0b0896b01224bbc1d083d1115e243446885f50fb901b60118161012204dc036807712be4ebc1fb894b1446267a036c023026e2f64036407782c2138411a861f12be191447588f321d620b41fe874e80db0244977816100da257c59e83f70ea901b60b08091029226c431185cd0dfd011e4aa893d180e2542011c8010606020c0e580231cca1b747e3806d0b0a2904308831b0a1a011c2998ddd1eca4da4104406d8396008c18180830dba3f1c7328ca9195618dc7df85c10c2214340238ddd01ee03c411185211f123d941ce820905ea17a468c915d06521522023cca9050a09f41418f891eee3d9416b824c80470c0c04180af00461614023934104c63562023c1cb0a063ed401186390b0a0c0c04181371bba011c06580e705b23ddc03688ef054101b697f82791821011e0e580230b0a0c0c0418503015e03e405c8d59085a098c25c84b1003232bc03685668047072c22e830301060b147df802301e203ac25684971cc63a847e392f71f51008e0e58fbf0a06117426181370606020c6ee822d0a3623bc21685a51f32008c21388b52392011c06f80e705b212ec7bb88851f51011e6ee802308ba130c21388bf106e22d48e485031d4203e402380b900ee0be41328fc7195e12542b38fa905b61e4c7e842f9873a06647c481b11e3508b60e58ddd0606020c6548cab053a04dc11682d905a63ddc17c86cd04ea3d9413c83251f110be61ce82791f1108b66648ddd0a063ed407c80b9045a0c8c1328fc7195e0dc42b38fd125621cdc7e642659952088c13e82831f123ddc7b28261199908b66648ddd073a08b47c481b11355098e2888dbe845b3efc78d822d0ad61594679425b8c2a12e436b86910d1e30aa116ce6904b6188c116425b950a08b61ee8644839704dc18180830c6e08b43458265080e0bd4406880f07ce48ec3b9868d187e1bdc149870118be221c1bf876d232619ec2ef826304b635ac0ac89a904a60d0408682f9077e17ec0e58c2d127e1dea0e5c1cb12910efe1fb82a685f30be42fd89ca85f34e4c3224265845a0c0c04180af026e18dc406880f081e0f9c91d87730d1a30fc38088870332254c1ce86f7077e0be433d82650b7e239c00c80df20490996057850304ca037c0738b510031099605793410a060bac07c826515ad02be14880db097a02bc8af434d8a0646ba172ca1f07fa27e2149c61f14cd08b6116830301061c44977422d8c6e483c09b830301061d242dd8c95045a203440783e70d06135414982f5080e0f9c3c886cd04c60b9465893cb0bbe1d6a149c29307ce1a0c26a8c9505ea101c3c88617053a35ac7b789a904a646cc7ad83410f861c942f082751ba621fc28185ec845b1d2431b880f0606020c31b85bb026e06647898c95241e0f9c1ce822d05a244c48ae8f9d0eae006c1a683c0845b18dc2dd8f7f1ede08b470280f10a4209cc7ad47f9881e1c8c16a8ca28e930c0c04187118c6e1fec61f880e8d0719bc3388bda89c317ec2fb8942855f1ec41f382af0795123e81c88ec891b4de434184e1091e1232274c621183508d60b080910e92252411a896889cb455c175434f9d464daa127c46b215109361688c6c84470a041428f651bba03c429041bd837a0d3a0c7c54d0f4e063c31b85bb25de434a0c7caeb138504de181808310020384405881911de04dc3fc861f0606020c176818e831b1b64425824e826f0c0c041840d026e088a0a5c5d50bbe10340fb814b049a1524021871106421e4209bc80b0ff2153418180830c6e206447784e9031a061c1768ad709ca364c0a58437026e140c7324137826e16fc91544e99032184440587f90a9a0c0c041840d03360e7487a8e651f1217842168503235e13a40788b871bba208e13f8f64826f04dc03584ba9033202c3fc854d1991063e1068df91812191c47690ef031e08344d642af87ce0abc6ed480b8606020c07089750ff51ffe38993d70be11fee31b880c8527185c17a8293197d144e289857a87bb23b443189ab1702284c1ee8ab08ff31fe45c444bb885a46bc276845b097619bc3884137885a13948d784ed097623a48d2871127a219bc347814b026e4e2c6c98d788ff30c0c48080828d5701ac03344e58522463a18dc50d228508ee028823b01050b363ff84fb1cc108ee11b823f12bd07065d5899e811317e42fd894c81070094574805105de08ec0e088010106257c1fa861f0636161c4e085f907aa1aac676808900b222a4621821d09ea218c877853b059a250a18dc4d319ea2532041c80117b2) (ReplayFast.packedGroup 6 0x16dc7458f0503fe284a09bc17b17a601540ba85e10baa177c4c8843703ba15242788ff50666052a094c80d07ce33fc60e87d10b6e137c0f7832d1fe9028e04b83030176014424385e30baa177c0708be3017219b4206886d03ee18dc0518585047a0fb40a190fd0a86151418e832907960a4402a8d1f0866142407c412593c2276a051c3030176014404b8729122610344368be302f6121c2ea84e901c219b431b8125014604a4361823d140504a611e82cd13ad028e38a87a7025208f450f8a29042e028c37e8a0c825308f44ef4125901a0f9c60e87d1064e455c3b58771095e09bc17541119c824ea48a380c881ab1d4497340bb94d6026e11b80978176049408880d50606025c0288ae90dc2026c53e83f518e9044601180bb108604442fd80d50606025c02889ce822302ec011884301761dcc06a83030046050c04b80250c3e014404d81110b0a16342a389cf14b210b43538a608223026c1818097004a187c57481290c89026e181809b01ab035409b86f1022104de05d81259086008a088c303012e0354574802303422ac45c783e114250356181809715d2100405d802500461dcc91d81110de6210c09280d50b1a04dc3e78bb5114e090c8758d3307fa0dfc4fb8b29161231bc59741378606025c012812501aa163401180bb108627745528c6f09b22aaa092c0230176210c91d86f30ee60f9c04b8ae9080207cc0a185c70bf6277414487cf07a22ed445381250486359a06ac303012e2ba420080250c3e191415388f302d220b43e780230176210c08880d513a902ee1818097004a187c2a6805115d204dc05d935d019e1914479882d0d8d02ee09b80bb0606025c012854d15d2008c09d81cb07da08342c382a10d3e2cfa0e5c303012e2ba420081370176009430f80230c8a0a9c4798169105a072c50c85cf1449072e15087cf153104ee6859326826f02ec01191b51b360c0c04b80250a9a02ec01191b507da2ba430f864511e620b43e780bb004646d44ec41158f9e4cb414f40bb8606025c012854d00a204549ae885511e620b457487cf017504561818097004a04542c38b80822b0c0c08a8097004a2154574812991e620b43e741158606025c0128ae908021534106861f19e903561818097004a2ba420085fb054e05a454a40bb8606026e04b80511469025e1268023012e210c05d81110de2025c01180bb0726050c42183f70222035404d8871115243bc0908585144a1b6c667409b812e0c0c0118843017604441c980d50a360b140d0809a81ab27741118fe307ee188c18180230286146c0d080d50c8a1614667875d15861efc09b8129124103561118fe307ee188c47588ed21d6218c325821f0a762b0a05dc3f704fe0c0c01180971086146c16281a101aa02ec43888a721d6026c5c982e481770c0c0118097108603547f183f704fe188c28d81a104462b0c08a80bb0c96087c2c281370a76277206ac3f704fe008c04b88430c46050c31b87b10c260f9c3b988ef2476203409d85850b6602ec43888af11a2191432485fb09fa27f205dc62301aa02ec322413b881e151c2a2859f0d32177c2f5850f262a0d0439187eb238a1d5c3898429015e239c06f8cbc81ab23ac87580d4825304a45d841378046050c431886b115224b490586b306fe072a094d0eb0aa504566768ac2817717ec4ee409d87e6293a04bc023013a0a8409d867f022a02ec04b8637101e1c547e69375004604ec33f88af11a204a462b85850b5a192427d897c8253033c9ae8de9146502ee011809d07ca07d431b8137081e04a42c28115101e441462b80bb0baa1f9c8e78c9b0ff1035606a8a98826f027404b80230252098c132840504fe46d488285f3026e0a861c98bec826f04dc63a8b9c84ff04a42c2802318ae0272132c5850046027462b935884c71614011809d18ae0832094c023013a04a4685812082530454094425d8bf217d455c412989a62b0a08ac023236a027604e8ab081ab0ff455e409d812e29ac50982c50606008c0d08115013717ec1fb862310e2321445388a921d6218c325821f2756013c07e809d013604a406a92bd109904861e8890c822b0b141fb85fb0c4621c464288a71152048408a90eb10c6192c10f801f2755093604b8a6a846b225c20e422da48a007c910420d841a2af2111c5f90bf6277a106c587156d082619d80070209072e3ae8cce838305a43bd4149a26209bc36084b6826f4d649ae85871c9a2cfa099c1331c3a383a099c1330ece3ffa099c27f10ae40da082c2f520462f4c066c1fb15a5025e011809701732f8c24385e101c201fc2238054812f121c2f185d50e5207dc31b809701720f9c40687d1063a0cb406640b980462f8c04b81d503ba1ca424385e30baa177c0fb8637101202e418e832d065203368ae8566817318dc4048fbf1db23f542a285231701025e04b83e700462f8c0bd84870bc61754394840d03ee18dc05c81ef17a60a440418bf08173025c1f38023090e178c2ea8be30e52103407081f70c6e075c4068ddd1f1202e43e8409780461ca431b8809081a21b45f1817b09d219b404b81ef21fa3efc5e9932726b202bc7f183f921ba469a04bc0230e5218dc4048ddd01c23e24489840d10da1e9c00d84870bc62f8c0fb81d7012e02e64118ea1058a0ccc190859f0796090407c8e6305aa394442e808b1fa2))) (q (ReplayFast.packedGroup 6 0xdc05188c7235a033c02d87d3076219fc09680c3017a0384536808914ca290c3af81251875038601b828701d9016e05187d3079a19fc08691ad118e00dc0e5805b046e05f202dc0e10ebe2fec1c5805a81c308dc07041cb846e00dc53e40ed993a07045a984f501da29b20e0d18f180a03e20c7c10102a905fe85f9087099a3a1a076c6d301d905f601b8a72826305dc098417ba1d608b20b9c5b319c1057687590e90aaa491209dc3810381028e55880a3022e284c09b83d30bf60fdc311877f114e22a464290eb10c6047c089864b043e081417782c5003d04de0448b14824b0fd451d4117806e29aa070c0891489028e01b80a281371b4c52c40978866151c7768042806f00dc04b81251711025e04b8ce7167200dc5fa809b01c20fec30f811681c300dc5fa80970e52026c0288a8707e60e04509823d16122b7a04dc037012e104431a8fdd12ea0364948805500fe10dc8a2817515ae010c0448354812f04dc070809b012e00dc0928bf50276494c48983a302fa13a406c882f0262451400c807f093a07a41bf858502ba0e1209dcb2d152e27d411e839a826f04dc09d861f0136025c11e817307f2132c5b3417395f62dfc1d38ac4827704ec070c037024a03845c440b99416433c4ee409b812e00dc5fa81250172351c04d808913da2d049298913074605f427480d9105e04c48a2801900fe12740f4837f0b0a1ab40aec23d142102e605c809707f204dc11e8b6714462ac209dc913167104de01b8bf5142502e605c861f0136025c01b823d168a494c48983a302fa03640989145003201fc24e81e906fe1614180885507ea0d4447693251511026e04b8037024a2fd40708137027600dc0928089163a026c55e413b87fe04ec4ed8a0702ba279a092d25101ba03648a281248277240450e413781c20d1404b8037011205ec09b81731152218c86f810d171604960bf85a70e7e049209bcbf503ee2884514863310da05fc2d3850d24a204943d886131c960eb42f880d90dea487c3ea40e1806e2fd404480e114e224d444e818f0b9608f43c48be302b223544f740e187e6025c04480b9047a2dfc5918137158902e601b8bf5144d026e2fd81f107fe188411e838102760eac9d38b090136026456e864701c202e49c2417b80a2240458f4173847a2a2a04bc037011205ec0e58b89006e02240bd8173012e0144582820d17222ce45388933042e2b2c558421783e2284a106cafb13c62b441ed8a710c3e17e449990ef102e1f043ae86f31a2e1bec2bf8a8282f718448719253074605f42f080d91bfe04c468a8019228a01fc95a4173806e05cc0bd8b9d039718cc0bf85a70a1a15ec91e81251bc637220bdc0370112025c0b98af900a22c145d28a25168607c420187af05e629c449992cd158505ce0b9817a831f03a40284173811200dc04b872d00a22c1431b880d031e05cc1e38a1d047a3f420b9c7b10c2207dc0b9418f879e187c5c880e913ee08f44bc417b811200dc04b8ae882e718cc436817f0b4e14342bd923d17460eb43648cee812f18442438be3017202bc04b85e102f605d402a81d715ae10dc5de8042824b143447c40e9879e03a204bc48717c602bc2ef817b02ea264201bc637024a05cc04b803718f905ce39481259722025c0928b0516ce100c0ae8ab08297022431b8b4e824b2ba42438be301c217542f0817b02ea2a9c12f8cd90031026e1fc85c4812f2e0404b809b14261ca4028928110c622a4673868111da24540924097812e2e0209dc62110da0fc41db817f24a217ec2cd8301021a16148b2813b03d104de1c08b08812f026c04b8a1300a24a0443188ed1152218487483d90bea04dc43683f102fe494493180511516106c54e837f0c4240ec4bf87830b0a2f2c0f6813b80fe19aa09bc0512502218c476891511520f64417838b083504965458acf0f9e2a5a054c75f1875025e04b8be302ea05ec28084e91226038405c809b011202a4092813702764a0443188a915162cda09dc089162504de48a8e6711da0fe41f98a50824b17d45998e6716f22c2c596812319e102a627485f501122b5c07c84f50c8e23b4167886307f20fcc9408b00812f2f8c0ba817b0a02244c07080b90bea026c0448097015227aa04bc4e901122b5c07c84f5012e191a074c381116102ee10b8a26815328442c380a9140a03a432188eb11e643a44168125017627ec1c083f3094904a66348e4505cd026e11e8a12812f23ac47990e9105a04941e8809707f2106405d8382812f27ec4f8809187e6248a044c0910bf617d42fb809b02520a7404b80910bf617d42fb809b025202240b9412982c2250c5ec89988113025c0948bd90136024409b823f011104de181809b04761ca4094863719fd04a604d809701220a742fa85fb047e251a04dc0910be644142fb85fb14160c0c04d8051012e04a4048409b812e024404d81298be64414051c2372661026e05785f3220a18dc05c8729090e2f8c0bd817515ae39a467f81368123028c09481610136257c0518129060608ec04b87290122322c0b08ae4812318dc40680a30122058409d8bd9031e26e209dc0a31776025a094c0a30d0a025a05dca7113e5028e05d8097060601445f1817502f6121c2ea80e10e5202e4336840d10da18dc05180af15ae01545e98c9d01f220340948137027608f41f6413b8c6e) (q (ReplayFast.packedGroup 6 0x5f440085fb004a08ec02c89a710ea260c42d84fd12662634431813a82fb17ec4008c17006d05ce4008025047617ec0be81fd02e62c420fec801181e2184874915082fb21d44c189a51be631020a5c11d172103fe07f8a12826b047451340ff83fa200407f8623004a08ec02c817d04be099409a814b10022c0c43a859709fa4652132c14b1625097e400815f0e3a21ca0fec0ff1002188c012823b02fa07f44008025047621d449c88d107ad07f6311814a82fb200431180250296260a0b9c59304c903fe4008025047604740b9817d02c22c644008059023a242c45788d103fa04d407f8b54826b02f4281813483fb04745c5417d9002009411d811d02c22c644008623023a242c45788d1189e2e120b0c801004a05820b9c11d16322004012811d0e2e26ba0b0c11d138504de08e8a7e80470094011411d823a0bb40b0411d823a04da0b0c801004a08ec58a811d82c208fc08e8161100205ca0b0c801054a0e3408e83a11152218c6078a12823b200402c91ad023904d61a684bd0269051e40081fc823b0a9411f8801054a05840be8b8f023a051c31a838d21c226dc2438aef0b922ada0a3c2a5171e05f431b814704be0fdc1f98af11499097e4008161017a0e3408e83db0bf218640d0841b192222a445786f321de23443df88690eba0e14323858509ea13bc2f3825f14e637243ba425f8c62097c3bd81590afa1e6c3cf879513ca2cfa0a3c801054a2e3c08e83db071a0a4c0a385f9100205840d086af1772191c53b858525e613d496088a921de170c5ca414790024e4a04ec3f7013904d68e085a5085a04d49a08d51028d033e1fb80ce82fb05f4152838d10020684181863715e20e644078f8882fb0a9415382af02fa2872157c5f9100231c2153c2a5100218dc3788a2519f630a45ce83f315e22d0a0bec80102fa2e2209bc801026d0a964008036854302ec50e427f90c634ea126c3fd1671083e9168ee1041d08f68d68fdf1789048e091842506ea17f211bca9901422cba118ce411b1507360bb81cc84471c3446e41fda35a01620becbc30bf644bc6064173804a2b920a5c3cf12f10496204819a80b3058401bc9ab004b00dc1768125004a2ba420082370c4601641188037049a13643d68b6719ea2e3c2c389871701009658a8ae9024a10040128059006e1ae486e8c85017e043409181731701049601b81250606052c5354125806e09fc092817d006e09fc535805907ea0f6411e841d114e25d49488ce7019605641658b3882fb00dc13f8125004a016451e89750d02339c11e80d901ba2bcc0be82a11ce10496574805907b21674012808503fa08f41fa8cf5083a088c2c288a711520494874886312ba3642111c059047a17ec86e8222854345141cb8d44853f0e5c0f740c580aa112a054c7df0af900965a9803705da009202dc7df1b31009602c802509fa1ae2012c059006e02a418180250296016c30f823d0b0633d2054c0a900b200dc11e80c514d509fe0a58a4482fb01645688a3d07e60e04340830d0601031631b897525221a043c58ce701b2015406284fd0a1208a46c740c592ea0364948805518fa228c386821302fa387c062426b845a1f52054c03705da02a2069c6130a8a25ec2a040a997220164054862107a602c64bc8ae8815308f402c405b8b1a08dc5224059942600dc5f085f321c245247ef891f00b6016405883cf07d20fdc5b480a916c502c63118b1701a62c1a02cca1300b600dc8708fdf05da02c45308a3d07ea0164536405b80b600dc0588a12820b0e4c08242658fea1622131cc351b59098675288a484b30fdc12c425f84661742106c00d041909762c28df084b7001c5e4424d853200da121c1a1004508ee181823a846f0c0c012416183420582116c7b10f8d088e4008498843f0fac28f421783f21452108c49b13fd08360088d0e839709ac3f241c18a0a0ea20bece95101a490c92e868119ce18d4395916d0fd5052e17680508277367c9de412b8962302c25c41258a0610b412d41218c2a045e36b84b8822b1b8c51d40ed848a1b4c7ae40e19dc226040f740b59c82079a044cafd0111028e3118231091e1912044c31714e5011e53f8c3314ed00e673e81ed0202067a01bcab101da02d402380a3006e00e4530823707ee022467b875d18962df2044c089006e011c01c8a6107ee08dc5868b6f01c225cc5be40e18ebe2df201cc1150112028c01c80b5008e431c8cb88ff09ae01e408b8aa3046e2c3407081210b2204ac22884b50f363292090c2451eb503862c280e0822f028c02390c702950456023803714c102d605a80ed822e17dc1e883e8819f0fd451f40b5808e2dd407680cf07a2011c05180370112187c05a868714c208dc586813b165e04c409e83d1119202645fc8aa700f2331c0f4837f0b0a1ab45708245022902d605180cf027a232405a8211011200dc02380ed14c208dc30f83d10c6e1c544078fcd0f6a04ec595813117f22a9c143807904c207a4729806f0b6648e2076c0a3218e033e08b83d1019e17dc1f440cf822e011c5ba8047019e038659e8120819f161c5b7405b846e29aa023c0a30fa60ec41e6867f025a030c8d680bd118e016c067862307ee011c12e80e10196334a023c7d307620f3433f812d018646b405e88c707ee188c38780e10196011c10f40e1854a0702067c037146a) (ReplayFast.packedGroup 6 0xbc696d82ef07c6092417883ca821f4a440ba897501b21c7c78680c50d021e2c795862f11461b740878655091a00fc66d829e821f4a440ba897508221ecc0fb8335021e31a219ac1f70842443c77543258b560c9218ac62f06290256948880317a2207c2b5809486671ff45af409592ea10443d98f0d0c5e07dc3068ba92352200c5e888810a0a31cc2de80950dca14b2194c66310b21972192d25111f2175c07791fe86431fdc5b0431b8c5e1e0218bc4091bca18bc11392630a0a02240a585bc862b387c698430f9e1a2ba2186c3f719ae310a185c5050cb5082617a820920350c266b68d7304dd0a067af8f8305023f02180cca71a950bf608285b885f3275c37d8a0c85e728dc51786fb14c50b9e8e18c37176e069463142e59a7a079431f42d98d9a390498242cf9c6206ac7a142cd9ee609f46ec42cb87c63ba2157c48d16a50a9e0ec844c854b145c98942a3a17242a46bd908c85370f54808429584ea3dcc954868f0d263f247ca84c7226e09fe45c883b04fd0a4e31686650cb90a263d89397247646da011c0230a9d09fe01184fe84cb47bc09e81310b6202ac5fc871f03d1097e6c5843c84bb050c12cc7730a8909163f688cd00be028a121c39f024d08fe27c8a02847708e410cc233139d07f60df8ed883e74cec25b41f19bba2bd47df417d8c5a198c1ab866082f71ff45124173846608e44e8415b82b603020aec79b1a5d052e06c86ab0822061c6c99341052904ee3408806826b17742ed8d49203904a62078eae82473dfc6e58f0f03da06cc4d540ed8cfa49d46ca40b18c1e3062048c6270f5902263058a90806f03a40488037011246a45e884f50a0a141c2c285b114262c540918b7516b613445ca4089806e02240484093860a2e72044c29907de024c31683d1016204a40768a7d0c0e1ff437d88b3026a29842828d31011104d6495882b1252223c1e880a10546081c185881a81db0a641178305026a14143c392eb0dba03b45af413584b22df2094cb21060a2912049cf2b1e1a4a440498175025102c64f78a25016227a478689cf07ee1bec31683d1053204d428287871a624bac36e8a010e32489412286d3206504d63fe8a0b0c0604ea058c6fb0ffa0fd41448a57061227dc4548f2b130a273c0f9829a806f2e2404880b11e5600dc5c881f11e1a3cac0a587f70269052e3128dab07a22b2457f82890fee1c744ae8851116224dc1a38894806f0f4451389ef006e27da058c091142602c45358b1517221fdc11785cb0c4e0fdc59c8a31114e22a487590e902ba218c621821d0fb6453c94080cb02b21e0c2ac871b1702447c2d8934f1f39048e5b38b8102462d4a058ca6b0122284c5c8822f0c4e0f44058413b87164042044c38b011104de4038b7a825325d420887b303ee0f2c906812882471814285812281232e2404880e980462e32048cb1501d204dc09d8b8f1e1a052c948897501960564786862f1e561ff470f8dab1a6202445688c6715dd0246048838b0c79024659f87cb0121052e3fe8f2b1b56201c5a28b7b070218f45cd413b826e2e3c0748b151426181c3fe814b02e604ec28282ed146a2aac1fb822f0f4504ee31687fd1a620bb451a813b156d05ce535862715d21ff43d6414b8ffa29fc56286270f5a052a0b0c47516a5055e305881281d32e2409b8b1514262e3c01187d7100e055c5c68625079e1fdc7958f0d17de03a456887ef165d055e01186250fae201c3fb815714f62b043d682ed15ed055e31283cf02ae2ba41768ab082af1fdc62387ef12f224cc11790ef146a29849b38505102202fc445413b845e4a9209acf2b026904de5588b1500462e3409b813b0b622f445c8414b85da2bea09dcb9100460fac5c6887707d6183440191350fa21c0c92e8157256623da09bc137079e04ec53b8a1d0c5208bc4bc8d0c827718941e78a6b05da284c11780b0826f008c5c68f2b17121fdc09ac0e91671047e2168c770f86150208ec023171a3c3440188a2823338b412e8119100a11dc846411989064e1a089c02316b902a631880a881ff3d2c75d82191f8502ee6f783490f760292051c7fd1a69016674a872680a31bec37c8aa8806f0e04012c7f71161008e4008023047e00da011c80100462c540b980250bf620041fc8c29006d0096028880100b2009409a85fb07b2028c0b08c0f0232219444c838d18520e9418a875d023a32046ae8dc9173d028e4008025023a163c4e14051826e014409d8801004a174c3764051814604ec4008051023a02ec2fd8161181e218c47686450c3a121c24f40bb81fe014408e89d31202288405d88e08147052c0b9862300a20b1440085fb07b2028c322811f022623ac476817b04fd05ce07f8a1282972004012811d026a17ec1ec80a30232270a09dc8010276188409b85fb0c8a23b44318c0f006d051e3b482fc826f20040128637026e04744068b3a826f20040128136827704d41ec85fb1002014408e8161181e046443180a311da191418687f114dd04d607f8134826f252c07fc80101fe090c08e8637101a068459d4047a1d2011a07fc14702c2200401284151381014657482a5029603fc02888751a4224ea07fc801004a08ec07f8a45027604dc31080ff100204741e7838d022a311209dc801004a03fc4af4137826e03fe57480ff02962004012823b02e604ec0fe8b148277))))) (q (q (q (ReplayFast.packedGroup 6 0xc746838917226908561f5860d05da1f4426e865905760ad407c915b1741010e07485b516a61b4c00580e90b6a02441f5873d04aa0e4c17a82150dba034c17681470cb2010c133c7f71721051e07485b50dba16ac06982ed02164cd46ef82b3028d09560748fef043f16ac01b42158ac6498402441099b2a48bc99a85631b19024604886d30211043e6ea8fad08ee3e42084c0e91fde16ac01b83e30b6a024408488070c9e196436e800b01a6043c0858195056623049c093010d924c0c2c041958216051e47180f8821f03a42da80910212201c0878fef0b5600dc32786590dba002c06982ed19b602fc07c814701664c8a0a3c5b50ac60f8c6ef8db3202623d462e8580828737547d6846b08ee3e7c7c893350ac62e82048c1090fda03a42da85ab1fde0bb414c811d140229645af8b5b01222b62084c109028303a42da8b5282130bb4069800b01d216d4084812b8a0a02fc5f780f91b660e02084c0e90b6a002c0698109014604ac2d58fef19b600da095c5b506221b742d582550d761414329864d2702115433b86750026005426085190da636142f8410b8a52042c23b845f1c45042e70b846b20f50426074862d10220bb445185b50dba16ac7f7800b01a60a2c062810902160ccc6c6817b045e29aa085c26108760eb46bb41098dba042472a8cc50875042636e88830fca326c21d8e54818b48e446088f6808704cc36c8563266a1aea005c00b0b6203a2005c0e90c12002c60a918a8017002c0a1813d008600da02ac66b2409010e005804303aa050c074860905da22dc467862b0a1a3fa42be85070fda1b241cb831119ca1e641ad836102b61cb4403821f0bde3262021c00b028603a4304813d0282034c17681ed006e22dc2868183030a141c13486dd0e6a377a005c10b0016010c06982ed018a0adc05682ab03de07a402a8d8701d21e042ef85e30bca18b42a2841307960c741cb40c58016010c06982ed01d20c6c283878103de07a445b80f90bca0314758828d132a0d7c64c921c80a704ac07c404381a60bb4007800d016e03a43048507026d002e06982ed0216042400680b701d207bc0f4805300161ec41f58bd10dba1cb40ca8043087208340a38269072e227c3d3923b08aa1db43678d42828f0d8c0c2836708aa1b3c0a3420d87d61c0c6a94147828e19ea0cad30905c60aa41cb854306b20d7c6fb4137a3fe05ba029c5050419002e06981ef02160424005930900a5002e085810901d2034c0f781e9026e02dc10a800b1c820e4c01b400b919e18ac28681850fda0e5c18883e3001504de8ff8e1f026d014e17180530a861d4c3bc400b82b60b0c379800b2531056e1e28da282171824074410981d204242ef862d0a8a150c34e843f0a0a02fc617808f0cc50426815807d01a634c432f86dd0fda03d481581e90bce17ac286934302120f8c085410981a607a40848d3101ea03bc2f38d810032060414f410b862207bc984810b05864c5429782ae8217400c15740d380f201fc04280f701e203ac074815b0c1a0fac08585b11a620dd460a85df1b02034c8a2876e821703a407b815b0c1a45f481a803701d2056c30682a5021603dc8be91a9010a40d403f8195062a07841334315832a03a40ad860d054a0fac07b91a901d603c4042807f00f20bb419483750bbe17946c0871f197a411498981770672104c12d419581d203ac07880f703ca06541ba8d80854b03dc18a91fe8093404c21e88f50091099e36e83eb01e203dc1768b2716ca360c3208cd516a60d5c1288b7f14c218a41528a0704ce2b72152c62715be099c505415b81d203ac07880f7206a056c40386630b5607940f081db0b620e0c6c0803707c60a921c1c5d912390e0630588111a26178480a43758bb2496a1aac91b22f900be017910085ff09b43b1421789f205fa0adc0e901ee056c90e81db03c207948be80850dba03c407582170c5a34c44ba903500fe00dc1f18b271b060a940fd918f00e20bfc8d88b5306aa0d5e9b884f90da605fa1aac68904a20e1c59542ff8c82008419f42a580fe01e438f8cbd0549056e04286dd01ee03c407580e9042e18b46988975206a01fc2eb85d90caa360438f815b23620bfc43f817716a600b40638351845e284a063c6d325f6031c83442ffa62600da0adc5d700b603043db85d91236056c3f5410b81d203dc33185b103b6078407580f10c1a0fac33091350fa2177c2f08709055a457c38f810b26260bfc3be42178cc6076c0f085ab051618b433085d70bb2457c38f810b076e0bec17f8eaf17661fa20cac07f00f232f407b82a703ca175c2ef865d01d1015e304862d0f660b1c22b8df50cea1e6c10b8c69032a015a145c62d07720a2c1478d751d5d0d3603a8e42868f141c2da8328868b46f44d543358b160e4461643258c1a2eb218ac07900fe076c0f080f101d64582187ce57061e11c42329096861f42bc23e907e85e31ca4451411d81d20bc42d58f2b16a60c3c08787a71e1a1cb45ff811d17222e2448186dd21ad0bc65a9830f021e2ffc08e810f1e1a1cb417886dd21950bc65eb810f064a115431783291e1a1cb436e8175a15e03dc2378e3e823b1c745c8410f823a3c3418a810f05dd04764ba80d9252205d438f8f0d018a047434084110f662f5c31781f70a0a02245828ad71a62346c0eb803705e213b42b18c2105dd) (ReplayFast.packedGroup 6 0x1ecc31781f70ce619c48f184c1089231ca0c8c4110956110c3de8cc506a502b6317801d065206746829290811318bc07c89750112089202ac62f001e005c05680d900aa03e44ba8089a6ca0ca2020c0bf0c5e022412a80f901b2002c020819104c60e720c8c089017e18bc12a92c7000e06440598dde851b14dc6824191808202fc317808904aa03e406e92c7000e0bb4634812784e2377a020c0070322001c3178bef011202fc12a80f901b24b1c3f682ed086212ac1bb8126800f18bc0fb82ed000e0acc15a82a905621a8402082e30cca0a3461c91ff0cc20ddc12a92c701f2036406e866b260a1044110872d12a6110475184890e0a201c3d386cf26a90a3645b8033088101c61ce8071073d0a2e07c936d1bbd09a69ab925f021504960068455021603ac6f281250449098e2558437062d064628280bf0c5e022412a80f917de098c11092c70fda002c1768807042614d42de81910f4a049a131c0bf2522089c403870d0429095607593650449049e005821b073a049c6ef880724d2084a114c40b1fb102ce05991e101f1086e282860b182a487210bc00b135508561d68d2a840719bc1718537154207ce6758dde83530e7c4d581a9071e16bc2d48151088626a455041a9873e26ac747843b087e0e3c55085a31351042e0858529079220fa05dc0bb02e506967ca82471ec106565308a0b16ae2dba0bacf15034a3b4a0a3cf17034a3b5209dc7410e663ec209bc3e3271a4b747479173192504d67288d8c823b26ac069823902f5045e7878f1f1b29034e4d58173047208cc1c883d513920c4c4e340c587ee0472033c1bb038a36c46db82771b5d014e61a826300a606940df8f1280a7374c0d48dbc80872dc463d8a1a8073160c1ea8419202222a443180390472406201cc6f91415002e005803900ce010c07480c50a0e198c3f68fef01a60bb402983d5022e201c90e87b3026a17742f9860b013202dc155813703da07a41bf92e3021a0fc420c901111521be44318207141504de09b813b09621a4c149413ba59e01ac92b4137896e12e403582930cde116a029c00b008603a406285070f1a04dc155809900a617cc2ee800b05da019c067803907c6010c07480c50a0e198c3f68fef100e1314512813b045e29f209dc911274e0e1c5984137801600e4033804301d20314283866301a60bb408b8135100d014e00580c501d2141c021921c801700e41f1806701d2010c062850706ea002c06982ed0c1a2f4460a917d0e5a014c35282ab057618546e04053982a141c07c80531b66110c9d286e8826b141c07c80531b660a4c337869303e500e603380e91fde0314021800b01a60bb40a38135072e00e40f7413585da034c0058043018a03a47f78067028e141c09a921d07d6305409d81e91cfa495c352803f26a204da09dcc1507d6141c0c08d87026e495c007828d1d46110c38482c2826b0bb4069800b008603140748fef00ce051c28383750bae17542ed83470276102c09a81e906ce06044bb87ea826b03a406285d5068e102c17680d30016010c7f78067028e141c73e813524ae03e401f935101c5051e28383750c5645f443385d70bb604ec0a38396827707bc0f68101041638340aa4067808603a406280d305da321c30685070cc604ec5eb862f1e560d1c1148067096d045e1f1804301d2031428386630016034c176862b22fa2224433902b0bae176c2ee860d02ea060c80e80f91b6647d40ca81ef022e0f2c4b88b7322524acc25885770fd5045e1f187e10af2113c08b82c30d524e520cac1d5032a15e42278203076e085408bcea30496045a10ac3e305861aa41a0420387c6320c3f582c3198a05c20cac7e10aee320c25b82cb0f5505d68be85dd0bb6175c444862b07c6198c0f491190af60d5409f84510fc2353a0a3c1850f3e0d52062c0c501d104761ea822f1a05031608e80c514d5050634e84dc81ff331447e40c5828e2d4c17680d30016010c08e80c50dba1b4c0a0822f01fd05067e18dd51f6e331423d843b1f2103fe5a9814109f2051c41382ed023a3fbc069800b0086031436986dd142a2f4439690c1219603bc084817501fe425c99a88d30ac6336c0c28e5c828f2d4c0a084f905da034c0218fef028e1b7436983511f5a37547db80ef08de3a6c7cf82c9266a3dc20a3c2ed15d1050e5b5871d15b5050617680d30016010c08e80c516cd042623c847b1c7d031628280bf185e499c07c8db3202502461fb937f04060264086821b01f1010e00580d301d23fbc2d585b50122047402188031a0203145a986dd1b1a0d44535404987d602fc111821501f1010e0a0825501220fac074860d0b6a1b742d5800b01a61b4c02182130fa2137466d865905760652021c25500860bb407485b5023a104c04887b10dba034c024870d0e060ab415a80d1122e020c18e92d71bbd01260a086d304aa02441f580e90c1a16d400591350cb204240a38563009239e405b8b648213050412a809107d603a430685b50dba002c06982ed065a0c7408483c5133a0b0c99a80bf0d4a0b92084c0e9012218341f591350cb204240a086d304aa010c17685b5023a104c3d88fef0016034c94680f90286088c10acdb30091050e36e8cdb042e4dc2084c1410da6095402182ed01d216d408e841301220fac30687b10dba002c06981090286085464b85050cb2)) (q (ReplayFast.packedGroup 6 0x1754316921d07d602dc3e1823b014902de2a2851d09b9023e492839f05c600d433187ed0cba00743068665087a023c337807b04d902b62eb8840814b1cb4140839102763e02047c0d30ec501ce03983e300ce03c402a804906ea03ac6c0821b011e0cfc19e917305ee4d02047c035011d01ce0338055009200d4005821b073a01cc02b808f8d3a05ac3b98665243901ce0478ea280cf001c02a8049042e0674176800b00e6023c10d839d1d46019c02b80f91b664e92047c609003a177c12c921c80e70e7c0ce4049842e3fbc0058073009216bc251808f02a20e7c056408f8092128c2d78055000e3fbc00582ed016e023c8f3926b01ae005c05f816e811f023c02484a300e6029410b40b7811e012425185af00e6015400382171fde02941f1800b05da479c93580170206038c19d82b301f1023e1f180490942128c2d78055000e3fbc00582ed011e0cac01f91e7065e49ac00b80e301f202fc15d844309ba19bc08e826d1741023e0058049073a16bc02a82ed016e1a7404791a90c5a1e5c3bb408f816e0f7c02485af05da001c02a84a300160e7403380f91b664e9434e84a1042e3fbc04787b90eee491c05d408f809216bc176800700aa128c005839d00ce03e46d980b7274a1a7433283df0942085c7f7808f12324db405dc23b174102de02485af00160e7403384a3042e01cc17383e300aa015c15a82a91d46344c26e80710113201c4084067817e02dc15993a500ad01260398055000e085c005804901e200d493493690112182445b853700ce0e741cf8057056a0aa48b984ef272e17bc1c18071100d019e36e8537006a021c030926900ce0f8c80d839101762ffc79b81a31de902ee70981171f023dec2348a4680cf0b8c1c786dd00cd0226024800b006a4da4043926901e201cc02a82171fde0bb42b191d5087a49ac662869304260e042de88071bea0e7419f838f00cf1d8c76e8bff03463cda024c055000e002c17680670ac6022405f860b0256012407c86dd1b6611048098cc5123216f44038df5073a0a2a033c073042e002c30485370a6a14ac033917301760e7402b839e817729e4056c38f1541019e29585350a6e015445b860900e6001c10b800b05da02fc21a821301f202b4330817d00ce028c1ce81bc815b0b9c3f6864f100e0c442f88d69097a4db4046839d014b0e44550408d881631446b58d1c80e7015400382171fde002c1769365051a023403986dd0caa02b445b81991352029429a9173087e015c1cf838f040502b604480bf01f236cc2259013123102360058fef051a4d9402a800705da16bc2d484a1033226a404680a5817e38bc07c408d9d464e9422180570cde0e7c0f94073a6ca01540038fef00160bb4039812b011310f47528e0c80e70a349b28609116e14d4330817d0332019e03982b50572019c3e880a280e71f3405180670566344c8b940678dba015c1cf813280af0f8c4874055800e002c17680f50a0a141c8b980550cb2194c9c6864d00ae019c2d186dd135204dc801843f042a1f343378cc50fd233ac051824280cf015c02a864d0a0a4e3432986590a0e45cc07a80f7000e085c7f7800b05da129c21d8cdb2322084410a866f198a1fa467580a301762cea02bc0550c9a141c282938d0ca619648b980f501ee001c10b8fef00160bb402b84a7087610f48c882110cde0034136806680af3a3c17391730a56015c15c869903520cfc1a082f50739015e10a87cd00ae028c75792af0fd1015e18881bd02b631ac1cf40558a0a141c8b980f501ee085c7f7800b00aa014c01f919d1dce14c421f86090cde19c434980570fda1944188815b05860ecc1f185f1029a005c26040578c121d8432f862d01462d4c5ff834c80ab1414283917301ea03dc00382171fde002c1768055200610f421f866f0ce21a4c34e8ceb00ae1d84033c0bb1741015e21f869d198a10f4304900322e61fb4328831100ae019c879819880cf0674304821506ce1fac1cf9397100d015e298922702b631aa02ac00d007e26a4925819d06ce015466d839e80ab43cc467807300ae0e7c403808f2475001e00581f70c5e001c07a80ef0a0a141c6f28225242e45cc1dc8215081209848018609001e066c2d1850d119e08b494c40419742019c814400781120104003862f03ee002c02a839d073e12ac20483e305ea00fc683834109821a7404687b3235208a49e4852f26010236020805503ee002c044839d08120e7c1f182f51a0e130431782272692001c255803f068200d49318329024e149494f91b70942195430680a30149022602080070c5e085c7f7800b05da015404480f1016e039c30d80ad011a089409391011d4a12846ef408980aa0104003862f042e3fbc005808901d602b406e81270322195430680a304420854113828d18420832110c6a922520d3c01f820d871e2cec77c81b71c1d0646093862f03ee198440387b1041a13042f88191055a1a648298021088616a41a78011007e14641c787591542088464c419187d61ec431781f7042a13741138561236d049e31781f70c1214d42958661100e0fac13540dd80163fbc10b80eb015a037402a8041000e18bc0fb82ed0f66049c2d786090a561b7413185f0824f4a4420887b30c5e07dc0c8825508763c742d4819b0f2e478c13185f10caa049c52a4263898219d41368dde84ab) (q (ReplayFast.packedGroup 6 0x16bc935401b85da1cb400382171fde002c00d802b00e6417c02e908901ee141c70d8b53009207148488e5110ba0c3a039c1b9035a070c77e8f3d011e386a02ec02b00360bb43968007042e017470d81b70356071477e8f3d21224e24827807316a61e0443c8275201101ce22e846b26ae41fa02ec02b05da1cb4003807316a6017483f84690dba425a033cefd02023cf202ec905212e11745ff402b80360bb439682171fde002c01580f700ce033c02e8b5308ea117c069906f120a4182069c1b9035a034c2a58f07120a3bfa069cf4b120a3d0202ec02b042e019c176872d0036002c0408fef0f020a6407880eb01ee033c06b80d32366089402e40d7837606e48358eb71cfe12b424b8bf720de418441c91c902d9034e77b8e4f1d22071c01484c901163c0c05384ad107a166478340cfa0ca06e40d68f011e86023e08080310a961e040a74067805603dc00d82ed0e5a001c04780cf00ce2d4c8d8803d8dba00f2067c3290b522d4c36e86d32181023e015801b05da1cb410b808f16a611cc23a845f014a24148d8806121964a742b48f0703463d2a052c6dd215d023e01580738036019e04080eb01e203dc7f7800b05da0e7403383830cc220446c0860d09560472033c00b073e0f8c1ce80eb0926017490281871aaa30e202ec21700733fbc11d402b80360bb43968007042e002c01c84f500ba019c5a98781065216a4015839f073a06dc0d5807309664cd40478655100e124c11180a51d8e3cd419582751e59029617a83e306be2ff41e582ad03120a22047c6610c1a028c7858f4f20ba21e413a903e80e7002c176872d003600e402e821700ce2d4c27a8329005606ac0db85a90f0201cc330860d01463c2c7a78e75271240fc13a905c80e7002c1ce839f05ea006c176872d000e085c7f78655100e124c11188350f564aa436b867700e635ac8f1815b193233a40fc8c591352053a039c409047500ae14c839f073a0c0c17a802b06ba0d7c1b08dfd1b8639240d18db900e60cac71f82771bd901ce24a8e27179a230c73a887b048e37b2015c30317be2f7414c8c83251a37b46d4802b048d019e22e847508ee1b7471f405d842e349402e845d08e611dc22f8e3926ae389a02ec2171a4a13d40038fef00160bb45a9878100864cd4034918d0965010e6928043036e070c77b90490202053c0a8824904ea3fe2021cd251bfa382c0dc8db90202053c0a8824904e637b201cc01b05da1cb40038217008600e40108d2508ba0152021c2ed042e001c396801b0086017471882cf20a206dc0e28f01217a019c22e846526ae429a033cb530b5e21e413a800080bb006c176872d000e085c283804916a6015636e8109061e217471c847d219501265a980751b8606bc71c8e510da638fa021d3350086117436e830e8087010c9c48021059d010e01080399c62070c83240218a0e2d4a00dc2ed0e5a001c7ca8c9f003600847c280431f6203dc01c40439f0a327c1768299006600e66ec82791ee64404034836906da463412d922e806703c4075805d1cbe3a7401484c90116029c41c883d239222e44978fc3120a463401940218036001c176872d1f2a085c005829900723ec402180f101d60afc72f8e9d1ee600a4264808b014e20e441e91c9117224bc7e189050041010e176872d0016006c64f8dd9073e0e749a4835f1ee6320c13a8f6080731cb407b80ef0a0e376401c80430cb221747e881350641010e7dd81bf1daa2fa47b9839f0dba0cac7e182771ec100e69518de48037001c176872d1f2a085c14c8f170072006c7c24039836a069c0d88fbb1daa376407b80f101d63ec472f8e9d0052132404580a7107220f48e488b9125e3f0c626890500673dcc010cfa308be221200dc2ed0e5a085c005801b01ee02ec6ec86590ca6051c7e8839f01460f8c67e401b85da1cb478b8329003619847e8860d0145006e176872d1f62001c7ca800b053219541ce8807073e0fac1118303003622dc01986dd1f8611d401084dd05760ad472f8f61034a00ae89688468043008409d8fc880370c0c7ca829900360cb43b980211ec206942de8fc910fa11748b8913680370fac6508c9f09ba0aec15682b51cbe48541a58f6100363dcc01582751f46376400ec4972361001e02480732056015400e8ea300ce002c7f7815107c6035c8f3810306760dfc00382ed0cba18342f9810d0cc61fb410b803902e6033c1d088a910c6010c4188a2480e7019c01f80550092198c3f68007042e3fbc00582ed0bc61794316862b163601cc047837f057a23ec06980a5017604541e383f7104243ac45383a081773eec6ec81b31e2d029605280ba81a7002c0cc82e906be462205dc0bb1b8606bc71c40bb83560714793827505063ccc7a286932551023e03982ed163618ac31680670092015400382171fde02ec04780b7022a0f1c0af8dbd1e26072478740bb807e002c0cc8d0505d2489c29f80f907c60bd4159833a816f3eec7c281c91bb1023e04780a584660452047c0a5011d01ce024821b00e502960e381ad1e8d023e83581af1e7101ce03380d7124a03c402a804906ea03ac6c0862b000e2f941768b1b0baa085c7f7800b243a0fac26e897b0d324d046f38953073e0e3c11d8f7d1f021cec7c2406780aa01240568663000e085c7f7800b05da019c01a807305c6086c1cf8925011e) (ReplayFast.packedGroup 6 0x3e0423a8f788057000438d8fef042e006c010862d00160bb4015805506ee03e42058ecb0fd50086176800b1fde085c003800100361c6c07b80f50a0a141c36e80210c5a00ac0179321245d00be316802b0f660aa41588033141200bc01c840b06d61faa01cc62d0722011432c812280670e7c9c4807106560b9a015cba11b2a0ad4154839f073a01c41258d390451008636e81eb1b1a4cd40a18ba100ea0ad46e68da5099a375a004c2ed00163fbc10b80010036002407b80ef0a0e387c6f281eb0dba10241ce839101d9002631782ed00163fbc10b801b001200ac112822701ce03ac2048021073a0ddc1c882b51ea500ae004800b1fde085c00d803300d600e41cf839d07c6061c80e8021055a00aa01cc00905da18bc19480331fde085c00d9357092e493499a8d94806718bc004832905da00040058fef042e001c00d803303d61b74134812524c60e741c886888067002417681f700163fbc10b8007003600cc25980f101d6008490b8de5055a0ad41de8409005e2922019c0090c5e0ca417681f700163fbc10b801b095a00cc90b8de501f20ee41de8409056600bc1ce8556806718bc0048329095a0bb40058fef042e006c07393bb00420ab415a82b90aae0e7c1ce802b9872124c46540218002001c17688dd04a2050a004c62f03ee0bb40058fef042e001c000801b0e3625d42088e09252231a4031827100121b745d08765055231b41cf4009a52231a48a0897501b23824208862f0011006e11c8a1280131e0400484b11e3a16a464d814b04a900165a986dd0215000600382171fde0bb400d8001000a33148e880210a0e015c4ba823a8043006c00282ed198a47440008007042e3fbc0058b53004203dc07a850500ba2ffc03a8bd51c2e369c2668e3d055a0ad460f80711bbd00867f7821700022d4c00d800505da33148e88007047638243c5810a800b0014000801b000e085c005802116a62ffc03a90971c7e03dc860804908be46c40698df5073a41ba010c0050002006c00382171fde141c11d80099c124a4463491410965001600d862d0dba1e0400082171fde002c176804f12ea38249488c6927764b940214001803618b4003821700160bb40008005001200840158fc3011e00cc34a8f6104fe300a019cc9f1e3a0ee403883911f0900ae27a91a900160bb414c8cc523a2325c03981711f82131c02a80b31cb600a407288b9107a029c0458e9b01d62e840158d9480433e547c88cc523a1002622e80091f2a03fc7c8400988ba11dc22f8009198a008447e8dd4804323f429c8f9e80133f0c6ec89051f45001600d80010f660bb414c8021007200f407880331cbe001400484f2807b327c23a84f505da376416680a5050a3d847c282b305520ac41a58376807313d43688475007a00e41768cc5235201cc0b88b470f0a131c1598dd705063d7a039c0bf0166019a01cc2ed198a46a400380f123c200e45a38067800e002c46e91c7055a0ad4038876280af03ac25984b90d8a16a499d403d89ea0bb4368800700160154059803d01d612cc5d08d95258600aa02ac00b01e20aac159922f191201c201ec4f523520bb47228cc50c5a1e043bb86d10f663fbc00580b301f201ec040803d0ec60e7c1ce83e300ae102c8d9814f011a0a3c429403d842e002c15a82a9261601c41c887411f05008600d80070016323c7ca80211b9a47847b4827704f63d547bc802b855201c2010c7b3000e0bb4010400180361ecc00382ed00023e547c68cc501ee141c47e8dcd1f2200866478283050a09f47aa8f7900aa3da2000c01b000e0bb40158cc5004246a401e845d000247447d6403d85da331401e88fd1f5900f6000847d08c6374429c8f9a80030bb466282990002396405980291eda00e40b188b9107a029c0458e9901d609f46e84039898605c4128400181e20acc6e882830001008601585050a0e006c3d982ed198a391407b88fd00163fbc10b80f5007200f4010405585520ac41a59006807b11f43348479176e23043628dd30aba1bac33d403991fa375472d803d08f619a401c8fb6807b23f45a384cd1f820ad460f8ba08073230416393570b4649ac0ba402b9f6203dc07a85050a0e376472f802b08fa1b747e1402b968e13347e482b51ec209d41418f730cce3f0a00dc007042e0bb4396801b0bc218bc015803d00ce00e46ec8073016e3ec4283864d01763eec02a81c915aa2d343978a52816f001c00d802b007a0bb439682170c5618bc01c8dd909ea11dc05b8f6105660ad407c8fc902761d0c7e18fd11816193c98640b788ee029614a82831f8501ce10b801b0c5e00e401582ed0e5a01cc7d8808f898e13247e482bb1cbd01ce10b801b0c5618bc01c803d005617942f182ed0e5a002c07a864d1cbe02ec05b84cd03320d647e4835f2371019e2828156807b00ac00d862f0bc20bb439682171fde0a6407880eb1b0200f49a080fb047600ca02ec2391405013e9bd8218806703ac07880f71f62397c74e8033005213240458f17014e013c3c7403d800e006c015862b236203dc176872d16a600f4024c47508be0292015c01b0c5e18ac2f082ed0e5a001c10b8fef00163e540158e1b01ee03c4075908902ae36049bd8049047e2d4a024d341009242440dd81af00cd012632784ad21421d1484b402b836e06ac0e280751dfa3cf48488b532422)))) (q (q (ReplayFast.packedGroup 6 0x2b403387b3081e46a4175808306621c543ef85791bbe4b3c3b2842b1fca29cc0b0c22f019d05760f680b7014e04046c4404980920332019caab16fa00cc50541378ffa2e3a085c297158503ce19780d6819f277437e82f880c30e7c36e8e068087042c7cc404181d2182c07989ab0c1205740218061019e04dc8c8843b0d4246742d0936f00a60d8c020413793560004931805d027601ec05f80751c2a03dc0788715131d033e09b806101d2182c07989ab0c12057402181610cae1b74067843b1d4a168433780f9068601520b0c663064603dc05181f11f323efc6ee8d0503f904de03080e90086108c067865701ee0c8c051810b9f7e048c6ee40cf80c203a433187ed0dba033a030c0e900861954329832302c6042c09b80a31f6a059c0b0806122ce3f1a0b3cfb514d2377209bc423014604da085c16301d2195419186530c12182c02180a31f323ed48c885a11f8e042c6ee4163a4c603cc0ae937c827708cc53941379f323ed46bd8fa881e703a42d58185072603cc0f640cf826e195c09d80ce82a305440b18f911af63e7a0b1c1611a4e3e2a0aec60f01d1025e2d9809682b70e4c17a8d5f075a0dca0abc11d022642b20a8cf9b1f1a045c7d6414f9c220474711414d9c76390c27b8e2a828f051c6e68dd5022e373a06ac12901aa017a0a5c14b09ee044c84c414ba19a045c8494149826a00fc69b4147828e3e4435a8f9e828f0f0c5ac8f8a819f3e440678fb6828702340bf4105a75203e2081c62d20550116182822f008a2aba07ec3e70f62182c28282f5072603f408281030482167c27584ed0f860e0a04ac4f50a0e02520a0ccdf047232b204acbff0e9501c68d48507012a29ac316807110062044000860d0cbe284c5588b6706a20fdc0a08ae9180e103c43180d91152087c58a81971355050631691a90a0e02544018811028229aa04ac80305e202520a0c00106a22ac43988b6680e300044018b6d09c601c2023c047114d04d609a8f9f1f6e044c7c8413b8276058408e8faa82773e3c29e8f8c819f033c7d641379f7e3e6408e8fc6826b04d427b811d1f1504d67ce81171f1d04ae5cb8abc81e7175c48d8eef0aa101f677d81ff1d0500d601a843d0c1201f2004c009024e00dc0f280e900fe076407b8375015a4c4c38f80f101e5049e0f281d9010a03a407b81258c5602b43db810881e702ac06640578bb2015a055c2870889002607481df0c1e107c1d78cb903ca03cc05580ad0011048e23d8b52823b11e45a9411988de2d4a08bc46316a5044e2308b52821f12145a9410b89062d4a084c5ab06a9040e1c982fc81ff010c65f40fd8726082207dc61304b903b60d0838e81cb010c9aa40e3864a03a206ec63102b9036654680e881af010c9cb40d3801a3442018c60f197200c448440cf88e62d4a066c00105dd031e305830a817f16545a940bba26a0c643e640b98dde17c2032c6790dce019205bc1ef033a26aa059cb530af2449424640878bd6179c2b9856f06f900b604286dd16a601e4056802d054e08bc063401180220054043402b8056029e08c84b916a502963fb8a7e813f2d4c36e8118811f2e6c0ca8a73005e2862046c4f916a5022e8018141087d009e75c8fc0803f03f4013801e80eb01d45a94055896e0152040c4b302162d4a03dc42516a501ce066888c80e3200c86a8c530d2e2074205860d0c5a1c4c193905b03961f942af91c480af178432f40458c4e0fdc3fe83d5061a107445388a921d6218c10e87d902ce022c54f4003808a015c2ba836300d24cf40a480670006044a033c62b015a012a02bc36303b20e7202ac00316a501169a7857500aa12dc0228b5280ab0d8c0ec82bf0332012678680e8808b15d41b1845d0922000a010c15503d1002e0b48f3e801301e415340038006002c00480211c41010e30680e8800f1ec4003403d8876414c26d403981722892019c607047231d2017c72f013d00ae36b86150db9008600584691c69002e001800908fe119c71140098906120412740078f66028c188400388da428c242846f214900060748007042e3fbc005801b0042000c36e802b000202fc93388dd238e12b415682b5256201c42ab4001800600ac010800905da002c7f78217000e000400d86dd0c5a1e0436e871b0722160c0178df518c20e743f68f7d1ef206542648911142500be1c891a9005e30940ca88a7115243ac877829714fa4e845ce402f8c5a1c6c3f688f7110620ca015c0030dba008400482ed1fde085c000801b022a133c43383c7072200ca001c02100120bb47f78217000e000400d8003022a133c0158391005e07ac43383c70067208418390eb07a6229c1d087f7144d00be0a186d31f5a3e4408784c901e2396a015c021000e055c11188070705000e015802f00f618b43c080f1004246a400482ed00163fbc10b80070002006c01c800304a20e440198739032900ce7d687371f81000e15682b500062dcc03882fe805f00ac010862d05da002c7f78217000e000400d871b00660e440174033807200ac078802100163fbc10b80070002006c1c88032807300ac078862d00420bb47f78217000e000400d871b0e0a2374033870b045231e2019cb4704a20ab400180711efa1cec7c0402f805e1ecc1cf839d05ea37d4205879723621fac160802d0f3a01c412d85bd191a0ab4351402f9efa) (q (ReplayFast.packedGroup 6 0x26ac00780e9002a0e5c3068f570fda45f407a80f717a20dfc0248001009a07a419780d70de6012400080e926c6225c20c88ad10520252026d13113560e5c44f83e7007a1b740c181d508ae0c9c06b804d065a38cc09286dd045e026c539807d00f62982021c00f002a26ac000804300961c54074862b065202b445b8009019a1b7404f808301ba46746ad8456809703a433187ed22fa17cc1bf804900020bcc067805726c60e8445388a921d6218c0938090808703a400380010e2a03bc07b800f002a26ac36e80430096015c026859f0691015e024800100ad012e1cb80cd05b60b4402585d70bd603547ab40438dba0e5c06680070c5626ac0218657100e43e402d82db00c6012a02dd0f90dba26ac02d85eb00c60b5411540638a1a17ac2f387eb0ada15c412f813480b7016c21482eb07620f1414880b880871b741cb862b1eae175c0258ba10dba0cac2cf8d5b028e010c1638244809718ac898804b0aa1003e00a80e9135601240008063001e03dc06680b50e2a02ec2cf8931000e0e5c36e80d100ae32245d082db05a203541228fbf029a04647d440d58ca2201c87c87eb25c620540f440d18dba020e5ff808281770004007871501ee01241cb86dd009a015c09a8bc1268637845d040b59356005403180e9001e03dc024800117a202d406886dd0f4e008e01180ba81a30e5c1f382310115008e01180d101aa043c5ac907881ab053c71040d189ee0f0c08b8e14804703440118e350226385a011c0230d6a4232068d07b2152048c71140bb829642c47148b59210102d69a1845303d20c9c0798396810738f48648119215901be22a88e30209003e0248009001e01bc21e809e80df03a4304806e80c7005407489ab0002141c04280830cde02d403184b0816b020c33780e90a0e0214000869300c60152041c04901d2141c042800f0242110c332806f81d202b41cb80fb2439003e007800d1c8207a45e9839680d319bc031c45b2676041202cc0010e2a012402c80571bba3e6435a8fa880b3391c85b86b5213d01360268e371c32047471e404d809a423c0879094809b2d6409190c8804f4674013403599f208d2016c04900020bcc067936300ae0fdc20e88a7115243ac43192b70439009e0138e251c6e044c70c4027804e423c08c907c804f048c35a90aa803b04b465c40159356013400a808501ee03c407580e90dba018c01681db03c216c42d08027003a0542013c0e91972000438a86dd00922ffc01a80cf0286009c4e4403580920162016c0010e2a021436e80cd00f201fc07b80f101d603a402480ad06ea4874222860f0c1200d422a8bff054600dc65e8069005a033a034c1572129018e04286dd019a01e403f80f701e203ac07480490c1a46a447f87a700c602b41ba844508aa1c7c01a8bff006e35f40979347197a00b415040358b42451401a406381d203dc04286dd00f200042d885a100c605445e084590ec619bc75e406383c203a407b91a90f4e03c447f80850dba01e40248bff08aa35f41508059845e4bec4df4015809a26ac02480151c82079c09c813f006d005603180e9135616d436e8049009a16c405a81110102194c32c80cd0002005402c8069196e09bc122866f04a604ca034c0011356013407480630b6a16c408886dd009202d404086590ca6005402c806901460632034c0011356013407480630b6a16c408886dd009202d40408659019a04a464d810080b31b7402480e9016a020407780cd000201941378059170e377a02cd1350f9a0eb41d883e701aa016417540658cee19bc19380ba802b03a42da86dd009216c405a80810ca6196400380cd002a0b5c03482d103ce019411e8e7d07ce038c89a80d10105019606682db0dba091409980cd05a20b5c36e800127720cc45ff8d84802b03a42da86dd009216c405a80810ca6196432680ef000e0334000806f002a377c36c82530146326c0944015802604f4193801507760f1445d84e4802b019400a801309821ffa09ed1350f9a0ecc1f38e950d7d044607489ab00c616d40268d09135603a402680630b6a2f0436e800108a619bc080c2531bbd02d621e919d0169018e4d581ed009a012405b8101033e01a4035806301d226ac05b80010c1e0d14107813d02221b746ef411181d2183c28384b101c32a8c90e406381d207b402480b70202067c03480631c82000408880f90a0e1b746ca8ddf01c2448c19b831f01fe37ec02bc16105e5013607489ab0092000431585ab019a015c07080670a0e03dc07a86dd03da05e4026800f0156179c0258dde809b05e40c185ab016e1b74070804d0032052493a8dde829316ac05b81390dba052436e80e11bbe0c241938deb024a057437e8b0d16de0dbc530415d845e28d2092ca0b0dfa2772060c6df0ae215dc0594067819a03a42d5862b116e0ca41b280ad06ea1ecc207806703da02dc0ae817904161b7478e869301f212c417085772325019e07485ab06ea03ac078808500fe1114060812480af26ac06680e90b560d14444805701d603c407b871f06ea111202bc889019a03a42d5862b000207b405b8183027e2f4c143829100ce141c07a86dd088a179c02b84bf0096058c175842921f203fc19b8dde82c70b7c02d8d990d961c9a033c0cd01d216ac05b81ed03062f4c14881fb111204fc14390fd0c56012400083290cc6) (ReplayFast.packedGroup 6 0x3a4282902b0016040c33180ad001a003c00487ed0c3a182c0248001243a03f406b8d9d02b20fdc009400b801603a408185050cc602b4006800f09ce029c347802a80274d8c1a88034801703a408185050cc602b4006800f00160332007c0e90a0a0dd430580f1010a01fc1ca400d81f6201a004c0e92056187408185050092000400480f90196002c08a86630fda0dec51e400b81d2141461780f925b640ac2f285e30c1645f402480af01be0b745e981e905b20f9c90e40098092026400093630012043400580e90a0a198c3f681030092218c454800d03da1ea444b92fb083100361bf8393112e1062004c0e90a0a198c3f681030c1645f402481e903de1ea41bf80088017003c4e54009912e011c20c400581d2000c305850522fa001404280d3019a002433f80bd025a0a1c64e4009819a0014074850506ea182c90e8009001610bc383863a80130214074860b0a0a45f4069902b0bca178c3318c9d185e1f24004400b81d2182c2828663000a02b41ba921d023e0334042917d01a6039c00581ed03d20e5c73e800d00aa4d3c73b845b0d7a447a006c7ab2552474488f400b8f520e5c0c781ee80130b4c16e82870796214c08381e8800b03a4305850522fa070401b4003800203a44d580030046001400580150012141c07b80ef019a00dc0c281e90026003401f82af24ea115c16387a1223d004e0c281e91dc2101c00b82af24ea004c0aa8e7d05f6355c22b4013855e49d40c281ed000e18ac30488cf0a1a2d249398ce50f420d6c40384570f8a004c4ce80b8802f0614203843f233a19c446793c519ca1adc93a880705d60ec40454009802a002c0748001001203c4053803b0192005c00c8185116e0082004c0cd0016009407c800900ce00da012c015001603a400080eb05c2029c02a8027005a07a46c5919d08860094034402d8016061401b402781be036c07580e9000222dc09891451262025c1434015801600540138001275203c407380e90cc6033420386dd005a495c0c28867004a1f7c084402d8dba122c349803b1ac64aa465a80c8804f03a400a80cd0dba021407c82e1003200966fa88668033002c01b4015803203a2005c0e90c1e005400588ff01d2487400cc5070db9002e00580e90c1e03d40738bf90fe607a431684d706e20334180921c802b002c074860f04ca005428380e1014d0056074860f03ea292c05382af01ea03bc93a8edf019a0ebc1d683b1076a0bac16388c1002618ac0439198801703a407580f101ee01fc03c8edf003a0dd400c83b122bd0016011800301d226ac00085b5000a03dc07a86590ca6033436e80150016083c47f8edf19720ebc0f19023242632dc1228132802b26ac0118014800b03a44d58023000600140058015843e03a2002c9ab0006008c00a802501d216d400280e90b5616c42da8a4b006d005607480150c1e16d42d58bc1004e078c20f8f251ca5009e07485b50b562f047928378802b03a42da85ab002a009607480f103c232e410f4023800603a44d58001068a0bd41c9802301ee021403c80270b6216ac0ed81e10b42357c0ad83e7004a1c5436e815117fe015c85f90951af642b2013c07901ee03c407580e9000202b41ba80270e3e2f4c0e6402787260bd48af844507720ec48b781d32019008e4d58003072603a41a2802303da02dc87e8159030a060401e8043269e03a433187ed196e2f4c09f810d0002015452f86c104ae039401680271afe495a021c04301d100f61c980e903da061487e803d0087141c9b793430dba0aba01ec39301d207b40c080b717a604fc0bb81850cc6033420382870522461442482ea804726ac001839301d20d142da85b10b564dbc17a80e90dba033400380250102051c32c865317fe00f416d805f00460f9c8ae8d4117aa1ad4691403d819a101c17a8001230a00f438a80571bf500f607f80d900ca2392012c40717823d2490940238146016200ac00100dd003e1008207045e1804539400b83ae2fe465c400393560054001800f004603a42d585b103ba16d41bf8049000200dc1f38025112e002c53b8a1d16ea08bc095402581d221dc066400b81d218341f3803d00024d8c1bf804900e2225c0058a7f004a2932005c7a726c6010c5058a1913ee0a8403d800a808708bc20b88a721d60ff454c8b97165d008e00789ab002a000c1bf802300861be40248001013a289453e8ac3045e2e5a021cb7d000226ac0018015001e1ac4011c0e90b5616c4011837f00024d8c1fb8043045e105c45388a921d6218c02587d9046e0ff455e8b9716e9012e11783f700960ff45bb8b97157d012e54d8b971661010e5128a1907ee17fc0bd829a80470124535400f802a003c074400381d20054001800f868a0e5a001c01501d226ac007862b0046141c042917d0bb617740218003019a0e5c2079193009612c466e8054809711448a081e900ee4b8a001c0e90a0e45f430680430096000463085f30bba1fb4056808506fe012438d87e30152000c06682d505c20e5c63680f901321c541a486d1009a4b4414d881b07e60fdc516404da6c6027420c88ad10521d1a021c0e90a0e219a011c00f01d226ac021860d22fa03d407b8bd10c56005400080cd072e1b74444889f07ce00f4026802301ae1dc4197832d016607a47fa8e010bce02aa011c3270a260304011404d8086))) (q (ReplayFast.packedGroup 5 0x1c5400b81731f9a00769b182f3019e4cac45488630037337c1028ab901422dc200bc0e9002e198a00cc049000229cc02883f719c5005e0008715000601240748507002e02fc09d80511f99005e00087151f7e015c8684015800e45ac074401381d218ac00387ed0cbe183409b401182360312007c8cf01d1001e06680e90b521b745ff800300ea0b142d18585034200041c8800f002a001c00980170742375445580eb01e20044290915310be3a6c72d8f5d1da6007c0e7401781d216a42d1800300ea2ffc1c8800f000e006c009c00303420a7433f806102a64aaa007c003072203a42d486dd17fe01d402487ed0ffa003c11980a500e229f2007c0e90b52000c0d08dd51f0203dc009400780060e4407485a90dba2ffc03a82c50b46161400383a11baa22ac07580f10b42217c74d8e5b1f2207440e780290325001e07485a90dba000c03a8bff002a0e442d181a1009208cc11c8007073e018483180f10022023401889c8800f000c11c823301d216a436e8bff072201d400a81a10092001c1ce90631c0e02340788cbb1391001e07485a3000616a436e807517fe005400381a1002e02c40a283e51976003c6658073031603c4040923900d9005e00d8002802b03a407b86591c85004e1ce839f008241ca002c0051711002e9b1841d115243bc01c800b144600ca007c60f147100360018049000227744e889c90c0608646324009a4d601ac0294005809229ac001823307ee4e8443790eb10c6229c0cb8005001a0f4c66f830726560e243f687f7162a23bc5cd8009167d003600283f7000608cc9d090eb114e065c000800d13ba2a3c8cb8bd9021a0cd455b400d80060f441c883068013102c06c400587ee000c11993a121d6229c0cb886f21de057c0d0800101d20014004800b07a21dfc61183070fda05ec0518b211ae22db452a8bd90b0a1e0c2ad8b988017042c555400987ee000c1198197000200244ee829d151d00263bf8c2302f60a74590400580064e8487588a704660f4c09b932a8007012453580e9000a26ac00185050012030c33f80bd003a078407c828701990026074800500121fb44d585b10006182c282917d0002002c8d480cd058a4d8c509822f265622a4431800f001a01149bf86011705003e0498aae801b08bc99588a721d60fdc1868c31008a05945718ab280170d440009363000a03a44d5821f00121fb499588a721d6000c07489ab000a193c044860b0a0a45f400080cd01fa09345c4400981d200144d585b10b6a000c36e80090016284c1178bff1f8d002e28280c3017a0e02004c0e90006182c28286610c5a099a002c9ab01d2000c0028345019a) (q (ReplayFast.packedGroup 4 0x182c30786090016013c07486090c1e17cc001804900024d8c0068a7314da1f04495882b207a272a006c60f26c6182430585f307ee4cac5df88a910c6006c50a400b8006012400082f3019e015c00e80110031001e074862b000e197407a800b1976141c07b8003034201d40768bff00c1002e074862b000e1974004902b0026000c00a800b047208cc006400b81ee03a428380010e2a000c024800f05e60fdc005400f9f72375c087812302323f047c984a91f41002600380e90c56003c8158008801f001c074862b23b21fca004c0e9001e200c00980070c56000c02480090a1a005c02e80150742229c5b58baf14b5005e004850d01d2003c4018013000e18ac00180490002005400b823915ce18141d08cd1114e22a44318c7b021a43cc3b98a93175e28aa00bc0030342012402780e9001e14344018a27002603a400a83a1114e001c3158049175e272a004c009002e01240018013002a065200bc0010092000c00b80e9001e200c00986fd13ba00540a08a73005e2aea00bc05d0dfa08e44ee400980060684024804f001100561c88002801303a400788030026001c31580030342012400083290a0e03dc00a90530daa0c9c0a3800908ad00566eb8fb9039202fc047400f8026001c074862b001e149c06380150be6183400180490002) (ReplayFast.packedGroup 0 0xa000c0d0804901d2004c00480070be6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38347 : (runProg 6 (evenMask 217) (s38347,get4 s38347 0) p38347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h39 h60 h72 h80 h84 h88 h96 h103 h120 h124
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u20 := (R (R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103) u124 124)
  have u32 := (R (R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103) u124 124)
  have u56 := (R (R (R (R (R Z5832 u39 39) u60 60) u103 103) u120 120) u124 124)
  have good : Claims4 f s38347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 (R u32 Z3284 32) 56),Z7522,(R u1 Z3 1)⟩,⟨Z692,(R (R Z5154 u60 60) u124 124),Z692,Z692⟩,⟨(R u29 Z1567 29),Z6072,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),Z6817,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z180 72),Z3500,Z7739,(R u72 Z180 72)⟩,⟨(R u20 Z1004 20),Z5419,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1836,Z6278,Z1836,Z1836⟩,⟨(R u49 Z2524 49),Z6994,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1304 u81 81),Z5597,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2067,Z6508,Z2067,Z2067⟩,⟨Z2768,Z7268,Z2768,Z2768⟩⟩,⟨⟨Z546,Z4981,Z546,Z546⟩,⟨(R u32 Z1414 32),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2240,Z6666,Z2240,Z2240⟩,⟨(R Z2998 u124 124),(R Z7438 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,Z7542,(R u1 Z38 1)⟩,⟨Z767,Z5182,Z767,Z767⟩,⟨(R u32 (R Z1632 u24 24) 32),Z6138,(R u32 (R Z1632 u24 24) 32),(R u32 (R Z1632 u24 24) 32)⟩,⟨(R u45 Z2385 45),Z6849,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z267,Z3591,Z7765,Z267⟩,⟨(R Z1117 u24 24),Z5466,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1858,(R Z6336 u80 80),Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z7081 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z477,Z3873,Z477,Z477⟩,⟨Z1342,(R (R Z5650 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2151,Z6544,Z2151,Z2151⟩,⟨Z2805,Z7310,Z2805,Z2805⟩⟩,⟨⟨Z565,Z5027,Z565,Z565⟩,⟨(R u29 Z1468 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2268 u60 60),Z6708,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3045,(R Z7456 u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,Z7578,(R u65 Z71 65)⟩,⟨(R Z799 u8 8),Z5234,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1762 u97 97),Z6192,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2455,Z6871,Z2455,Z2455⟩⟩,⟨⟨Z290,Z3642,Z7804,Z290⟩,⟨Z1140,(R (R Z5500 u60 60) u124 124),Z1140,Z1140⟩,⟨(R (R Z1920 u97 97) u103 103),Z6382,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),Z7174,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z4911,Z500,Z500⟩,⟨Z1358,(R (R Z5695 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2183,Z6578,Z2183,Z2183⟩,⟨(R u56 Z2852 56),Z7366,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z581,(R (R Z5054 u60 60) u124 124),Z581,Z581⟩,⟨(R u93 Z1494 93),Z5986,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2294 u124 124),Z6772,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3182,(R Z7474 u80 80),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,Z7701,(R u65 Z118 65)⟩,⟨Z979,(R (R Z5282 u60 60) u124 124),Z979,Z979⟩,⟨Z1820,Z6232,Z1820,Z1820⟩,⟨(R Z2485 u80 80),(R Z6944 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u72 Z334 72),Z3729,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u88 Z1184 88),Z5557,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1963,Z6428,Z1963,Z1963⟩,⟨Z2681,Z7206,Z2681,Z2681⟩⟩,⟨⟨Z522,Z4935,Z522,Z522⟩,⟨Z1393,(R (R Z5787 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2219,Z6628,Z2219,Z2219⟩,⟨(R Z2967 u60 60),(R Z7407 u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z606,Z5101,Z606,Z606⟩,⟨(R u29 Z1510 29),Z6018,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2319 109),Z6795,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3244,Z7494,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3313 u96 96) u124 124),Z7527,(R u1 Z12 1)⟩,⟨Z714,Z5160,Z714,Z714⟩,⟨(R u93 Z1591 93),Z6084,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),Z6834,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z194,Z3506,Z7744,Z194⟩,⟨(R u29 Z1044 29),Z5430,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R Z6294 u80 80),Z1846,Z1846⟩,⟨(R u49 Z2530 49),Z7017,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3843,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,Z5618,Z1316,Z1316⟩,⟨(R (R Z2077 u103 103) u120 120),Z6516,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2778,Z7285,Z2778,Z2778⟩⟩,⟨⟨Z551,(R (R Z4994 u39 39) u103 103),Z551,Z551⟩,⟨(R u32 Z1419 32),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2244,Z6674,Z2244,Z2244⟩,⟨Z3018,(R Z7443 u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,Z7546,(R u1 Z42 1)⟩,⟨(R Z774 u80 80),Z5192,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1735 u33 33),Z6148,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u45 Z2398 45),Z6854,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3615,Z7776,(R Z273 u8 8)⟩,⟨(R u88 Z1122 88),Z5474,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1862,(R Z6346 u80 80),Z1862,Z1862⟩,⟨(R u49 Z2577 49),Z7086,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z483,Z3877,Z483,Z483⟩,⟨Z1346,(R (R Z5669 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2159,Z6552,Z2159,Z2159⟩,⟨(R Z2835 u120 120),Z7314,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z569,(R (R Z5031 u39 39) u103 103),Z569,Z569⟩,⟨(R u29 Z1477 29),Z5956,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2273,Z6727,Z2273,Z2273⟩,⟨(R Z3049 u124 124),(R Z7460 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3386,Z7584,(R u1 Z90 1)⟩,⟨Z926,Z5249,Z926,Z926⟩,⟨(R (R Z1788 u33 33) u39 39),Z6202,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2460,Z6879,Z2460,Z2460⟩⟩,⟨⟨Z298,Z3649,Z7818,Z298⟩,⟨Z1167,(R (R Z5518 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1937,Z6400,Z1937,Z1937⟩,⟨(R u113 Z2615 113),Z7187,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z504,Z4915,Z504,Z504⟩,⟨Z1368,Z5754,Z1368,Z1368⟩,⟨Z2187,Z6588,Z2187,Z2187⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7383,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z585,Z5064,Z585,Z585⟩,⟨(R u93 Z1498 93),Z5994,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2301 45),(R Z6780 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3199,(R Z7479 u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,Z7712,(R u65 Z128 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5287 u39 39) u103 103),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1824,Z6242,Z1824,Z1824⟩,⟨(R u49 Z2492 49),Z6949,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3756,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1193,(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),Z1193,Z1193⟩,⟨Z1971,Z6436,Z1971,Z1971⟩,⟨(R u113 Z2714 113),Z7210,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z531,Z4960,Z531,Z531⟩,⟨Z1400,(R (R Z5794 u39 39) u103 103),Z1400,Z1400⟩,⟨Z2224,Z6636,Z2224,Z2224⟩,⟨Z2978,(R Z7413 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5112 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),Z6026,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z6800,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,Z7499,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7532,(R u65 Z21 65)⟩,⟨(R Z720 u80 80),(R (R Z5166 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1595 93),Z6100,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2360 109),Z6839,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3533,Z7750,(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z5441,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,(R Z6316 u80 80),Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z7049,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z463,Z3852,Z463,Z463⟩,⟨Z1327,(R (R Z5625 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z6528,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2782 u120 120),(R Z7298 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z557,Z5015,Z557,Z557⟩,⟨(R u32 (R u20 Z1430 20) 32),(R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124),(R u32 (R u20 Z1430 20) 32),(R u32 (R u20 Z1430 20) 32)⟩,⟨Z2253,Z6682,Z2253,Z2253⟩,⟨(R Z3024 u60 60),(R Z7447 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z7553,(R u65 Z63 65)⟩,⟨Z781,(R (R Z5214 u39 39) u103 103),Z781,Z781⟩,⟨Z1751,Z6158,Z1751,Z1751⟩,⟨(R u109 Z2420 109),Z6859,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z281,Z3619,Z7785,Z281⟩,⟨(R u88 Z1132 88),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1866,Z6362,Z1866,Z1866⟩,⟨(R u49 Z2587 49),Z7090,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z489,Z3881,Z489,Z489⟩,⟨Z1350,Z5678,Z1350,Z1350⟩,⟨Z2171,Z6560,Z2171,Z2171⟩,⟨(R Z2839 u103 103),Z7319,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z573,Z5036,Z573,Z573⟩,⟨(R u93 Z1486 93),Z5964,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2281,Z6751,Z2281,Z2281⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7464 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,Z7608,(R u1 Z100 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z5257,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1800,Z6210,Z1800,Z1800⟩,⟨Z2469,Z6918,Z2469,Z2469⟩⟩,⟨⟨(R Z321 u8 8),Z3677,Z7826,(R Z321 u8 8)⟩,⟨(R u88 Z1175 88),(R (R Z5529 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1947,Z6412,Z1947,Z1947⟩,⟨Z2628,(R Z7195 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z508,Z4922,Z508,Z508⟩,⟨Z1381,(R (R Z5763 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2197,Z6604,Z2197,Z2197⟩,⟨(R u113 Z2921 113),(R Z7398 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z591,Z5071,Z591,Z591⟩,⟨(R u32 (R u29 Z1502 29) 32),Z6002,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u45 Z2305 45),(R Z6785 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3207,(R Z7485 u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z141,Z3463,Z7722,Z141⟩,⟨(R Z988 u81 81),Z5292,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1828,Z6256,Z1828,Z1828⟩,⟨(R u113 Z2507 113),Z6953,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3763,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1254,Z5571,Z1254,Z1254⟩,⟨Z1975,Z6444,Z1975,Z1975⟩,⟨Z2731,Z7216,Z2731,Z2731⟩⟩,⟨⟨Z537,Z4966,Z537,Z537⟩,⟨Z1406,Z5800,Z1406,Z1406⟩,⟨Z2231,Z6648,Z2231,Z2231⟩,⟨Z2990,(R Z7417 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5126,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R Z6042 u80 80),Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z6805,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3267,Z7514,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3321,Z7536,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z729,(R (R Z5175 u60 60) u124 124),Z729,Z729⟩,⟨(R u32 (R Z1628 u24 24) 32),Z6126,(R u32 (R Z1628 u24 24) 32),(R u32 (R Z1628 u24 24) 32)⟩,⟨(R u109 Z2364 109),Z6843,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z247,Z3566,Z7757,Z247⟩,⟨Z1095,(R (R Z5451 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1854,(R Z6328 u80 80),Z1854,Z1854⟩,⟨(R u113 Z2554 113),(R Z7074 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z471,Z3857,Z471,Z471⟩,⟨Z1335,(R (R Z5631 u39 39) u103 103),Z1335,Z1335⟩,⟨(R Z2133 u97 97),Z6536,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2786 u120 120),(R Z7305 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z561,Z5022,Z561,Z561⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5850 u60 60) u124 124),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R Z2263 u60 60),Z6692,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3041,(R Z7452 u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z7558,(R u65 Z67 65)⟩,⟨(R u32 Z789 32),Z5226,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1758,Z6178,Z1758,Z1758⟩,⟨Z2440,Z6865,Z2440,Z2440⟩⟩,⟨⟨(R u72 Z286 72),Z3635,Z7797,(R u72 Z286 72)⟩,⟨(R u88 Z1136 88),Z5492,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1870,Z6371,Z1870,Z1870⟩,⟨(R u49 Z2591 49),Z7158,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,Z3885,Z496,Z496⟩,⟨Z1354,(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),Z1354,Z1354⟩,⟨Z2178,Z6570,Z2178,Z2178⟩,⟨(R u56 Z2845 56),Z7349,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z577,(R (R Z5044 u60 60) u124 124),Z577,Z577⟩,⟨(R u93 Z1490 93),(R Z5972 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2290,Z6760,Z2290,Z2290⟩,⟨Z3158,(R Z7469 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,Z7622,(R u1 Z104 1)⟩,⟨Z936,(R (R Z5274 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1815 u97 97),Z6218,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2478,(R Z6938 u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u72 Z328 72),Z3710,Z7844,(R u72 Z328 72)⟩,⟨(R u88 Z1180 88),(R (R Z5548 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1956,Z6420,Z1956,Z1956⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7201 u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z512,Z4930,Z512,Z512⟩,⟨Z1389,Z5772,Z1389,Z1389⟩,⟨Z2209,Z6612,Z2209,Z2209⟩,⟨(R u113 Z2939 113),(R Z7403 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z599,(R (R Z5094 u39 39) u103 103),Z599,Z599⟩,⟨(R u29 Z1506 29),Z6010,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),(R Z6789 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3216,Z7490,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3472,Z7734,(R u72 Z172 72)⟩,⟨(R u20 Z997 20),Z5301,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1832,Z6270,Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z6957,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3773,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1287 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2042 56),Z6498,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2748 56),Z7247,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z542,Z4972,Z542,Z542⟩,⟨Z1410,Z5806,Z1410,Z1410⟩,⟨Z2236,Z6658,Z2236,Z2236⟩,⟨(R Z2994 u124 124),(R Z7434 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5136,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z6048,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u45 Z2332 45),Z6812,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u32 Z3274 32),Z7518,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3293,Z7523,(R u1 Z4 1)⟩,⟨Z694,(R (R Z5157 u39 39) u103 103),Z694,Z694⟩,⟨(R u29 Z1568 29),Z6078,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z6829,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z182,Z3501,Z7740,Z182⟩,⟨(R u20 Z1005 20),Z5421,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1837,Z6282,Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z6995,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,(R (R Z5609 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u72 Z2069 72),Z6510,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2769,Z7274,Z2769,Z2769⟩⟩,⟨⟨Z547,(R (R Z4983 u39 39) u103 103),Z547,Z547⟩,⟨(R u20 Z1415 20),(R (R Z5821 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,⟨Z2999,(R Z7439 u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,Z7543,(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R (R Z5184 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z6140,Z1712,Z1712⟩,⟨(R u45 Z2386 45),Z6850,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3596,Z7769,(R Z268 u8 8)⟩,⟨(R Z1118 u24 24),Z5467,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1859,(R Z6338 u80 80),Z1859,Z1859⟩,⟨Z2574,Z7082,Z2574,Z2574⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨Z1343,(R (R Z5651 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2152,Z6546,Z2152,Z2152⟩,⟨Z2828,Z7311,Z2828,Z2828⟩⟩,⟨⟨Z566,Z5028,Z566,Z566⟩,⟨(R u29 Z1470 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,Z6712,Z2269,Z2269⟩,⟨(R Z3046 u124 124),(R Z7457 u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3382,Z7581,Z87⟩,⟨Z883,(R (R Z5239 u39 39) u103 103),Z883,Z883⟩,⟨(R Z1763 u97 97),Z6194,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2456,Z6873,Z2456,Z2456⟩⟩,⟨⟨Z291,Z3644,Z7806,Z291⟩,⟨Z1146,(R (R Z5506 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1924,Z6386,Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z7177,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z4912,Z501,Z501⟩,⟨Z1359,(R (R Z5705 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2184,Z6580,Z2184,Z2184⟩,⟨(R u56 Z2854 56),Z7373,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z582,(R (R Z5055 u60 60) u124 124),Z582,Z582⟩,⟨(R u93 Z1495 93),Z5988,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),Z6775,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3195,(R Z7475 u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,Z7706,(R u65 Z125 65)⟩,⟨Z980,Z5283,Z980,Z980⟩,⟨Z1821,(R Z6234 u80 80),Z1821,Z1821⟩,⟨(R Z2486 u80 80),(R Z6945 u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z352 u103 103),Z3730,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1186,Z5558,Z1186,Z1186⟩,⟨Z1966,Z6430,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z7207,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z524,Z4954,Z524,Z524⟩,⟨Z1394,(R (R Z5789 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2220,Z6630,Z2220,Z2220⟩,⟨(R Z2969 u60 60),(R Z7409 u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z607,(R (R Z5107 u39 39) u103 103),Z607,Z607⟩,⟨(R u93 Z1531 93),Z6020,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),Z6796,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3246,Z7495,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z3314 u96 96) u120 120),Z7528,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z715,(R (R Z5162 u60 60) u124 124),Z715,Z715⟩,⟨(R u93 Z1592 93),Z6088,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z6835,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3527,Z7747,(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z5434,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z6298 u80 80),Z1847,Z1847⟩,⟨(R u49 Z2531 49),Z7021,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨Z1321,Z5619,Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6518,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,Z7289,Z2779,Z2779⟩⟩,⟨⟨Z554,(R (R Z4999 u60 60) u124 124),Z554,Z554⟩,⟨(R u32 (R u20 Z1424 20) 32),(R (R Z5827 u39 39) u103 103),(R u32 (R u20 Z1424 20) 32),(R u32 (R u20 Z1424 20) 32)⟩,⟨Z2246,Z6676,Z2246,Z2246⟩,⟨(R Z3021 u60 60),(R Z7444 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,Z7548,(R u1 Z44 1)⟩,⟨Z776,Z5209,Z776,Z776⟩,⟨(R Z1736 u33 33),Z6150,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2409 109),Z6855,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3616,Z7777,(R u72 Z275 72)⟩,⟨(R u88 Z1124 88),(R (R Z5478 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1863,(R Z6348 u80 80),Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z7087,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z485,Z3878,Z485,Z485⟩,⟨Z1347,(R (R Z5672 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2164,Z6554,Z2164,Z2164⟩,⟨(R (R Z2836 u103 103) u120 120),Z7315,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z570,(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124),Z570,Z570⟩,⟨(R u29 Z1483 29),Z5958,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2275,Z6748,Z2275,Z2275⟩,⟨(R Z3050 u124 124),(R Z7461 u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3390,Z7585,(R u1 Z91 1)⟩,⟨Z927,Z5252,Z927,Z927⟩,⟨(R Z1789 u33 33),Z6204,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2461,Z6887,Z2461,Z2461⟩⟩,⟨⟨Z300,Z3651,Z7819,Z300⟩,⟨(R Z1169 u24 24),Z5519,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1940,Z6406,Z1940,Z1940⟩,⟨(R u113 Z2616 113),(R Z7188 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z505,(R (R Z4918 u60 60) u124 124),Z505,Z505⟩,⟨Z1369,(R (R Z5758 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2188,Z6592,Z2188,Z2188⟩,⟨(R u56 (R Z2866 u24 24) 56),Z7384,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨Z588,(R (R Z5065 u39 39) u103 103),Z588,Z588⟩,⟨(R u93 Z1499 93),Z5996,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),(R Z6782 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3202,(R Z7481 u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z7714,(R u65 Z129 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1825,Z6244,Z1825,Z1825⟩,⟨(R u49 Z2496 49),Z6950,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3758,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1200,(R (R Z5564 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1972,Z6438,Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z7211,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z533,(R (R Z4963 u60 60) u124 124),Z533,Z533⟩,⟨Z1401,(R (R Z5795 u39 39) u103 103),Z1401,Z1401⟩,⟨Z2225,Z6640,Z2225,Z2225⟩,⟨Z2979,(R Z7414 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z615,(R (R Z5119 u39 39) u103 103),Z615,Z615⟩,⟨(R u93 Z1535 93),Z6028,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2324 109),Z6801,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,Z7500,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z7533,(R u65 Z24 65)⟩,⟨(R Z721 u80 80),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1604 u96 96),Z6102,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2361 109),Z6840,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,Z7752,(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z5442,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,(R Z6318 u80 80),Z1851,Z1851⟩,⟨(R u113 Z2551 113),Z7054,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z465,Z3854,Z465,Z465⟩,⟨Z1329,(R (R Z5626 u39 39) u103 103),Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z6530,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2783 u120 120),(R Z7300 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z558,Z5016,Z558,Z558⟩,⟨Z1442,(R (R Z5837 u39 39) u103 103),Z1442,Z1442⟩,⟨Z2255,Z6684,Z2255,Z2255⟩,⟨Z3025,(R Z7448 u80 80),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,Z7554,(R u65 Z64 65)⟩,⟨(R u32 Z783 32),Z5216,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨Z1753,Z6168,Z1753,Z1753⟩,⟨(R u109 Z2421 109),Z6862,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3620,Z7786,Z282⟩,⟨(R u88 Z1133 88),(R (R Z5486 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1867,Z6366,Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z7091,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z491,Z3882,Z491,Z491⟩,⟨Z1351,Z5679,Z1351,Z1351⟩,⟨Z2174,Z6562,Z2174,Z2174⟩,⟨(R u56 Z2841 56),Z7325,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z574,(R (R Z5039 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1487 93),Z5966,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2283,Z6753,Z2283,Z2283⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7466 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,Z7612,(R u1 Z101 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z5268,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6212,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2472,(R Z6932 u80 80),Z2472,Z2472⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3689,Z7832,(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 Z1177 88),Z5531,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,Z6414,Z1948,Z1948⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z7196 u80 80),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z509,Z4927,Z509,Z509⟩,⟨Z1382,(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),Z1382,Z1382⟩,⟨Z2198,Z6606,Z2198,Z2198⟩,⟨(R u113 Z2927 113),(R Z7400 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z593,Z5072,Z593,Z593⟩,⟨(R u32 (R u29 Z1503 29) 32),Z6004,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u45 Z2312 45),(R Z6786 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3208,(R Z7486 u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3465,Z7725,(R u20 Z155 20)⟩,⟨(R u20 Z991 20),(R (R Z5295 u60 60) u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1829,Z6258,Z1829,Z1829⟩,⟨(R u113 Z2508 113),Z6954,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3764,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1255 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6446,Z1976,Z1976⟩,⟨Z2734,Z7241,Z2734,Z2734⟩⟩,⟨⟨Z538,Z4967,Z538,Z538⟩,⟨Z1407,Z5802,Z1407,Z1407⟩,⟨Z2232,Z6652,Z2232,Z2232⟩,⟨Z2991,(R Z7419 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5130 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z6045,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨Z2329,Z6807,Z2329,Z2329⟩,⟨(R u32 Z3268 32),Z7515,(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3323,Z7539,Z35⟩,⟨Z745,Z5176,Z745,Z745⟩,⟨(R u32 Z1629 32),Z6130,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u109 Z2365 109),Z6844,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z255,Z3572,Z7758,Z255⟩,⟨Z1101,Z5452,Z1101,Z1101⟩,⟨Z1855,(R Z6330 u80 80),Z1855,Z1855⟩,⟨(R u113 Z2555 113),(R Z7076 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨Z1336,(R (R Z5635 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2136,Z6538,Z2136,Z2136⟩,⟨Z2787,(R Z7306 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z562,Z5023,Z562,Z562⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5851 u60 60) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2264,Z6696,Z2264,Z2264⟩,⟨Z3042,(R Z7453 u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,Z7559,(R u65 Z68 65)⟩,⟨Z790,(R (R Z5227 u39 39) u103 103),Z790,Z790⟩,⟨(R Z1759 u97 97),Z6182,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2450,Z6868,Z2450,Z2450⟩⟩,⟨⟨(R u72 Z287 72),Z3637,Z7798,(R u72 Z287 72)⟩,⟨(R u88 Z1137 88),Z5493,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1905 109),Z6372,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),Z7159,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z3886,Z497,Z497⟩,⟨Z1355,(R (R Z5685 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2179,Z6572,Z2179,Z2179⟩,⟨(R u56 Z2846 56),Z7352,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z578,Z5045,Z578,Z578⟩,⟨(R u93 Z1491 93),Z5974,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2291 u124 124),Z6763,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3169,(R Z7470 u80 80),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3430,Z7625,(R u65 Z115 65)⟩,⟨(R u20 Z941 20),(R (R Z5277 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6220,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2482,(R Z6940 u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u72 Z329 72),Z3719,Z7846,(R u72 Z329 72)⟩,⟨(R u88 Z1181 88),(R (R Z5551 u39 39) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1957,Z6422,Z1957,Z1957⟩,⟨(R (R Z2678 u84 84) u124 124),Z7202,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z516,Z4931,Z516,Z516⟩,⟨Z1390,(R (R Z5776 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2212,Z6616,Z2212,Z2212⟩,⟨Z2942,(R Z7404 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z600,Z5096,Z600,Z600⟩,⟨(R u29 Z1507 29),Z6012,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),(R Z6791 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3234,Z7491,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3489,Z7735,(R u72 Z174 72)⟩,⟨(R u20 Z998 20),(R (R Z5304 u60 60) u124 124),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1833,Z6272,Z1833,Z1833⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6958,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z406,Z3774,Z406,Z406⟩,⟨(R u93 Z1292 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2044 56),Z6500,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2749 56),Z7251,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z543,(R (R Z4976 u60 60) u124 124),Z543,Z543⟩,⟨Z1411,(R (R Z5808 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2237,Z6660,Z2237,Z2237⟩,⟨(R Z2995 u124 124),(R Z7435 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5137,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z6050,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),Z6813,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u56 Z3278 56),Z7519,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3311 u120 120) u124 124),Z7524,(R u1 Z5 1)⟩,⟨Z695,Z5158,Z695,Z695⟩,⟨(R u29 Z1569 29),Z6080,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2338 45),Z6832,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u72 Z185 72),Z3503,Z7741,(R u72 Z185 72)⟩,⟨(R u20 Z1009 20),(R (R Z5423 u39 39) u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1838,Z6286,Z1838,Z1838⟩,⟨(R u49 Z2527 49),Z7009,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1309,Z5611,Z1309,Z1309⟩,⟨(R u72 Z2071 72),Z6512,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2770,Z7277,Z2770,Z2770⟩⟩,⟨⟨Z548,(R (R Z4988 u60 60) u124 124),Z548,Z548⟩,⟨Z1416,(R (R Z5822 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2242,Z6670,Z2242,Z2242⟩,⟨Z3011,(R Z7440 u80 80),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3331,Z7544,(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R (R Z5190 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1723,Z6142,Z1723,Z1723⟩,⟨(R u45 Z2394 45),Z6851,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3613,Z7770,(R Z269 u8 8)⟩,⟨(R Z1119 u24 24),(R (R Z5470 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,(R Z6342 u80 80),Z1860,Z1860⟩,⟨Z2575,Z7084,Z2575,Z2575⟩⟩,⟨⟨Z481,Z3875,Z481,Z481⟩,⟨Z1344,(R (R Z5664 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2156,Z6548,Z2156,Z2156⟩,⟨Z2831,Z7312,Z2831,Z2831⟩⟩,⟨⟨Z567,(R (R Z5029 u39 39) u103 103),Z567,Z567⟩,⟨(R u29 Z1473 29),(R (R Z5872 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2270,(R Z6716 u80 80),Z2270,Z2270⟩,⟨(R Z3047 u124 124),(R Z7458 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z7582,Z88⟩,⟨(R u20 Z894 20),(R (R Z5244 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨Z2458,Z6876,Z2458,Z2458⟩⟩,⟨⟨Z292,Z3645,Z7807,Z292⟩,⟨Z1148,(R (R Z5507 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1925,Z6394,Z1925,Z1925⟩,⟨(R u113 Z2613 113),Z7181,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,(R (R Z4913 u39 39) u103 103),Z502,Z502⟩,⟨Z1360,(R (R Z5706 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2185,Z6582,Z2185,Z2185⟩,⟨(R u56 Z2857 56),Z7377,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z583,Z5056,Z583,Z583⟩,⟨(R u93 Z1496 93),Z5990,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6778,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3197,(R Z7477 u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,Z7708,(R u65 Z126 65)⟩,⟨Z981,(R (R Z5285 u39 39) u103 103),Z981,Z981⟩,⟨Z1822,Z6238,Z1822,Z1822⟩,⟨(R Z2487 u80 80),Z6946,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u72 Z380 72),Z3732,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1187,(R (R Z5560 u39 39) u103 103),Z1187,Z1187⟩,⟨Z1967,Z6432,Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z7208,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z525,Z4957,Z525,Z525⟩,⟨Z1395,(R (R Z5790 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2222,Z6632,Z2222,Z2222⟩,⟨(R Z2970 u60 60),(R Z7410 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z611,Z5108,Z611,Z611⟩,⟨(R u93 Z1532 93),Z6022,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),Z6798,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,Z7496,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3315 u96 96) u120 120) u124 124),Z7529,(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z5163,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),Z6090,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2358 109),Z6836,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3528,Z7748,(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z6306 u80 80),Z1848,Z1848⟩,⟨(R u49 Z2532 49),Z7029,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨Z1322,(R (R Z5622 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z6520,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2780,(R Z7293 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z555,(R (R Z5013 u39 39) u103 103),Z555,Z555⟩,⟨(R u32 Z1425 32),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2247,Z6678,Z2247,Z2247⟩,⟨(R Z3022 u60 60),(R Z7445 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,Z7550,(R u1 Z45 1)⟩,⟨Z778,Z5210,Z778,Z778⟩,⟨Z1749,Z6154,Z1749,Z1749⟩,⟨(R u109 Z2411 109),Z6856,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3617,Z7782,(R u72 Z276 72)⟩,⟨(R u88 Z1125 88),(R (R Z5481 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1864,Z6350,Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z7088,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z486,Z3879,Z486,Z486⟩,⟨Z1348,Z5674,Z1348,Z1348⟩,⟨Z2165,Z6556,Z2165,Z2165⟩,⟨(R (R Z2837 u103 103) u120 120),Z7316,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z571,(R (R Z5034 u39 39) u103 103),Z571,Z571⟩,⟨(R u93 Z1484 93),Z5960,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2277,(R Z6749 u80 80),Z2277,Z2277⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7462 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,Z7587,(R u1 Z92 1)⟩,⟨Z929,(R (R Z5255 u60 60) u124 124),Z929,Z929⟩,⟨(R (R Z1791 u33 33) u39 39),Z6206,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2466,Z6903,Z2466,Z2466⟩⟩,⟨⟨Z314,Z3672,Z7821,Z314⟩,⟨(R Z1170 u24 24),(R (R Z5524 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1943,Z6408,Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z7191 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z506,Z4919,Z506,Z506⟩,⟨Z1370,Z5760,Z1370,Z1370⟩,⟨Z2189,Z6596,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z7390,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z589,Z5066,Z589,Z589⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨(R u45 Z2303 45),(R Z6783 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3205,(R Z7482 u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z7718,(R u65 Z130 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5290 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1826,Z6250,Z1826,Z1826⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6951,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3759,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5565 u39 39) u103 103),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1973,Z6440,Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z7213,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z534,Z4964,Z534,Z534⟩,⟨Z1403,Z5797,Z1403,Z1403⟩,⟨Z2229,Z6642,Z2229,Z2229⟩,⟨Z2982,(R Z7415 u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z616 u80 80),Z5121,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1536 93),Z6034,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2325 109),Z6802,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3264,Z7512,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,Z7534,(R u65 Z25 65)⟩,⟨Z722,(R (R Z5170 u39 39) u103 103),Z722,Z722⟩,⟨(R u32 Z1625 32),Z6106,(R u32 Z1625 32),(R u32 Z1625 32)⟩,⟨(R u109 Z2362 109),Z6841,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3540,Z7754,(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1852,(R Z6322 u80 80),Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z7068 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z466,Z3855,Z466,Z466⟩,⟨Z1330,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6532,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2784 u120 120),(R Z7301 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z559,(R (R Z5018 u60 60) u124 124),Z559,Z559⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z5840 u60 60) u124 124),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2257,Z6686,Z2257,Z2257⟩,⟨Z3037,(R Z7449 u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3355,Z7555,(R u65 Z65 65)⟩,⟨Z784,(R (R Z5219 u60 60) u124 124),Z784,Z784⟩,⟨Z1755,Z6170,Z1755,Z1755⟩,⟨(R u109 Z2424 109),Z6863,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3632,Z7789,(R u72 Z284 72)⟩,⟨(R u88 Z1134 88),(R (R Z5487 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1868,Z6368,Z1868,Z1868⟩,⟨(R u49 Z2589 49),Z7093,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z492,Z3883,Z492,Z492⟩,⟨Z1352,(R (R Z5680 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2176,Z6564,Z2176,Z2176⟩,⟨(R u56 Z2842 56),Z7328,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z575,Z5041,Z575,Z575⟩,⟨(R u93 Z1488 93),Z5968,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2286,Z6757,Z2286,Z2286⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7467 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3422,Z7618,(R u1 Z102 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5269 u39 39) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6214,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2473,(R Z6936 u80 80),Z2473,Z2473⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3691,Z7835,(R (R Z323 u8 8) u39 39)⟩,⟨(R u88 Z1178 88),Z5542,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1950,Z6416,Z1950,Z1950⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7198 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z510,Z4928,Z510,Z510⟩,⟨Z1383,(R (R Z5767 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2199,Z6608,Z2199,Z2199⟩,⟨(R u113 Z2933 113),(R Z7401 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z594,Z5090,Z594,Z594⟩,⟨(R u32 (R u29 Z1504 29) 32),Z6006,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u109 Z2313 109),(R Z6787 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,(R Z7487 u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3469,Z7731,(R u20 Z161 20)⟩,⟨(R u20 Z992 20),Z5296,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1830,Z6264,Z1830,Z1830⟩,⟨(R u113 Z2511 113),Z6955,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3765,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1281 93),Z5576,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z6448,Z2030,Z2030⟩,⟨(R u56 Z2737 56),Z7242,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z539,Z4969,Z539,Z539⟩,⟨Z1408,(R (R Z5804 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2233,Z6654,Z2233,Z2233⟩,⟨Z2992,(R Z7421 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5132,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z6046,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u45 Z2330 45),Z6808,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u56 Z3272 56),Z7516,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3325,Z7540,(R u1 Z36 1)⟩,⟨Z747,(R (R Z5180 u60 60) u124 124),Z747,Z747⟩,⟨(R u32 (R Z1630 u24 24) 32),Z6132,(R u32 (R Z1630 u24 24) 32),(R u32 (R Z1630 u24 24) 32)⟩,⟨Z2382,Z6847,Z2382,Z2382⟩⟩,⟨⟨Z264,Z3575,Z7761,Z264⟩,⟨Z1114,Z5453,Z1114,Z1114⟩,⟨Z1856,(R Z6332 u80 80),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z7078 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z475,Z3866,Z475,Z475⟩,⟨Z1337,(R (R Z5640 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2138,Z6540,Z2138,Z2138⟩,⟨(R u56 Z2796 56),Z7307,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z563,Z5024,Z563,Z563⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R Z5860 u60 60) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R Z2266 u60 60),Z6700,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3043,(R Z7454 u80 80),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,Z7562,(R u65 Z69 65)⟩,⟨(R u32 Z793 32),(R (R Z5232 u60 60) u124 124),(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R Z1760 u97 97),Z6184,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2453,Z6869,Z2453,Z2453⟩⟩,⟨⟨(R u72 Z288 72),Z3639,Z7799,(R u72 Z288 72)⟩,⟨Z1138,(R (R Z5496 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z6374,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),Z7165,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z498,Z4904,Z498,Z498⟩,⟨Z1356,(R (R Z5686 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2180,Z6574,Z2180,Z2180⟩,⟨(R u56 Z2848 56),Z7358,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z579,Z5046,Z579,Z579⟩,⟨(R u93 Z1492 93),Z5978,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2292 u124 124),(R Z6764 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3180,(R Z7472 u80 80),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,Z7629,(R u65 Z116 65)⟩,⟨(R u20 Z944 20),Z5279,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1818,Z6222,Z1818,Z1818⟩,⟨(R Z2483 u80 80),(R Z6941 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z331 72),Z3725,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 Z1182 88),Z5553,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1960,Z6424,Z1960,Z1960⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7204,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z518,Z4932,Z518,Z518⟩,⟨Z1391,(R (R Z5780 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2217,Z6620,Z2217,Z2217⟩,⟨Z2946,(R Z7405 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z601,(R (R Z5099 u60 60) u124 124),Z601,Z601⟩,⟨(R u29 Z1508 29),Z6014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),(R Z6792 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3235,Z7492,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z176,Z3495,Z7736,Z176⟩,⟨(R u20 Z999 20),(R (R Z5310 u60 60) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1834,Z6274,Z1834,Z1834⟩,⟨Z2522,Z6986,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2047 56),Z6504,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2750 56),Z7253,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z544,Z4977,Z544,Z544⟩,⟨Z1412,(R (R Z5814 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2238,Z6662,Z2238,Z2238⟩,⟨(R Z2996 u124 124),(R Z7436 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z671,(R (R Z5149 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1565 29),Z6062,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),Z6814,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u56 (R u32 Z3279 32) 56),Z7520,(R u56 (R u32 Z3279 32) 56),(R u56 (R u32 Z3279 32) 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3312 u96 96) u120 120) u124 124),Z7525,(R u1 Z9 1)⟩,⟨Z696,Z5159,Z696,Z696⟩,⟨(R u93 Z1590 93),Z6082,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2339 45),Z6833,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3505,Z7742,(R Z191 u84 84)⟩,⟨Z1042,(R (R Z5428 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1845,Z6292,Z1845,Z1845⟩,⟨(R u49 Z2528 49),Z7010,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1311,(R (R Z5617 u39 39) u103 103),Z1311,Z1311⟩,⟨(R u72 Z2074 72),Z6514,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2777,Z7279,Z2777,Z2777⟩⟩,⟨⟨Z550,Z4992,Z550,Z550⟩,⟨(R u32 (R u20 Z1418 20) 32),(R (R Z5823 u39 39) u103 103),(R u32 (R u20 Z1418 20) 32),(R u32 (R u20 Z1418 20) 32)⟩,⟨Z2243,Z6672,Z2243,Z2243⟩,⟨Z3012,(R Z7442 u80 80),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3333,Z7545,(R u1 Z41 1)⟩,⟨(R Z773 u80 80),(R (R Z5191 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1734 u33 33),Z6146,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u45 Z2395 45),Z6852,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3614,Z7772,(R Z270 u8 8)⟩,⟨(R Z1121 u24 24),Z5472,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1861,(R Z6344 u80 80),Z1861,Z1861⟩,⟨(R u49 Z2576 49),Z7085,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z482,Z3876,Z482,Z482⟩,⟨Z1345,Z5666,Z1345,Z1345⟩,⟨Z2158,Z6550,Z2158,Z2158⟩,⟨(R (R Z2834 u103 103) u120 120),Z7313,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z568,(R (R Z5030 u39 39) u103 103),Z568,Z568⟩,⟨(R u29 Z1474 29),Z5954,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2272,Z6725,Z2272,Z2272⟩,⟨(R Z3048 u124 124),(R Z7459 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,Z7583,(R u1 Z89 1)⟩,⟨(R Z908 u17 17),Z5248,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6200,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2459,Z6877,Z2459,Z2459⟩⟩,⟨⟨Z293,Z3647,Z7810,Z293⟩,⟨Z1165,Z5509,Z1165,Z1165⟩,⟨Z1936,Z6398,Z1936,Z1936⟩,⟨(R u113 Z2614 113),Z7184,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z503,Z4914,Z503,Z503⟩,⟨Z1362,(R (R Z5753 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2186,Z6584,Z2186,Z2186⟩,⟨(R u56 (R Z2862 u24 24) 56),Z7379,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨Z584,Z5059,Z584,Z584⟩,⟨(R u93 Z1497 93),Z5992,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2300 45),(R Z6779 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3198,(R Z7478 u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,Z7711,(R u65 Z127 65)⟩,⟨Z982,(R (R Z5286 u39 39) u103 103),Z982,Z982⟩,⟨Z1823,Z6240,Z1823,Z1823⟩,⟨(R u49 Z2490 49),Z6948,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3733,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1190,(R (R Z5561 u39 39) u103 103),Z1190,Z1190⟩,⟨Z1969,Z6434,Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z7209,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z530,(R (R Z4958 u39 39) u103 103),Z530,Z530⟩,⟨Z1396,(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),Z1396,Z1396⟩,⟨Z2223,Z6634,Z2223,Z2223⟩,⟨(R Z2972 u60 60),(R Z7412 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),Z5109,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1533 93),Z6024,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z6799,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,Z7498,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3316 u96 96) u120 120) u124 124),Z7531,(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R (R Z5165 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1594 93),Z6094,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2359 109),Z6838,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3531,Z7749,(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,(R Z6310 u80 80),Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z7039,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z460,Z3850,Z460,Z460⟩,⟨Z1323,Z5623,Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z6524,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2781 u120 120),(R Z7296 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z556,Z5014,Z556,Z556⟩,⟨(R u20 Z1427 20),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2249,Z6680,Z2249,Z2249⟩,⟨(R Z3023 u60 60),(R Z7446 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7552,(R u65 Z62 65)⟩,⟨(R u32 Z780 32),Z5213,(R u32 Z780 32),(R u32 Z780 32)⟩,⟨Z1750,Z6156,Z1750,Z1750⟩,⟨(R u109 Z2412 109),Z6857,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3618,Z7783,(R u72 Z277 72)⟩,⟨Z1128,(R (R Z5482 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1865,Z6358,Z1865,Z1865⟩,⟨(R u49 Z2586 49),Z7089,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z488,Z3880,Z488,Z488⟩,⟨Z1349,(R (R Z5677 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2170,Z6558,Z2170,Z2170⟩,⟨(R (R Z2838 u103 103) u120 120),Z7318,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z572,(R (R Z5035 u39 39) u103 103),Z572,Z572⟩,⟨(R u93 Z1485 93),Z5962,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z6750,Z2279,Z2279⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7463 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3413,Z7593,(R u1 Z99 1)⟩,⟨(R (R Z930 u81 81) u84 84),Z5256,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1799,Z6208,Z1799,Z1799⟩,⟨Z2467,Z6913,Z2467,Z2467⟩⟩,⟨⟨Z317,Z3675,Z7825,Z317⟩,⟨(R Z1172 u24 24),Z5526,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1945,Z6410,Z1945,Z1945⟩,⟨Z2626,(R Z7193 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z507,Z4920,Z507,Z507⟩,⟨Z1380,(R (R Z5762 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2196,Z6600,Z2196,Z2196⟩,⟨(R u49 Z2908 49),Z7394,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z590,(R (R Z5070 u60 60) u124 124),Z590,Z590⟩,⟨(R u32 (R u29 Z1501 29) 32),Z6000,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u45 Z2304 45),(R Z6784 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3206,(R Z7484 u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z139,Z3462,Z7719,Z139⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5291 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1827,Z6254,Z1827,Z1827⟩,⟨(R u113 Z2506 113),Z6952,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3762,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R Z5569 u60 60) u124 124),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120)⟩,⟨Z1974,Z6442,Z1974,Z1974⟩,⟨(R u113 Z2726 113),Z7214,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z536,Z4965,Z536,Z536⟩,⟨Z1404,(R (R Z5799 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2230,Z6644,Z2230,Z2230⟩,⟨Z2989,(R Z7416 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5124 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1552 u96 96),Z6036,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2326 109),Z6803,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u56 Z3266 56),Z7513,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,Z7535,(R u65 Z28 65)⟩,⟨Z724,(R (R Z5171 u39 39) u103 103),Z724,Z724⟩,⟨(R u32 (R Z1627 u24 24) 32),Z6114,(R u32 (R Z1627 u24 24) 32),(R u32 (R Z1627 u24 24) 32)⟩,⟨(R u109 Z2363 109),Z6842,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z244,Z3564,Z7755,Z244⟩,⟨(R Z1091 u81 81),Z5448,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1853,(R Z6326 u80 80),Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R Z7073 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z470,Z3856,Z470,Z470⟩,⟨Z1333,(R (R Z5630 u39 39) u103 103),Z1333,Z1333⟩,⟨(R u109 Z2128 109),Z6534,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2785,(R Z7303 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z560,(R (R Z5021 u39 39) u103 103),Z560,Z560⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5842,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2260,Z6688,Z2260,Z2260⟩,⟨Z3038,(R Z7451 u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z7556,(R u65 Z66 65)⟩,⟨(R u32 Z787 32),Z5220,(R u32 Z787 32),(R u32 Z787 32)⟩,⟨Z1756,(R Z6174 u80 80),Z1756,Z1756⟩,⟨Z2435,Z6864,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z285 72),Z3633,Z7790,(R u72 Z285 72)⟩,⟨(R u88 Z1135 88),(R (R Z5491 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1869,Z6370,Z1869,Z1869⟩,⟨(R u49 Z2590 49),Z7124,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z495,Z3884,Z495,Z495⟩,⟨Z1353,(R (R Z5681 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2177,Z6568,Z2177,Z2177⟩,⟨(R u56 Z2843 56),Z7347,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z576,Z5042,Z576,Z576⟩,⟨(R u93 Z1489 93),(R Z5970 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2289 u124 124),Z6758,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7468 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3424,Z7620,(R u1 Z103 1)⟩,⟨(R Z934 u81 81),Z5271,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6216,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2475,(R Z6937 u80 80),Z2475,Z2475⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3696,Z7838,(R (R Z325 u8 8) u39 39)⟩,⟨(R u88 Z1179 88),(R (R Z5543 u39 39) u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1951,Z6418,Z1951,Z1951⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7200 u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z511,(R (R Z4929 u39 39) u103 103),Z511,Z511⟩,⟨Z1388,(R (R Z5771 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2206,Z6610,Z2206,Z2206⟩,⟨(R u113 Z2934 113),(R Z7402 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z595,Z5093,Z595,Z595⟩,⟨(R u29 Z1505 29),Z6008,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),(R Z6788 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z7488 u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3471,Z7733,(R Z163 u8 8)⟩,⟨(R u20 Z993 20),(R (R Z5300 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1831,Z6266,Z1831,Z1831⟩,⟨(R u113 Z2512 113),Z6956,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3767,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1286 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6494,Z2041,Z2041⟩,⟨Z2742,Z7244,Z2742,Z2742⟩⟩,⟨⟨Z541,(R (R Z4971 u39 39) u103 103),Z541,Z541⟩,⟨Z1409,Z5805,Z1409,Z1409⟩,⟨Z2235,Z6656,Z2235,Z2235⟩,⟨(R Z2993 u124 124),(R Z7422 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5135 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u32 (R u29 Z1556 29) 32),Z6047,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u45 Z2331 45),Z6811,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u56 (R u32 Z3273 32) 56),Z7517,(R u56 (R u32 Z3273 32) 56),(R u56 (R u32 Z3273 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3326,Z7541,(R u1 Z37 1)⟩,⟨Z748,Z5181,Z748,Z748⟩,⟨(R u32 (R Z1631 u24 24) 32),Z6134,(R u32 (R Z1631 u24 24) 32),(R u32 (R Z1631 u24 24) 32)⟩,⟨(R u45 Z2383 45),Z6848,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z265,Z3589,Z7762,Z265⟩,⟨(R Z1116 u24 24),Z5464,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1857,(R Z6334 u80 80),Z1857,Z1857⟩,⟨(R u113 Z2557 113),(R Z7080 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z476,Z3868,Z476,Z476⟩,⟨Z1341,Z5642,Z1341,Z1341⟩,⟨Z2150,Z6542,Z2150,Z2150⟩,⟨Z2802,Z7309,Z2802,Z2802⟩⟩,⟨⟨Z564,(R (R Z5026 u60 60) u124 124),Z564,Z564⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z5861 u60 60) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R Z2267 u60 60),Z6704,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3044,(R Z7455 u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3376,Z7563,(R u65 Z70 65)⟩,⟨(R u32 Z796 32),Z5233,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R Z1761 u97 97),Z6190,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2454,Z6870,Z2454,Z2454⟩⟩,⟨⟨(R u72 Z289 72),Z3641,Z7803,(R u72 Z289 72)⟩,⟨Z1139,Z5497,Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z6378,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2604 113),(R Z7173 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z4906,Z499,Z499⟩,⟨Z1357,(R (R Z5690 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2182,Z6576,Z2182,Z2182⟩,⟨(R u56 Z2851 56),Z7360,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z580,(R (R Z5048 u60 60) u124 124),Z580,Z580⟩,⟨(R u93 Z1493 93),Z5980,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2293 u124 124),Z6768,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3181,(R Z7473 u80 80),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,Z7693,(R u65 Z117 65)⟩,⟨(R Z962 u17 17),Z5280,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1819,Z6226,Z1819,Z1819⟩,⟨(R Z2484 u80 80),(R Z6942 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u72 Z332 72),Z3726,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u88 Z1183 88),(R (R Z5556 u60 60) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1962,Z6426,Z1962,Z1962⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7205,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z519,(R (R Z4934 u60 60) u124 124),Z519,Z519⟩,⟨Z1392,(R (R Z5786 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2218,Z6624,Z2218,Z2218⟩,⟨Z2965,(R Z7406 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z605,Z5100,Z605,Z605⟩,⟨(R u29 Z1509 29),Z6016,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z6793,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,Z7493,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3498,Z7737,(R u72 Z178 72)⟩,⟨(R u20 Z1003 20),(R (R Z5311 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1835,Z6276,Z1835,Z1835⟩,⟨(R u49 Z2523 49),Z6988,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1299 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6506,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2754,Z7261,Z2754,Z2754⟩⟩,⟨⟨Z545,Z4978,Z545,Z545⟩,⟨Z1413,(R (R Z5815 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2239,Z6664,Z2239,Z2239⟩,⟨Z2997,(R Z7437 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z682,Z5152,Z682,Z682⟩,⟨(R u29 Z1566 29),Z6070,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2335 45),Z6815,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u32 Z3280 32),Z7521,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38347 ok38347)
