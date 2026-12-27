import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34609 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 95662746484766) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 891797947497889800) (lf 57729796874311) (lf 57729796874311)) (lf 7449927751)) (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 1144006672785195048) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 1130512369127571492) (lf 44535523106831) (lf 44535523106831)) (lf 132507057627309)) (node (node (lf 10182836931262867980292) (lf 92369916117032) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633258007) (lf 11677581358) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 1062968269717995608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9224480056519836713138)) (node (node (lf 1351843) (lf 1144031966183538774) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 8855355999663247949896) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 882795692287361060) (lf 6510338135) (lf 6510338135)) (lf 8523751521))) (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 3020251147) (lf 14362001438) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 882790748511567884) (lf 128106595147973) (lf 128106595147973)) (lf 1908841)) (node (node (lf 1646729) (lf 3309933) (lf 1646729) (lf 1646729)) (node (lf 11216124835161333678124) (lf 98967589650476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192781) (lf 972868789379727398) (lf 62128917192781) (lf 62128917192781)) (lf 69826438094895)) (node (node (lf 10256632915856606773254) (lf 13087637548) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 112162266251316) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 639585917098639368) (lf 1777753) (lf 1777753)) (lf 69826975260727)) (node (node (lf 99517413499013) (lf 245788) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 1080976068271931468) (lf 4362543153) (lf 4362543153)) (node (lf 876647) (lf 972878680487821360) (lf 876647) (lf 876647)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 783718698434543656) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 891797947900542990) (lf 5302214667) (lf 5302214667)) (lf 1080992019110461608)) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 8855355984270085161004) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 135250333057072) (lf 64327403610181) (lf 64327403610181)) (lf 1144046262788341934)) (node (node (lf 1777815) (lf 12214362166) (lf 1777815) (lf 1777815)) (node (lf 101717107974313) (lf 12214452278) (lf 101717107974313) (lf 101717107974313)) (node (lf 761931) (lf 7969885227341442498568) (lf 761931) (lf 761931)) (lf 1144050111280234678)) (node (node (lf 100616656707719) (lf 12214255644) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 17046683726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 8560181070686570725444) (lf 1925315) (lf 1925315)) (lf 3162391))) (node (node (node (lf 2617368583) (lf 3539285) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 92364211748904) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 1071941933398343700) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129722466349)) (node (node (lf 11745222795) (lf 13086867486) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 7896026214343152943150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 1098986071620747332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7584161841)) (node (node (lf 253979) (lf 1080976073842098252) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 117653516173376) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 9076861011850404134926) (lf 1663131) (lf 1663131)) (lf 139104664527037)) (node (node (lf 57727649128487) (lf 139646433083420) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217785703672605851654) (lf 85221278965768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 9076870070726705397868) (lf 15906709733) (lf 15906709733)) (lf 3227941)))) (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 128104447402121) (lf 100062001020958) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 1044920334828765192) (lf 57729259986953) (lf 57729259986953)) (lf 6912794663)) (node (node (lf 9740205152082650513412) (lf 3309923) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260750) (lf 131952670539816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 52232104501263) (lf 137999715794980) (lf 52232104501263) (lf 52232104501263)) (lf 139104127393965)) (node (node (lf 12147925125) (lf 878297596391964716) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407855654) (lf 117659421818926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1062977065811017832) (lf 119311441649815) (lf 119311441649815)) (lf 13724936101522781798452)) (node (node (lf 1351717) (lf 1597536) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 117661166649416) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 1062939679261327396) (lf 6376054863) (lf 6376054863)) (lf 8389533761))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 16912449566) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 1044920335097200652) (lf 128106595147913) (lf 128106595147913)) (lf 108807456308923179341512744)) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 963864884029161516) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078755400) (lf 1098969578946330662) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 110621361578709332299202606)) (node (node (lf 12282159251) (lf 918841538044854318) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 117659824472116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 747672308155727880) (lf 53332287332425) (lf 53332287332425)) (lf 13798732086116386390102)) (node (node (lf 8412490009117514285188) (lf 11274616860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 138552156323916) (lf 614467) (lf 614467)) (node (lf 942187) (lf 107757508788272) (lf 942187) (lf 942187)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 7895990182247599030312) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1071941932995690510) (lf 1679437) (lf 1679437)) (lf 1080992018976014504)) (node (node (lf 11610988677) (lf 3408255) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 11543363628) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 972878684984377400) (lf 64327672045589) (lf 64327672045589)) (lf 62129856946225)) (node (node (lf 1220745) (lf 548928) (lf 1220745) (lf 1220745)) (node (lf 101717040857256) (lf 1144014369366736950) (lf 101717040857256) (lf 101717040857256)) (node (lf 1007691) (lf 8560262102494514708488) (lf 1007691) (lf 1007691)) (lf 1040507)) (node (node (lf 6715398561535624495238) (lf 131948912050204) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 138552693194836) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 1044943972181082182) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440925))) (node (node (node (lf 4765048839) (lf 3178841) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 1144006672785080360) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 882790749182656534) (lf 121509793800333) (lf 121509793800333)) (lf 110016824881924623227781164)) (node (node (lf 1171597) (lf 1597470) (lf 1171597) (lf 1171597)) (node (lf 9002857884217955877012) (lf 11677466670) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1044943975603830854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507124990184)) (node (node (lf 10478164980977407000588) (lf 1144026466477916236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 14227767360) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 9076861016248450646038) (lf 8389402717) (lf 8389402717)) (lf 1139548160517701820)) (node (node (lf 31339370061861) (lf 786460) (lf 31339370061861) (lf 31339370061861)) (node (lf 118210990497927) (lf 127553751703656) (lf 118210990497927) (lf 118210990497927)) (lf 16443613413) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 524318) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 1107970729612066824) (lf 57730333745221) (lf 57730333745221)) (lf 15638257863)) (node (node (lf 11342520455) (lf 3228009) (lf 11342520455) (lf 11342520455)) (node (lf 35737416622125) (lf 7379481350381815316524) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 1071946881670430756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9298240007368015970476)) (node (node (lf 954862087049461892) (lf 900827139401121836) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 139649654702126) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 1071986464089030764) (lf 122609976533143) (lf 122609976533143)) (lf 139104664461493)) (node (node (lf 88255274414891845003001860) (lf 16912769148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 131954818023496) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 8781695104366632828964) (lf 17114587351) (lf 17114587351)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 15771984011) (lf 774711499179786280) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906121) (lf 1107970729880502284) (lf 128107668906121) (lf 128107668906121)) (lf 132506789404873)) (node (node (lf 7453250302387237781643) (lf 3211639) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1144008871808335916) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 108862053597232) (lf 14295916691) (lf 14295916691)) (lf 132507192058031)) (node (node (lf 14429905047) (lf 95668451147822) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558581) (lf 139650057355316) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346960968) (lf 891787497708060680) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 113039213249465437307715638)) (node (node (lf 30239724216359) (lf 94564442800156) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 14362001486) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 118753162035248) (lf 1990885) (lf 1990885)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 6715425583125804515368) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 747682760227078164) (lf 59928820162629) (lf 59928820162629)) (lf 109412288176133265261412394)) (node (node (lf 918828891447050372) (lf 92369915805724) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 1098979474550980664) (lf 134704470319301) (lf 134704470319301)) (lf 7584211025)) (node (node (lf 14564139157) (lf 109962102161480) (lf 14564139157) (lf 14564139157)) (node (lf 1564861) (lf 109956397858880) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1107962482066587660) (lf 1810635) (lf 1810635)) (lf 2089211)) (node (node (lf 8486322024707295297670) (lf 918844280247222300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 138552827412566) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1062968266563715152) (lf 7047258181) (lf 7047258181)) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 34637770711055) (lf 8855337967672552390696) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062962225558880396) (lf 1062934734277804054) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104127639757)) (node (node (lf 1204243) (lf 783718705078321192) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 918829986730311726) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254343) (lf 1107994370387132486) (lf 65426915254343) (lf 65426915254343)) (lf 16175186152)) (node (node (lf 10551816850382935736334) (lf 639043) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 1135024762163740736) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 7969741127546529169444) (lf 6241820701) (lf 6241820701)) (lf 115457101795695841518534718)) (node (node (lf 57728185999397) (lf 783718697226534942) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 698136016694919176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443547813) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 13690830878) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852041) (lf 738675560435449868) (lf 48933703852041) (lf 48933703852041)) (lf 16040911015)) (node (node (lf 11342520453) (lf 3539307) (lf 11342520453) (lf 11342520453)) (node (lf 62126769446957) (lf 95669054717996) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 828753601303609382) (lf 62127843434573) (lf 62127843434573)) (lf 69826572574823)) (node (node (lf 47832446984211) (lf 94568939372588) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 12080119860) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1108015258960576620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1135041812513849524)) (node (node (lf 125905692598437) (lf 17046683715) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 13690847308) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 972868784883105830) (lf 876645) (lf 876645)) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 7822194198753371848744) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 747682759824424974) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789388457)) (node (node (lf 24740957888517) (lf 3449251) (lf 24740957888517) (lf 24740957888517)) (node (lf 1482805) (lf 918828887218683948) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 127553751547952) (lf 48933972369477) (lf 48933972369477)) (lf 1144046262788374758)) (node (node (lf 12416376981) (lf 13087653934) (lf 12416376981) (lf 12416376981)) (node (lf 11511056563710617616424) (lf 12214337590) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14564368585) (lf 7305793433487435923464) (lf 14564368585) (lf 14564368585)) (lf 140204310323383)) (node (node (lf 88859811120685952352403462) (lf 95662746484764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 139646433230926) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1062977062656868400) (lf 1990887) (lf 1990887)) (lf 3162383))) (node (node (node (lf 1543577607) (lf 3178833) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 7379517376979811090472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 891797948303196180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943787)) (node (node (lf 43433863667727) (lf 1335324) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973625493) (lf 139649520484396) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 972885282054144068) (lf 134704738771093) (lf 134704738771093)) (lf 7584194641)) (node (node (lf 14564139145) (lf 13422362691) (lf 14564139145) (lf 14564139145)) (node (lf 1564851) (lf 963882476215304256) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 738668409583337486) (lf 1827019) (lf 1827019)) (lf 8389566573)) (node (node (lf 22542605918217) (lf 112156629106716) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 17046683744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 1108015258624950352) (lf 7315693605) (lf 7315693605)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3539291) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 112161460944936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139655) (lf 90170355744804) (lf 44535523139655) (lf 44535523139655)) (lf 132507057823949)) (node (node (lf 7748434236364146507923) (lf 900812295390167080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 112161863598126) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 130852286480464) (lf 52232641372183) (lf 52232641372183)) (lf 7986896947)) (node (node (lf 303139) (lf 14228676692) (lf 303139) (lf 303139)) (node (lf 8389107757) (lf 16912449600) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 972867685371478052) (lf 14832804045) (lf 14832804045)) (lf 1148555359906676926)) (node (node (lf 57727649128457) (lf 92365419511838) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964805) (lf 747682759421771784) (lf 48933166964805) (lf 48933166964805)) (lf 7986815079) (lf 3359023))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 11677319198) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 85221278613512) (lf 44535120453641) (lf 44535120453641)) (lf 7449927719)) (node (node (lf 1188972292462395396) (lf 3514795) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 855780147877691534) (lf 116559507521576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61029271347279) (lf 90165322481691) (lf 61029271347279) (lf 61029271347279)) (lf 139104127590605)) (node (node (lf 10182981059645083369476) (lf 107213658636328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 1135002771931119662) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038389123694614) (lf 1071975468972752984) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2007157)) (node (node (lf 1368227) (lf 786467) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 963880277192065096) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 891802891542118436) (lf 6510338127) (lf 6510338127)) (lf 8523751489))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 7181017131) (lf 786462) (lf 7181017131) (lf 7181017131)) (node (lf 110514274869385) (lf 891797947766325260) (lf 110514274869385) (lf 110514274869385)) (lf 62129453998121)) (node (node (lf 13490266249) (lf 3342701) (lf 13490266249) (lf 13490266249)) (node (lf 11216124835161333678120) (lf 9371756731943835041836) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12396644407632502292552) (lf 1044926383417786406) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 110621361578709332567834670)) (node (node (lf 10256777031044682629126) (lf 900815593925050414) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 12080234548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 738665108900970504) (lf 53332287348821) (lf 53332287348821)) (lf 65428660084791)) (node (node (lf 125906229502117) (lf 900812289282998300) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 13690994764) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942183) (lf 1044936275599491120) (lf 942183) (lf 942183)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3162439) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 7379481348182792060968) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 85221681266702) (lf 15772262603) (lf 15772262603)) (lf 8855486620552901755048)) (node (node (lf 9887797121271134789636) (lf 3539325) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64325255864357) (lf 112161729380396) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 882806692436803640) (lf 48933972254741) (lf 48933972254741)) (lf 1144045712696983726)) (node (node (lf 12416376969) (lf 10939531328) (lf 12416376969) (lf 12416376969)) (node (lf 12416639157) (lf 116560447045686) (lf 12416639157) (lf 12416639157)) (node (lf 1007711) (lf 8560181037701221892104) (lf 1007711) (lf 1007711)) (lf 1112522164304265398)) (node (node (lf 100617059360903) (lf 116553870213148) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 117661971955796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1044942872669454404) (lf 1925283) (lf 1925283)) (lf 3277079))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 26941189349415) (lf 954855485616947240) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 738675561106538518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68726792233005)) (node (node (lf 11745222791) (lf 10939531294) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 100067235512366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 1107993270875504708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 62129454063665)) (node (node (lf 1269907) (lf 13691543628) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 6443089984) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 738671708118220820) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1139548161054703836)) (node (node (lf 31338833174537) (lf 14227767324) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 90170356359204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 9076897092324469669996) (lf 16443580645) (lf 16443580645)) (lf 3309861)))) (node (node (node (node (lf 548871) (lf 3326257) (lf 548871) (lf 548871)) (node (lf 101716168319113) (lf 12214255646) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852101) (lf 1062934733338279944) (lf 48933703852101) (lf 48933703852101)) (lf 108203214782563847118569510)) (node (node (lf 1188989886728839174) (lf 3539303) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1071961176664227982) (lf 138549740404776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 972867689868099620) (lf 61028197523471) (lf 61028197523471)) (lf 9298240007368016167116)) (node (node (lf 14295408773) (lf 810742501865848876) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855638) (lf 11677728814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 1071984265065775208) (lf 135804250415255) (lf 135804250415255)) (lf 139104664576213)) (node (node (lf 29140078370853) (lf 16107462768) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 13422559304) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1071946878650286116) (lf 6376054815) (lf 6376054815)) (lf 8389402689))) (node (node (node (lf 872488965) (lf 3244349) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 17046683678) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 1062934733606715404) (lf 128107668906181) (lf 128107668906181)) (lf 13282128667113555558440)) (node (node (lf 2885787659) (lf 3309935) (lf 2885787659) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 94564442964012) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 1107976778201088038) (lf 5839167571) (lf 5839167571)) (lf 140203907735787)) (node (node (lf 14429642899) (lf 95668451000366) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 12080382004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438565960) (lf 747672310303211528) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 13798732086116386258998)) (node (node (lf 8412526037914533249156) (lf 900814488306286620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 139651667968076) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 972885277557686320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 783718700582027304) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 1130534357884059662) (lf 44535388921925) (lf 44535388921925)) (lf 1925227)) (node (node (lf 13758472325) (lf 3506559) (lf 13758472325) (lf 13758472325)) (node (lf 93089501971846011145191444) (lf 1144008871808450604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1044936279022436408) (lf 64327135043605) (lf 64327135043605)) (lf 7584211049)) (node (node (lf 1515669) (lf 1597504) (lf 1515669) (lf 1515669)) (node (lf 516147) (lf 131953610063926) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 9076861008551869251592) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1007731)) (node (node (lf 8486322024707362447522) (lf 524316) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111478853765) (lf 139652204838996) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 8560262136579375169606) (lf 1876069) (lf 1876069)) (lf 3473693))) (node (node (node (lf 9597689991) (lf 3211609) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994319) (lf 7527172394363048755240) (lf 34637904994319) (lf 34637904994319)) (node (lf 130305886822541) (lf 891797948437413910) (lf 130305886822541) (lf 130305886822541)) (lf 139104396091627)) (node (node (lf 1171593) (lf 774711505823563816) (lf 1171593) (lf 1171593)) (node (lf 9002857885867424645268) (lf 7527172397661583638574) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 1062958374113345606) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 132507124990184)) (node (node (lf 10478164998020038606868) (lf 117660831105102) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 117654187327552) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 747687701318516772) (lf 6510321693) (lf 6510321693)) (lf 9335178535360133824700)) (node (node (lf 26940786647049) (lf 16107044892) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575462789314) (lf 129752774959212) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906676933) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 139646432968734) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166948361) (lf 698136016963354636) (lf 48933166948361) (lf 48933166948361)) (lf 15638257831)) (node (node (lf 13490004103) (lf 3260777) (lf 13490004103) (lf 13490004103)) (node (lf 62125695688749) (lf 7527055302971760164908) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 1098968479434702884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9298226494919463764140)) (node (node (lf 1237015) (lf 918828887084204067) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 918833285130879028) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1099008061853302892) (lf 135804116066455) (lf 135804116066455)) (lf 139104664330421)) (node (node (lf 88255274414894044026257412) (lf 16912449603) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 138551887888456) (lf 4228309023) (lf 4228309023)) (node (lf 6510288977) (lf 9076861023945032040484) (lf 6510288977) (lf 6510288977)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3473729) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 7379472340983537303592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258756) (lf 698139315632504846) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132506789404841)) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 7527172396562072010796) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 10402529328) (lf 16309215443) (lf 16309215443)) (lf 140203907735727)) (node (node (lf 963870385950048390) (lf 1080971124630487086) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558569) (lf 918834384642506806) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441764553) (lf 74772159791112) (lf 119311441764553) (lf 119311441764553)) (lf 140204310421719)) (node (node (lf 88858040197222780681601030) (lf 11543085084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 1144031961552699470) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 127550328799280) (lf 1876163) (lf 1876163)) (lf 3195149))) (node (node (node (lf 7231862348606289805445) (lf 3359055) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 7379508369780556333096) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 85222083657748) (lf 44535388872717) (lf 44535388872717)) (lf 16040960235)) (node (node (lf 1171471) (lf 94568939094044) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 11543511084) (lf 134702322573477) (lf 134702322573477)) (node (lf 117112149942421) (lf 1107986673805738040) (lf 117112149942421) (lf 117112149942421)) (lf 7584210993)) (node (node (lf 1515657) (lf 109964249645128) (lf 1515657) (lf 1515657)) (node (lf 1548467) (lf 109957605818432) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 9076861010750892507148) (lf 2056413) (lf 2056413)) (lf 2056435)) (node (node (lf 1384489) (lf 109957605818396) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 139652339056726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 1062977062656868432) (lf 7047258149) (lf 7047258149)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 109962437656616) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 1071941933532561430) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104127639725)) (node (node (lf 1543675923) (lf 878297596123529256) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508531) (lf 7822338317239982850094) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106488855) (lf 118757658394704) (lf 48934106488855) (lf 48934106488855)) (lf 16175169768)) (node (node (lf 10551960982613777399830) (lf 1597518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 131948912312384) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 8560036937906308562980) (lf 8389369933) (lf 8389369933)) (lf 1148555360443678942)) (node (node (lf 57727112224777) (lf 92363272028190) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 698139315229851656) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15369543845) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1204359) (lf 1204359)) (node (lf 1044936279962452104) (lf 117653516173342) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 747682759690207244) (lf 57729796874249) (lf 57729796874249)) (lf 16577781959)) (node (node (lf 13490004101) (lf 3178861) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446953) (lf 810742495222071340) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 882796796832153638) (lf 53331750412361) (lf 53331750412361)) (lf 62129856700463)) (node (node (lf 30238650327047) (lf 107213927071788) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418983) (lf 7527172400960118521908) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 1130538762238869612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1103514964915290292)) (node (node (lf 99517145063557) (lf 17047249022) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325175) (lf 954875277631717452) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 1044926379994775590) (lf 942181) (lf 942181)) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 7895981175048344272936) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874296258696) (lf 85221681004558) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 128108474212521)) (node (node (lf 42333143932933) (lf 3187075) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339638579237) (lf 7822338316140471222316) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610195) (lf 129752774836272) (lf 64327403610195) (lf 64327403610195)) (lf 9372026984762366017710)) (node (node (lf 14563860629) (lf 12080930868) (lf 14563860629) (lf 14563860629)) (node (lf 1405154423445291048) (lf 1135007169977516086) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 119311374647496) (lf 882780299124572168) (lf 119311374647496) (lf 119311374647496)) (lf 140204310192311)) (node (node (lf 100617059377319) (lf 11677319196) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412128261) (lf 16107044942) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 1108015258624950320) (lf 1892547) (lf 1892547)) (lf 3211535))) (node (node (node (lf 2617319431) (lf 3211601) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 819747497601056808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 85222083919892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9224444023324234301610)) (node (node (lf 9961448981879698046982) (lf 548892) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 98967723868206) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 1044942876092203076) (lf 134705007206597) (lf 134705007206597)) (lf 7584194609)) (node (node (lf 972878684649324680) (lf 13423370312) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564843) (lf 1080976068271767616) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 8781388847497343172622) (lf 1826971) (lf 1826971)) (lf 8389566525)) (node (node (lf 57727112241189) (lf 13690830876) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 9076861052532334362712) (lf 7852564549) (lf 7852564549)) (lf 3522847))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 963862685006020648) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806795) (lf 828752501791981604) (lf 61028331806795) (lf 61028331806795)) (lf 132507057823917)) (node (node (lf 1220629) (lf 900812289283219496) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 954858784151945262) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 134150821412944) (lf 65426780905495) (lf 65426780905495)) (lf 16577896691)) (node (node (lf 319523) (lf 14362632278) (lf 319523) (lf 319523)) (node (lf 8389107741) (lf 17046683712) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 1044925280483147812) (lf 16980353237) (lf 16980353237)) (lf 9408965512754617893054)) (node (node (lf 57728185999369) (lf 11274616862) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 85221278351368) (lf 57729259987013) (lf 57729259987013)) (lf 7047274567) (lf 3408175))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 101716168335497) (lf 98962489376798) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 74775045734408) (lf 57730333745223) (lf 57730333745223)) (lf 7986798663)) (node (node (lf 1188989884648439812) (lf 3162467) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664260774) (lf 117659019165736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806735) (lf 90170356006948) (lf 61028331806735) (lf 61028331806735)) (lf 139104127590573)) (node (node (lf 12147925139) (lf 11275624488) (lf 12147925139) (lf 12147925139)) (node (lf 65424633159703) (lf 1144009971320078382) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653084887) (lf 1098997066737025112) (lf 135804653084887) (lf 135804653084887)) (lf 68727329300533)) (node (node (lf 1400995) (lf 1335392) (lf 1400995) (lf 1400995)) (node (lf 138551150149804) (lf 13422411848) (lf 138551150149804) (lf 138551150149804)) (node (lf 8523620447) (lf 972867685371740196) (lf 8523620447) (lf 8523620447)) (lf 8523620417))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 3154468875) (lf 139646433230878) (lf 3154468875) (lf 3154468875)) (node (lf 128107668906183) (lf 85221547048972) (lf 128107668906183) (lf 128107668906183)) (lf 13282160193960349040712)) (node (node (lf 13490266249) (lf 3162479) (lf 13490266249) (lf 13490266249)) (node (lf 11216124835161333661736) (lf 100067101294636) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12396716465226540220488) (lf 1062940781927301158) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 110620845065368920025317422)) (node (node (lf 10256777044238822162438) (lf 900827139535339566) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 954862083492184116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 738665111048454152) (lf 48934106603593) (lf 48934106603593)) (lf 69826975162423)) (node (node (lf 6641602578041397330052) (lf 918826688060915740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 1135019264605683788) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1062950674377408560) (lf 843843) (lf 843843)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350157) (lf 7527055300772736909352) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 1044920335231418382) (lf 13758980235) (lf 13758980235)) (lf 1049465172316979368)) (node (node (lf 11610988683) (lf 3359103) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864341) (lf 9371864818334892130348) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 891813891691561016) (lf 64327403610133) (lf 64327403610133)) (lf 1974385)) (node (node (lf 14563860617) (lf 131954482479168) (lf 14563860617) (lf 14563860617)) (node (lf 12416639145) (lf 117659958689846) (lf 12416639145) (lf 12416639145)) (node (lf 680011) (lf 972852292208951304) (lf 680011) (lf 680011)) (lf 1144050110474928310)) (node (node (lf 127005875364007) (lf 117653516058652) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 14227865684) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 9076861041537218084932) (lf 1990851) (lf 1990851)) (lf 3375389))) (node (node (node (lf 2617434119) (lf 3424599) (lf 2617434119) (lf 2617434119)) (node (lf 34637904994343) (lf 92365419708456) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886871749) (lf 747682760361295894) (lf 130305886871749) (lf 130305886871749)) (lf 110016824881924623630630988)) (node (node (lf 95667109314694) (lf 1335326) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 9371765740242601426990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 108862053679174) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7583965233)) (node (node (lf 1269899) (lf 13690830915) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 639040) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 9076861015148939018260) (lf 6510321749) (lf 6510321749)) (lf 1139548161054703804)) (node (node (lf 57728185999399) (lf 117654187327516) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821735768159698950) (lf 10402881584) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15638241477) (lf 3326245)))) (node (node (node (node (lf 155659) (lf 3162419) (lf 155659) (lf 155659)) (node (lf 128105521160357) (lf 117653516058654) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 1071941932593037320) (lf 57729796874309) (lf 57729796874309)) (lf 16040927463)) (node (node (lf 1188989886728839172) (lf 3178857) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 8781505959233624260750) (lf 139649252048936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1044925283906158628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9298240007368016167084)) (node (node (lf 14295670933) (lf 810742495423397932) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730988573316399126) (lf 131953073193006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 1099005862830047336) (lf 135804116164807) (lf 135804116164807)) (lf 139104664576181)) (node (node (lf 88253503491431971867082756) (lf 16107044931) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 1135017065582428232) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 1098968476817162276) (lf 6375989279) (lf 6375989279)) (lf 7584096321))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 6420241649148895789096) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 1071941932861472780) (lf 119310502109321) (lf 119310502109321)) (lf 13282160193960348811304)) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 12282405043) (lf 11543248940) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 101165472088112) (lf 14430150867) (lf 14430150867)) (lf 132507192090799)) (node (node (lf 12282159239) (lf 107214061289518) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 131953475846196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549287205854937160) (lf 7969741112153366380552) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 13798700558169410289718)) (node (node (lf 8412526040113556504708) (lf 918828887084204060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 14227767374) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 108857020432432) (lf 1892581) (lf 1892581)) (lf 3260681))) (node (node (node (lf 11074183301) (lf 3375437) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 95668786282536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 1107970730014720014) (lf 42336231399437) (lf 42336231399437)) (lf 7449976939)) (node (node (lf 13758734477) (lf 3342721) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593337380) (lf 7896161321232462676012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 1062950677531951160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129856913489)) (node (node (lf 1777813) (lf 918844280247222307) (lf 1777813) (lf 1777813)) (node (lf 417835) (lf 138550679928886) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 675616915288408076) (lf 1827037) (lf 1827037)) (lf 1007723)) (node (node (lf 8486285992611741450374) (lf 138546787123228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571875973) (lf 14362083414) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 9076861042636729712710) (lf 7315726437) (lf 7315726437)) (lf 3490077))) (node (node (node (lf 10134560903) (lf 3277145) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 900812289685913640) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 85222218137622) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507057873101)) (node (node (lf 1155209) (lf 774711499381112872) (lf 1155209) (lf 1155209)) (node (lf 1499191) (lf 900815588220796974) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1071965573368102982) (lf 1761367) (lf 1761367)) (lf 132507124990184)) (node (node (lf 10478164998020038606860) (lf 10939531342) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 1080981565829988416) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 6789149506826970382372) (lf 6241820749) (lf 6241820749)) (lf 2089087)) (node (node (lf 57727649128485) (lf 16912449564) (lf 57727649128485) (lf 57727649128485)) (node (lf 963880284776317062) (lf 130852286586990) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906676901) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468516) (lf 13422362654) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259970569) (lf 698139315498287116) (lf 57729259970569) (lf 57729259970569)) (lf 16577847527)) (node (node (lf 11342520455) (lf 3309929) (lf 11342520455) (lf 11342520455)) (node (lf 35737416622121) (lf 783720898397323308) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 1107975678689460260) (lf 44535523156041) (lf 44535523156041)) (lf 9298240007367613317292)) (node (node (lf 30238650327059) (lf 918828892922937388) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 963869282075672628) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1108015258624950299) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1135041812513980628)) (node (node (lf 99517413531813) (lf 16913031292) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 139651399532616) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 828753594659766310) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7527046293573482151976) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 698140415144149006) (lf 972888033719779464) (lf 972888033719779464)) (lf 128108608430249)) (node (node (lf 24740957888523) (lf 3309943) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308953267) (lf 7822320301741961707564) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 8255045680) (lf 14430134419) (lf 14430134419)) (lf 140203773485231)) (node (node (lf 1237141) (lf 11678277678) (lf 1237141) (lf 1237141)) (node (lf 35737953542185) (lf 954863182198341686) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564384981) (lf 972852292208689160) (lf 14564384981) (lf 14564384981)) (lf 140204310421687)) (node (node (lf 88859811084653856798556166) (lf 1135001672419213340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 786510) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 129749620490288) (lf 1876131) (lf 1876131)) (lf 3244301))) (node (node (node (lf 1105927) (lf 3408207) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 7527082322370501181480) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 828747553519894548) (lf 59928820162573) (lf 59928820162573)) (lf 15906726059)) (node (node (lf 25840603750411) (lf 95668450738204) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 891820488761327684) (lf 134704738771141) (lf 134704738771141)) (lf 62129856716849)) (node (node (lf 1777801) (lf 963880284506996808) (lf 1777801) (lf 1777801)) (node (lf 1548459) (lf 13422362688) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 6125057700878335901710) (lf 1810587) (lf 1810587)) (lf 2056427)) (node (node (lf 26940786663461) (lf 13422362652) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 16107044960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1071984262045827152) (lf 7852630117) (lf 7852630117)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3473755) (lf 11208351879) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 9298059825442386935848) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 1107970730551590934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130307900154029)) (node (node (lf 10134659219) (lf 810740295393411107) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 918829987938271278) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426915254295) (lf 127553751547984) (lf 65426915254295) (lf 65426915254295)) (lf 1990771)) (node (node (lf 10551960982613777399822) (lf 14228414548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 786496) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 828752495148138532) (lf 6241755165) (lf 6241755165)) (lf 1148555360443678910)) (node (node (lf 31339370061833) (lf 900812289282998302) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 698140414741495816) (lf 1646665) (lf 1646665)) (lf 1892455) (lf 3375405)))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 639006) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 85221546786828) (lf 57730333745161) (lf 57730333745161)) (lf 16577781927)) (node (node (lf 11342520453) (lf 3195245) (lf 11342520453) (lf 11342520453)) (node (lf 11215908654132681343016) (lf 7527082324569524437036) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62128917192783) (lf 891803996086911014) (lf 62128917192783) (lf 62128917192783)) (lf 61030076637231)) (node (node (lf 47830836371463) (lf 1080958479508570156) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015642742935) (lf 109963242962996) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1099009161364930670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1135041811574325428)) (node (node (lf 125906229469349) (lf 92361661333532) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 116561923440716) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 8560118003799113007142) (lf 827459) (lf 827459)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 774711501327269928) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296242312) (lf 828747553117241358) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132506789159081)) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579221) (lf 7896125292435443646508) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 130852286480432) (lf 46734814781461) (lf 46734814781461)) (lf 1080995317913796782)) (node (node (lf 1237129) (lf 12080144436) (lf 1237129) (lf 1237129)) (node (lf 1405158271937331240) (lf 109963377180726) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 778333) (lf 8560172030501967134728) (lf 778333) (lf 778333)) (lf 1144050111280365782)) (node (node (lf 96218610196615) (lf 98962489376796) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926090784102505085681668) (lf 1144046255204073550) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 9076861034940148318264) (lf 1892515) (lf 1892515)) (lf 3244303))) (node (node (node (lf 4764803079) (lf 3244369) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 100066832859176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827885064449117683724) (lf 1044920335634071572) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1941613)) (node (node (lf 9961593105863866925062) (lf 1597468) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702591025301) (lf 7379517380278345973806) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 1062957274601717828) (lf 121510330671253) (lf 121510330671253)) (lf 62129722499121)) (node (node (lf 1269787) (lf 112161125417036) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 13690830912) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 747675606690611214) (lf 1728715) (lf 1728715)) (lf 114852565098911132447113276)) (node (node (lf 31339370061863) (lf 1135019264605519900) (lf 31339370061863) (lf 31339370061863)) (node (lf 47834058006599) (lf 139654083887216) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 8781713156148537688168) (lf 7852564517) (lf 7852564517)) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 92365419823144) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232238784583) (lf 882795697320525860) (lf 52232238784583) (lf 52232238784583)) (lf 139104396091597)) (node (node (lf 46731190509587) (lf 900827139132686376) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508503) (lf 963865983540903982) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 135250333057104) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16443662547)) (node (node (lf 352291) (lf 14362001475) (lf 352291) (lf 352291)) (node (lf 95509714830349899516968988) (lf 918844280381472840) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16980353229) (lf 828752496758816804) (lf 16980353229) (lf 16980353229)) (lf 8523849825)) (node (node (lf 89464347826477860678582308) (lf 918828887084204062) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 40136939708425) (lf 828747552714588168) (lf 40136939708425) (lf 40136939708425)) (lf 7047274535) (lf 3457327))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 128105521160359) (lf 12080021534) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 972862740790706184) (lf 48933166964745) (lf 48933166964745)) (lf 7986798631)) (node (node (lf 9740205152082650513412) (lf 3195235) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071952929991475342) (lf 11275075624) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 43435743043599) (lf 90168208523300) (lf 43435743043599) (lf 43435743043599)) (lf 130307497500845)) (node (node (lf 14295408787) (lf 783720904101576748) (lf 14295408787) (lf 14295408787)) (node (lf 93694038668630720082395158) (lf 116559910174766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 1108004265991782488) (lf 135804250415303) (lf 135804250415303)) (lf 68727329169461)) (node (node (lf 1466531) (lf 786499) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 116561655005256) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 1044925280483409956) (lf 6510338079) (lf 6510338079)) (lf 8389533793))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 16107044894) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 972862741059141644) (lf 119310502125705) (lf 119310502125705)) (lf 13282160193960349040680)) (node (node (lf 1138699) (lf 3244399) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 954857684640202796) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078771784) (lf 1071947981182058534) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 110621361578709332567638062)) (node (node (lf 84023517546408279781031942) (lf 918829992434565166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 116560312827956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 7969732104954111623176) (lf 53332287348809) (lf 53332287348809)) (lf 69826975031351)) (node (node (lf 8412526040113757855906) (lf 92364211552284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 131955086458956) (lf 581699) (lf 581699)) (node (lf 843811) (lf 1071957873766367280) (lf 843811) (lf 843811)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 783718699374067752) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 1062934733740933134) (lf 15772246155) (lf 15772246155)) (lf 1080992019110232232)) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 64325524299797) (lf 963864884029276204) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 101165472284728) (lf 51132995510293) (lf 51132995510293)) (lf 62129856946281)) (node (node (lf 14564139159) (lf 1335360) (lf 14564139159) (lf 14564139159)) (node (lf 12416622761) (lf 12214599734) (lf 12416622761) (lf 12416622761)) (node (lf 1007699) (lf 1044909887320621064) (lf 1007699) (lf 1007699)) (lf 1024123)) (node (node (lf 127005875298439) (lf 6442975260) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907840344261) (lf 131955623329876) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 972886377069412422) (lf 1990819) (lf 1990819)) (lf 3391773))) (node (node (node (lf 4764917767) (lf 3539287) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 11274813480) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 85222217875478) (lf 112713566560397) (lf 112713566560397)) (lf 110016382146554406048989228)) (node (node (lf 9597722761) (lf 548894) (lf 9597722761) (lf 9597722761)) (node (lf 9002839869819446395028) (lf 95663954591790) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 972886381565771846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507192107241)) (node (node (lf 33537050976269) (lf 13691805772) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150015983770) (lf 116554675683392) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 738672807629848598) (lf 6510321741) (lf 6510321741)) (lf 1139548161054572732)) (node (node (lf 57727112241161) (lf 14362001436) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 108862054031430) (lf 127008023060679) (lf 127008023060679)) (lf 15638241445) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 6442975262) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 1098963530357309448) (lf 44535120437257) (lf 44535120437257)) (lf 16577798375)) (node (node (lf 1122439) (lf 3211625) (lf 1122439) (lf 1122439)) (node (lf 26941189365801) (lf 6641611587432091074604) (lf 26941189365801) (lf 26941189365801)) (node (lf 100948774286038799349235726) (lf 1062939682415673380) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8855504637150434525356)) (node (node (lf 117110136283269) (lf 900814494413422636) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 138550143057966) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 1108013062084804712) (lf 135804653068487) (lf 135804653068487)) (lf 139104664461525)) (node (node (lf 88255274378863047984037892) (lf 16107724912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 1144024264971386952) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 1107975676206120996) (lf 8523603999) (lf 8523603999)) (lf 1729451534465237056))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 6641602578033813061672) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 1098963530625744908) (lf 128106595131529) (lf 128106595131529)) (lf 13282160193960214593576)) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1135001672419377196) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 107762541953072) (lf 16309199059) (lf 16309199059)) (lf 140203907735783)) (node (node (lf 14429642887) (lf 954870335063883822) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (node (lf 1549291054346977352) (lf 882780298319101960) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 13798732086115580952630)) (node (node (lf 1368103) (lf 963864884028997660) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 117654187327566) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 972886377069330480) (lf 1925349) (lf 1925349)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 9371729708147047514152) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140421) (lf 738675560972320788) (lf 51132727140421) (lf 51132727140421)) (lf 7315742795)) (node (node (lf 112711552835717) (lf 92369916026920) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1071957876786708536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856913457)) (node (node (lf 12416360585) (lf 918844288233209928) (lf 12416360585) (lf 12416360585)) (node (lf 94905178124558540946620442) (lf 139650191573046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 738667310071709708) (lf 1810643) (lf 1810643)) (lf 2072827)) (node (node (lf 8486322021408760414342) (lf 139646432968732) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 131955757547606) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 1044953867785797712) (lf 7852597349) (lf 7852597349)) (lf 3522845))) (node (node (node (lf 11208302727) (lf 3342681) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 900812290893873192) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 1044920335768289302) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507057873069)) (node (node (lf 9530605704) (lf 878296496611885096) (lf 9530605704) (lf 9530605704)) (node (lf 31339772796967) (lf 109962840309806) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 1098987171132375110) (lf 48934106587207) (lf 48934106587207)) (lf 16175186156)) (node (node (lf 85837127663780156267462668) (lf 131954482479182) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 14362001472) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 747687703466000420) (lf 8389369941) (lf 8389369941)) (lf 8523800687)) (node (node (lf 31338833158153) (lf 17046683676) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 698134917183275016) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443547845) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 112156629106718) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333810761) (lf 698140415009931276) (lf 57730333810761) (lf 57730333810761)) (lf 16040911047)) (node (node (lf 1122437) (lf 3342697) (lf 1122437) (lf 1122437)) (node (lf 35737416605737) (lf 783720899605282860) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412365) (lf 91269867372582) (lf 53331750412365) (lf 53331750412365)) (lf 1957999)) (node (node (lf 47830836371475) (lf 918841537910636588) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 98962489475124) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1108015261108060268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1135041812513980596)) (node (node (lf 95119098552453) (lf 17046986878) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 112156629123148) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 91264834207782) (lf 843877) (lf 843877)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 774711500119310376) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044945627757707400) (lf 738675560569667598) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132506789388489)) (node (node (lf 42333143932939) (lf 3342711) (lf 42333143932939) (lf 42333143932939)) (node (lf 8929043885775664726162) (lf 900814489917128748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 118757658394672) (lf 1744981) (lf 1744981)) (lf 140203773452463)) (node (node (lf 10134659209) (lf 11677491246) (lf 10134659209) (lf 10134659209)) (node (lf 11511056563710617616424) (lf 100062001102902) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14564384969) (lf 1044909887320358920) (lf 14564384969) (lf 14564384969)) (lf 140204310323415)) (node (node (lf 88859811120682653817520134) (lf 900815587817930780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 138546787385422) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 130849266335792) (lf 1925351) (lf 1925351)) (lf 3293453))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 7822230227550390878248) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 882790749048438804) (lf 59928551661581) (lf 59928551661581)) (lf 16040943819)) (node (node (lf 43432789794827) (lf 107214061027356) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702859493557) (lf 138550008840236) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307415701) (lf 107762542051396) (lf 119311307415701) (lf 119311307415701)) (lf 62129722695729)) (node (node (lf 1777849) (lf 13423108168) (lf 1777849) (lf 1777849)) (node (lf 1548443) (lf 954875276826345536) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 738668407435853838) (lf 1827027) (lf 1827027)) (lf 2072701)) (node (node (lf 31338833174565) (lf 954875276826345500) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 16912449632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 1071986461069115472) (lf 7315693637) (lf 7315693637)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 7822338313941447966760) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 747687708499165220) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 139104396091621)) (node (node (lf 14161207443) (lf 900812289282998307) (lf 14161207443) (lf 14161207443)) (node (lf 65425170178103) (lf 8855355985369596788782) (lf 65425170178103) (lf 65425170178103)) (node (lf 65426781003847) (lf 129752774836304) (lf 65426781003847) (lf 65426781003847)) (lf 7986913395)) (node (node (lf 1335331) (lf 14227767363) (lf 1335331) (lf 1335331)) (node (lf 4094009373) (lf 16107044928) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 90165322580004) (lf 8389369885) (lf 8389369885)) (lf 1148555360443547838)) (node (node (lf 57728186064937) (lf 918826688060915742) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120453701) (lf 738675560167014408) (lf 44535120453701) (lf 44535120453701)) (lf 7449944167) (lf 3457325)))) (node (node (node (node (lf 1597575) (lf 3309881) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 14227767326) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 828747552983023628) (lf 119310502125765) (lf 119310502125765)) (lf 15503777959)) (node (node (lf 1384585) (lf 3244397) (lf 1384585) (lf 1384585)) (node (lf 11216124826914795126824) (lf 7896017206044386557996) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53331750395977) (lf 91269867634726) (lf 53331750395977) (lf 53331750395977)) (lf 69826438291503)) (node (node (lf 47832447049751) (lf 11544059948) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 918833286473154612) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 1108016360619688046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023543)) (node (node (lf 125905424130181) (lf 6442696732) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575921) (lf 117661435084876) (lf 4362575921) (lf 4362575921)) (node (lf 827427) (lf 9076861025044543668262) (lf 827427) (lf 827427)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 6715398561528040243240) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 882790748645785614) (lf 5302231115) (lf 5302231115)) (lf 1080992019110461640)) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64324987412517) (lf 918828888426643500) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 134150821412912) (lf 64327135158293) (lf 64327135158293)) (lf 1144046262788374702)) (node (node (lf 1515671) (lf 12215148598) (lf 1515671) (lf 1515671)) (node (lf 1405158271937314856) (lf 112162400469046) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 761939) (lf 891787498379329544) (lf 761939) (lf 761939)) (lf 1144050111280365750)) (node (node (lf 127005338443943) (lf 12080021532) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 16912449614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 891820483728162884) (lf 1990891) (lf 1990891)) (lf 3195157))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 900812289283194920) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 1062934734143586324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722662989)) (node (node (lf 9961593105864873598982) (lf 107213926793246) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702322458773) (lf 819750794927980590) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1071964473856475204) (lf 134704470204565) (lf 134704470204565)) (lf 7584161873)) (node (node (lf 237595) (lf 112163272900684) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 1135019264605519936) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1062927584633421838) (lf 1728667) (lf 1728667)) (lf 139104664527069)) (node (node (lf 26940786663433) (lf 639004) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 139654889193596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 9076861061328427384936) (lf 6778560549) (lf 6778560549)) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 11274928168) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 891802896575283236) (lf 61028331806791) (lf 61028331806791)) (lf 139104396091565)) (node (node (lf 46732801187861) (lf 918841537642201128) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 1080959575597367342) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 1044953871208480856) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16443662515)) (node (node (lf 417827) (lf 14362894422) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 7822338331533634011208) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 8560118002699601379364) (lf 1826911) (lf 1826911)) (lf 8523849793)) (node (node (lf 101716168335525) (lf 11543085086) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852103) (lf 882790748243132424) (lf 48933703852103) (lf 48933703852103)) (lf 7986864231) (lf 3506479))))))
set_option maxRecDepth 524288 in
private def p34609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3adc6bb82ed0a5f0e8419e44879b0601746c28d7d01161ec4416884b0912363c43787a9117a20ec3098183074e020406984871ace0c840e781d11dfa03bc2978d81006227561e084c31dfd14be190861303060eb42f2804b07ae0f5425b8579018e14b401384ed01ea03dc71e84e489130e9c30284f107c5121e0698d8300ba361404587a711761f043d8882d10de212c3d488bd10760e9c0408c87190613cc1ef852d0a5e122424384b70aca3c646c0843500620efc25c84c308ae152c43888c713aa1f140b44f199afa184c2f280ef075a360c6c284f30306012c1eb83d9018e009c078812505da073c77e81d090330be416288191db93c5e008801f0bde13541eb4f158996358a789c87b0fdd3c462ac846c9e1f0f84786ce8311193c2e13481b49e131b4c1514f07874a176c26083c09e070e9434686910b7e112438b83bd0982363277ec1bf037a06ec0e984350876179431e8d2507ea10842158d831b0a3bf46c58d830c0201741d38f031e0b3ac41f14f039b06017427684f309e2359c6c787430df6363404587a9117a1efc099813501e2358c262802d1e030b140814efd9a4a361402e83ad1aee060c04587b10f5e20b443d884b103e3bf427984f11ace363c74786fb1b1a0e8419f82c51dff04d46b14efd874e0f8c3028d8f1d1e383c39983a116dd3a3e39f86b50b9114761d784231d1d146e28d85570a393bee03e8e2c9df314d477bc4ad0a313bd637d85ef0b913bce26183c09dd33b9c77481249de317bc26a842c90030eb44004eef860a3b72776c3f5083e18ac2e88d809dd700bc0158d4e9dd3386c4234ee78c0a13ec1f14ee59d8e0174771c89501123b8643d87ae8657186c03883f086530ca41ac832a9dbf178c3224e7782f239da76ec17b1d9d3b6e0bd8267036a036c76cc7eb1daf22cc3de4ed58a120fc2769c17b03c606d4768cea701113b3e2fe8065036d3b361d783ea9d9705ec07982f9036e3b2609287ed1c3722a43e142eb80ee0fba173c2eb06a60b9a458c07d1c351c7628383ea8e3316ac3948887117a22c22a9c5530a9a0e6c3bb46958e3a16c438c46918d2a16bc34847f7915a1fda763c5fb0c553b1610f82789d8717cc0d64ec18df61c5a75fc6fb0bde1c5a75ec39906453aee2e380269d7320b444b418f82f200d4125818e9b6f02bc0134db58df61c6a3a0c7410b721d126d9cdb51b6e1b1c6d94eb78c3a0742414c34f106e20a240bc8b9102d12be25787009d6b061411480269d670f84758ce9101153a5602e8e949d5f0bec0db4ead803a1722755c60907c30e9c1f04ea9830618642e44ea78d821e9a752c2050c3201bc0e64ea3810e1f7e3ef8ea1917a1ea274fc891100f22cc4034e9d8c5206d474dc6c111193a6645d88029d2f3a0c42c4e95874e0f84749c0871d23210c45d87a690bf22e442f442d875a10b4747c04507ad3a36215863e9d1718343204e89801e1f7445d87909d0f0e941df4e858fba3a0e45d88429d0315542b0846e9cff05e40c74e7d85061af273dc60d0c7d39e61d285d1081a0efa73bc2c10ba600e40c84e758ba21044315481986761f9c45d88189ce71c4c3b34e71887e159c22d4e6f8af20f142374e6d8ea2164439d87769cd705841ca80d902e9118e387870b0b91117622e854108c514062808e698f3e1f523b4c57d0ed1399e3a787670ed21bec2f485c89ccb060402185f105b6082c0d54797801e1e5c3ca4e6380f60ebc289861b07e539861ce877a9cbf17941e94e5d8bce080c3214e5b83060c4c10381ce9cb31b3c2fb862c9caf174c0c74e558736384a26dc50707e1134626884db0ac5394e15a83669ca315e42394e4f855a0c92726c50907e5206e004800110360cea3bdc7510ef5224e449881d91522072725c3ad03020144013481b8206391c40d4e4988421f92723c8bd0f7d229645d88a49897312c62485629c8b39044474e438be601441ea483f90f620fa720c8bd0fbd21ae3cb83f310d638fe276852c9c7b1bec3a147e58c2238c23cec79d0fc902c60b280b090db22a44364e3b875e0fb2718c3af07dd38b61d78e308fa338b43e84e39891e38de3d087d69c6b1644719c7510ef138c630f83ee9c5f060c0e84e2d918e21f2085c1070216009a715c227051138a62bc84e29c4f0ebc1f94e25875e187c1f94e238306187c0e84e2191661ed2429c8c710a5227e459889e9c3f1d3c3b44e1d917a20ea70dc61f039d218e43e88c710c52196702887e8f431e8442b479f8f3e219270cc83f10f61f8a70bc83b117a21aa70ac81311721f22709c7510ee9002e00580010ba20efc3158e11907622f44474649844e0a12323c6470b5a1922707c5b90b7e1ae2706c32d06be0a32705c185030e0d9a704c22704b922161c488849c0f20c4702c8c10f8d380e0ca837f04ad204646088109c0312ac2804dff80f60fba6fec2ad1bf7089c1bf83669bf3057c2bb816a910b0aa418548018bde0f5a360c8bb0fcd1afe35f85b70d811e963d288008f271e4c44285aa8ffb22b43fe47f9918e1fe26fbc0f5004d37d625684e4917f230445f4df3905e37c646387d08fb3220c3ec48c5918e23126f7c0b304b937b61bf82588f9b160c2c38a1c8f471e8c3e64deb82be15ac1b6816a9bd305842c3838d02e5379e221846c894312845d384971775128624e84a11731379632d83630ac5) (ReplayFast.packedGroup 6 0x22f441d832f01020bb41908d6706760ae479b8d81074a3cca09cc13b1b0e0bcc09c8d6e8d3b1b9c79d8d8a8a0b194c35e41399b06182402e83a70a0a35f434e802d09f2358c6c28f0509e604e234ec60902f601741d380871d2a1ea43d887af117a20b443d888710961fbc1f18f2d036a09843848d8f0e4616ac325869d1b161d5e373860d0d791c26304817b036a09841d38f308a0b360c304805d0a16359c282802d1dfd1416304817b00ba0e9c0438e950f521ec43d788bd105a21ec443884b0fde3cb40da82fb04c23d12179cd870c26060c09d85e119120bcc6be8207039e190418a83110dce363c27bc7751b161dbc54642f39b0e184c0c18d8300ba04ec2f0808105e6361417bc08b0f621ebc416887b1096202417b81cf03a23bf41308d771e9e18fa17bc4891b1e184c1d385e10642359c27983e30c02362c37386531d1606ec35e42f39b0e184c0c1813b1b0601741d385e10cba321c64184f9010e1ea43d887af117a20b443d883b115e212c4048f4d05da07441308d771e9e3a346c083c1077e12dc224856d0a0a363c30282f305ee3a541f1843f0b1213dc2a5887710e2220c4638827109a117c38483a105391c261228239069d141613082ed191232143af8d8d0e121d0c39f8505073a1de41d08653053a08d434747098b7e1bd4347868b046a1d5c14e83310e111d7e37d8e8f0e861c541d983b10a0a1d7c2b14f4f8d8a1d127a6cd8300ba13e40438f238f5e21ec40f8f229e97132c7a4c14d1ac53a3e37d87430e7e3a3c2828f47873a1de2327c3ad0c9d3c9637d8f249e8b363c798c60f1e3216fc37a85ab0d3a362c4eac6e70d791cae3a183211acd04ee6c38d8902763cbc6c289d51ade016c3958d7d01161ea445e883b1e621f942108d81074a00c41e084c30e5e358c6c78305027304e46b34f3b84d235da397c3a50e5d3cc602d817b0f521ebc45e887b10761fbc0db85a50c0e363c3f284211b021cbe01883c11e0e130c7998d8d05ba358a395c72f1e5e361402d808b0f5222f441d87af10f61fbc40f872b1ace3cc417d8d8f0a263ce2798c05b02f606dc4a0833b167a181c15c84211b1e3ccc6c0472b9e5e016c04587a9117a20ec3d7887b0f4e22ec3e0881f0f6220b443782f90e551cbe7978d8500b6022c3d488bd10761ebc43d87ef103e05ec30882ed0e5e06dc19d8d670b4a181c15c8d8f1e763ccc7984f4385da0be479c8f418a26359a4eacf2f1b0a18440c189d51afa396c1038d67039e016417683150116363c3d384f511761f0409280f31507052c6b149d59b122a0c6b38f2f1b0a184471884211b0200c404687a9117a20ec1d289d49e6b38143e94a839e6a35dc711826100b22a0c0454f398c220ebc1f8874308421bec6c08f391b193cd67978d850c220ebc176872f1ace3cd479fcd811e7b10841f74f3580623cd40468ea19d4220ea79dc3af02620fc279ac3a500620f041df84c3011a12dc22b8d630f5e353c07a887b008e207c19d82b902211cbe1768f2f00b2022c3d487b10f5e1e9c45e882d10f622ec41d886f103e1f04395c33b05723cd22d1c72f0b461caa79cc0311e0d3cd602c8d85065e020479b8d81074a00c41e083bf1e6612dc26184571b1e358c6a784f5008e3cd40924f37822618441d7842107e213b40ad852d024a013c25b8f3581e20442799c03107823c1c25b8d8d0bc636d2798c4211b013cbe3088487875e10941f7413b9b12361c6c1813b090d193e027864e9e4b1c6c25b84d51e493cb60bd8609036d3cae3098e5a8277017427c80870f6220b442583a70276363c794cee71e4f05046b34f2587823602541c7af10f6202442b413b827635bc02e84f9010e1ebc43d8809103e2a0c17683151afa3c8e19e8f1d874235da78ac87f0b293ade090800f014e035c0728d589507184c0c181cf03a2081c1308d771afa215e36d874587420a8a09dc05d09f2021c3d7887b0fde1ec4416884b074e05ec304813b1b1e3b9c0db8d6705f6051c6be44f9805200c40168744827718240bd805d0276359c04587af09f221ec17687ef036d1d166b18d8109ae0eb42f2864f88560f5a27cc60f0c1205ec1d38c8719061ea43d887af1d6e22f4416887b0d8a35dc44388af109623343f78eab07c63c640db81b509da13e437a86fb05fe0c0c133826304d21d142d58d8d0eda193c24888570eb222b4384878f104a0da41a7450b82f60be4285413b828e18240bd805d02760bb4285c1b71e3a1f9a09dc50b0c1e1d0c37d8d8d035e02041098a73085614e409d8d811e2a2a0a790c26703693c661d3817b0c1206dc1f182ed09da1d0a243cd851b0601741d38d89090e35bc3048f19027e359c2798f049e3f09840724eb78c1205ec1d387a90f621ebc45e882d10f6221c42587ef07c606d427682611d6e1d0a758cd831b0a01746c78eb109113c7645d87a701153c6e4248f1303693c666c18d89090e35bc304817b00ba35f404587af10f61fbc40481b51aee099c6ac86db07420a9412380e91a9d3ade2df86f50d7a16ac3268d8a890f36146c181830c26121c1038e5b039e359c18a84f30a362a12243cd8300ba36146be808b0f6220b442584891b1e1ebc43d8809103e184c0c184871ab23adc6b3832103a2098413f8d771b161b24074829f048e353a75bcd590912363c0c183a709e60f8c3008d8b04fe)) (q (ReplayFast.packedGroup 6 0xefa789c60f1c793c261d683d69d6f14341f143bf877e172c04f80a11d6d3c161f08f0381ba3b5c4224eb79afa19143098eb6877f35f4076809f1b0602841df4ed58c1e19021dfc3bf1d6f35bc75b8a72877f0efc6a74eb783ba35da52ccd6f1afa03ac6bb8d5903ba099c52c8a431d7a0e641af82828f6b19042e4822f0d5a0a221dfce8d1b0200dc30983a70c8a17846c48457077e20f445987b51aee091c06080a91d6303ac6ac4e99836a0a8c747ce990fcd3a3630982091cb710bc7a14c838076130c07983c1024a20e4466c8bb0f8122be2cf859705f206da26dc3ad0096136a3c7c17b115d168e3b785a28ef30bec17c8f411b1d1dd632686668e57190432385e508691c1607981248d47011c6fb469d8c220ebc2128ed48cab16ec2de80268a5f0e9c1828ee71e5a1436789884889ef0ebc2f0804b0842136e23583d488d311a42338562867317943bc431f8a1a158a17bc3af0c1e109426d41399b0e04e417b8f0505ee074c2e585970b32060c30981cd039e1904322826105da1b1418f8d8f027635f472d8d6700b20ce46c085d7006236243738d8b0ede1a8c453808511661eaa19cc42b084236144438d82863f184c0c182f703a63c8a18dc05d09110bde2cf85971d1e0bdc19c831b1d1e0bdc308818309ee35f46bb808d0f5e21ec40f8809063e172c74782f71e5e3614308831b09ee35f404687af10f6202440f87a9117a20ec6bb8183075e3224642863f0842360401885db1b1a14bc1768e2304c20e8414e8f09067e08d46c582b90ca609f413d8f030b921d842cec6ff06cd0c6e2cb8e8f05ee167c18d83399ade016c641431b85ee18440c18d770eea0bdc04687af10f6202440f81830c220c6c18fcf1d1e9e074613081d105da0cf218dc7a9117a20ec0c185cb1d1e0bdc7978d850c220ebc6448c850c7e10846c080310bb6363437d85c90ca6195419c831b1c463ce439f850f1e8d0c6e18d831f06cd0ce62e5859d0ec21c5c38a837f096e1a4422483bc85ef167c2cb8d8300ba0bdc309860d0c1e35bc6c58eb109f2021c3d7887b0fde3cec0da42f79b060bdc7588d8f00ba167439542f79b063a3c2e5833905ee35bc02e8d77011a167c2cb87af10f61fbc0da826104d2362c26cc6e70a090bde0c18775030636146c1805d01020bda19cc05d1d1e172c2cf859d0b2e13e474a80870f521ec43d787a7117a20b443d88bb0f2a212c46687ef103e20243e083e309da0ce46b781b51e321bec6c685db1b021a74746433983061dd40c185cb067219040e686c51e3a09841518d768673060c27c85cb1aee13646c685db1b023a3436286e71e3a3d3c6c582610d4207443c782ed0e0a0ce226cc5cb0b3e167437d874305da06ec1908d671d6e03cc6b184d90e360ae4757c3a1066d3a3e6c485d71b020eb474786111e793a3e2ce8d8300ba17543078d8f1d621cae27c80870f6220b44258f288bab01746c485d71b0217546c6859d0b2e3a3c6c2808d0f6220b442584891b1e1bec2ce85970f621ebc416887b10961fbc1f18f1909da13cc3958d6e9d1f017427c842b09aa021c3d8882d10960f8c2d4c4ed0a7504e66c385a9027122ae02c8f36910f181474745a99d5e17840e98f3f1b1e16a43088f450c8219146c086e7084a00c46c58d771b0a1dbc0fa81df1afa35bc72d8183039e359c176805909ea02142d187b1105a22da2d4ceaf1b0616a43098f048e6322f444385aa8b533cfc6c7860500ba0e9c2f081d30c821b143738d8b1aee1dbc0fa81df1afa35bc72d8183039e07346b382ed04c23b9c27d884910f622ac45a86a30b521cc279fc1d30c1e35dc0fa81df1afa35bc18a8f318306073a757cf051d5e3cc47a68d8f03a63d146c08d850c2236240c181cf02760bb46be8e5b1ace13d479f4f4d9e0a18440e981831e473c8c0e74f458c2210847a1c5e50c893cfe02c83a5006202143d487a7117a22ec41d87c11e0e0efc1e081251b1a115c25b84c301e2353c6b1804705ba0442791c3151e453cde0188f071e673a840424f319e5e3aba791c13b1af93abe6c181d3027635f47578f059ade3bfe0ef8d769dfb137c16e871a9d1f01741d384f31d1e0f8a757c05d074e060c3098e5b039e359c17683151b1e3b9c27d8e8f9086211c45d88a90f4e1f0c042800502490bce01080d0827707d46bb41399b0e04ec1798138909b099c6bb42f38c220bcc6c7884d1afa13dc6b7817b00b6181c641c08b0f5e21ec3f781b50d3a09843088d7704d214146c544f79b1e17846448183040e073c32083110dce13da426c2f31b1e02343d7887b0fde21346b7817b00b622be3038eae909b02343d7887b10121ea445e883b0c22178479182ed1c4609846bb8e311e9e10846c083a500620efc22483a1053a3c2411a8d8b0ca61a3a046c08b00020232179cf2f1b0a18441d782f31ade016c04587a90f5e22f443d883b0fde207c4268d7d0e5e3cfa426cf4300b605ec30885e1067606dc15c85a50c063ccc6c58d810dce1de6210863e85e718440c182f30eeb35f4103875f862a073a179cf2f1b0a0bcc0008059011a359c3d48513064222f441d8f3885e73cbc6c286110bc2022c3d487af117a21ec41d881f10120bcc71182611aee3d3c31f84211b020e94799872385721c261d0833e85e7361404587a711761f043d7887b103e1ec4416886f0f52) (ReplayFast.packedGroup 6 0x360c06b81231a4a01bc6b7860900d635640368d6700aa0e9c6c38d7d1aee07742d487f1105a212c3df860d0c1e362c6c7848b09f60f923dfcd7701ae048c692806f1ade01b46b38d7d1b0601ac6ac805503ba099c2d487e71176200c3df808b07ea361c32285e110ae36223dfc0d70246024469241239b06022c2038d8502ae048a286c8bd1139048e0458d83080e361406b8055103e01e403a81231acd06e60dc850d07c9035e6c1808b1b0e035c0ab8d85080e0fe43df8d251b0235bc1088e5b02f601a4304860d0c1e050c0a78d8b1b1e359c6b184f101e60c1409287c311521fb479d81b88f7322ec3dc48a79166229a3bac2470bae115c3ba48ab8eb219a20e8c05d01e60742410ce8f053d1ef6072872f84c20a7a327c02101c9074618284fb1d923cb206bcd8301ae35f40e88d6f1b0a022c2038d251b0e35dc0ee860900d20e9c327860d0c1e362c6c784f10f1e1fc4416884b07ca122c758464f9afa07446b78d8501160fe46c08d870bca0fd46bb81dd0c1201a40bd863f0c9e356413381b50fce22ec4018f4e8c9f022c6c284070e5d13ae0bd8e9881af035c6c141458bca193a093c7e71176037e3d3808281af074440f8d25028a074440f8d251ade35f46bb81dd0c1201a40458d871ace0be42d487e90fd61fb445e88b311521ecc3de87c3104217942f08d811b1203ac6ac826701ae3b6c06f800d07ba049a06bc0ed09d6353c06b8037109b091c22b80c0904307446b780691afa35dc0ee8d670b521f9c45d88030fe220b4425881f1a4a18241d3808b07ea361c4108d8f09f60f940758d5904ce122c7a78e7b1b1520860e88d6f00d235f46bb81dd1ace16a43f388bb1006022c1fa8d870c1e18fc4108d5904ce3d3a410c1d10e5e207e6b78d7d1aee0774034808b07ea361c04083fd0426360432385e50d8a1914306860f1b16363c134878f0fce22ec401874483a31efc6c281d100ba019c69281451acd1efe0458d87080e0fe46928e8d1b0107460458d871aee1efc0e885e51b020ff40a28d248f7f359c40f812302aa3492091cd771b0e35f404583f501020ff427c81f51b02020c1d685e50f5222f43df812307ae012c077481f9aee361c04581d10bca36041fe872f81d63492327c4d70c9d07466c3808b07ea184c32282091a4a13e431f86c503a6060c6be80830f5e21ec40f8809074207441514665918e20841a741398f8622a43d64123896e135c26a8d631b1a03cc780408b9b0e04e4091884d00ee35640388d2500f6359c03e8d6f00aa004400f8d77011636140ef8267027622ac04683050f521ec43d78d8f117a20b443d889d107621bc3f788090f8216842cb86030e5e362c6c0842107aa0ce41eb84490d8a1b9c25b82a31b1219943c58530811735dc212861103be022c3d7887b0fde1f04303871d1b1d221e3f388bb0f4e0232426c07b00e201f4692805500ee35646b78d7d03c6359c17c813b1aed0ce630883388a17078c285413b82f6099c0468ea70365048e09c8d870276054c09147c7898600ec08141239b0e048c09c47c182f6077c790473d8df61cf2091c13b027e048c6b7813b00aa359c0ab8d251b0618241d38d8509e60f8c42188bb0f4e02140168a82824704ec02a807900ea360c6b38d251ab2055c6c284f3150600b40798123010904ee09d806f00da024c6b78d7d1ace0be404f8a588bab13cc2ea47958bc21cae32986e70d1d18d6300848b07c1048e3d388bb0f821ec4416884b0f5222f43ca83a707c6048c1ef85a701ae003a09dcd251b06015409d807900e635bc6ac81350c1235f46b1802d109a3b4a2eac3a71d6d0efe27d82fd1dd104ee6c183bf0c6a359c6928d7d00aa17546b780751ab23c940ad80fb1b0634946c2888709e617546b786130e5604ec1d38c87011a1ec4416884b14ce2a1c4d489fb07c60f7c1c68deb0b0e180406c87c71b16293446086b311921dc45464f2580aa35f46928d670baa35bc30983a709f210ac29b8539010a36043d487b1117a20b441d884b1dce363c0a68d631e4a36342ed84cb07813c962f186fb0e361c543a182ad07020b8231ac63d0c6a074c6b38d251afa0e9c02a85d5011a35bc3d887af00ea07040de882d10f635646bb884b10123b9c6c78f251b0a13cc1f183df0c02362c2828d890db6215c06c8a269e4b34940e9808d0f5222f441d863509f210ac29b8d810e861bec6c685db1e490efe6928d7d1b060efc7944eb783c63ada794cd6700aa17546b786131e5236144558644910f0bf444348ab8bca178c6c088ab1b193ca602a8d670baa35bc30983a709f23b7c0428d8d0f5222f441d86450b9617946c08f259e960f022eac1e30c12142a1dfcd671a4a35f41df85d51b093ade3048eb70b51175627981d3074e015404687b10f5e20b443d884b0fde0f7c2d48d6f00ea06f46ac8aef01b228521dfc14d077d16a617c8f2c877f01546b383a703a6349427c80890f6220b44258ee71b1e1e9c45d87c10f5222f43df8795107635f400e801f1ac603cc1df8103096e16a41f183df0246169c304800f1ade035c03a8d58877f183c27c83a705720b146c685e30df618fc79287170b9219ac2ea4139827234946c383bf1e470ebc308842907dd3c760c188b089d705ec07680eb1a9e3564054826700c206e476c80dc89cf139c2a784ea877f361c09c8d2502a6))) (q (q (ReplayFast.packedGroup 6 0xcac03783bf10ae187c108425b84b60d5412f414f83720cac037814f1b0a1cb439483be8e5b06e40a78d85065601bc6b380671b061ca630f84271c61053e0dc8d67029e017c758414f865606e41028183077e22c4176806f0c3e1b2c6c78d6709ea00140a78d6310863604287c4231c610cae6b381b9000a35bc0bd85fd00ca0efc03887291b0a35dc0f0886f1d9e1fc44168897116e143c195872c8a1f00140f083bf0bfa06e41fa84231b021744287486f800a06e403283bf00e235dc0f087291b0a17f40bd83051b1e186c6c48d5904ce06d43f8882d112e38c40dc8005084639d46c047c38a960d3c3e1887690d31044642472d9c62001430d86171b1e362c367872d0b36189a421c3a50ba210446414729837201941df80050bfa210c6c783051aee078476e87f1105a225c0dc8729000a189c3678d871b150cae1d7832b0371215e4348d851ace0efc1d781b9000a35f442b8d6f02f617f40f282f91d9e1fc4416886f112e39d43158d810b96108c28e84b70a5a0cae27684f50656363a42bcdfd0372215c1df4e5b80e238c26fec0051afa35dc1df81830372029421188b11b020bb4449c5d1067b07dc1d086e1067a224c3174d8d80763212434c1b9077e001439488431b1e17e46c38d8b10d235bc6bb85ef83c217ba6c3c42700e222d630b8e3090d3109c42bc0711c59210e21383af0a0e0caa26dc5eb09b51f9e1cc8dfc8f87220c41341cf840a01bc0c18ea50c3209ec13e81ce8e5306e400285cf0ba236347788d808d9701bc102875e87af20b43f840d783ee035a1dfc1b902920efa0e7c1cf061e0d9a1dfcd8307ae0efc6b78d7703720014202817b0bf60784365888d11761f9c0da82671d611b2e0f0885687af06e41eb8d848bdf05ec13486cf1d390efe1df8d63000a360c2fd81b900de08143af8d8f0bde361420284f109122124423887b1152225445a87c30d960bb418987051acd1b2e0dc820500de1d7c6c78183000a073c30c8d8b0d961dbc312859b0e5117be0dc83d782b20efe6b180051b0617ec6be8d871b0a0efc6b781e51d1a396a1dfcd831b0e00146be8d85080a358c2fd83a70372060c0378e8d1ace03cc27983bf07c6363c42188470c3a22ec45488690f8614b438284b7098a130c1768d8d1b02073c2f783ad008a02941eb4e8d827a06e272dcd6709e63b2a726c6530b91381e01d8e751c2232121dfc3a7077d37fe78686289b1303ac0dc450f8a1e18a26c3c1550371168e41688b70b4534960c183150c3a072a644c84311761e9c042475f83061d7a38ec61b0e39321e03e8e30990b0e942e88ef29037381c1d143f3874e0fca268cc89190a12dc40d82c509a236320dcc1b91aed2a0e26583c1874a0f020dbc17b036d29761c0836688cf05ec31a82731e3506e66928467037126a60278026903320b43d8808c88cf001420e81f9011a00140fc841d0f6220b444b84670b2e143c31747af8306361a289c02d01110fce27983e287cb05ec78541b99b0a055c692800507ca0fd42898d85037207e46be83f30a0e14246c78d6705fa297477d832887e7349400283e5082a36041fa85131b0a06e40fc8c871ac605046be83af1ace0fcc1f8861b0c3e363c19482fd14b90fce002807d1e2e35bc40c8d8c87cb34946c281b90a26321c6b18d85000a07e45418d851e4e00b46c2800503f2016404487b1105a225c1f983e51b1d0fce016800503f2016404483af0c361ebc6b7807d07e50f96539800503f20f923d7c0050bfa1ebc43d87ef14b226a26c3c3131161353e2fe87c0990f05346c24a838a6e29ca52cc0771c4d29362e885f70d9e18a2289c5131b0926a63e08d589193225444ec87b0f5e0232289c5131b05215e370862c903f1bec2f78efc9007173c763475f8c3a1d7a289cd25000a10242fd81f90a261ec4416889708cf143c233451380ba001420481f9011200b47a4450f8dc20012233c62d000911961d7861f1c990fe603e8e2487cb00142fc8eec863f1ec475c86288373001431081570435048e75c87b081af1b5c314408b9d420222002cd8701ae18441d7808b07ea00141fc8d24800b048c77f8d8701ae18441d7808b07ea144c002812300b6361c06b8611075e022c1fa8c89190a0c146c783e51b0a104c6c085e506721b146bb81b9002201dc1eb83d51ab215e413384651d9a143c18f446588ce11946a78eeb1b121fb604182470d3b1ebc14f887b101113e603d869c800b00146bb43eb8c2208461d783ea800b361c06b8611075e022c1fa82111b1e13e46c280050a2737fc6b34005824605ec02d8607036e1fb445487c30fce22ec3d384f5000913e6091817b00b608446c78607036e1f9c45d87a71b0e13e4041421181160fd46c380d70c22048c02d817b0a26359c0dc80771ab2099c0d987e70fda22ec45487a70f860842289c3af00f6144c1f842118116048c02d8d8701ae18441d783f504210f966c380d70c220ebc1f2808a8247361c06b8611075e022c1fa81231add1efe2bc84e487f301c41f743eb87ea0fba1f2c3f50e3908461f584ed000b049400280828373035c04583f50fca361a091c07d07dd035e06b80551b060e9c6c381231a4a01b4037806b1ace35bc6ac817b0c120844306860f1b16363c139848b09f60c140dc4211824634941f28d870116360c1088e5b1b020fe40ac8d8487cb) (ReplayFast.packedGroup 6 0xf8473188451b8a2174642832a94e7377c6de81f714e5073e6ec8dcd039e028c04983f5027a364c0218dbb1a36345c21987e70bce367c0d58eb91b7a07740308e889d73073c6e283f5027a364c6ed8e6505b2378c6b285db00763aac41c8e8310d63a260758d60839f028c1fa813d1b26010c6dd8d1b1a2e17cc21781ab0352377c6ec837f0dc617ec0758d6100c612041f08849112a03b43178d5303ee07840548dbd1b3e397c0e78de0829339044478628827b03ac0a4813d1ad123b644a862e829303b46b0805f02f206246dd8d5304b600d412080a902923594079809f02a636f40f482c111da3a2275bc03d0bbe3aac1608eb190821e740c84eab89860f02752c7e51bbd39de3678e7684a7094c0d24e9d89e60ffc1f14e9b8dc637623f3c6130bce3cc40e681ab0fce06a274cc5f303553a26744818c9d2f17cc0d44e8d80e23c8a73bc8b51bc139ce0a28dc49aab17f46aa4e718bfa079c0da447780b6079c289447188e2154423b43d78c1201a4134847f07ad22de01d88b69cdb09fc30c8e2e915f09fc4574d599ab222e21f9c0f30241019e03383f29c231b547084e6b8dca1292731c03708a6356e252885b10b238747418d5a9cbf018c31a826d1e05397615682e09caf18740e64e43856a12ba71dc22f0b9137f67418dfc9c4707742d44e118b26129a6c0cd811171383630685e10dce19026bec1e11af9381e2288e788a5b130c29648b789860ef2030c061116d37f644688c09aab231c3718d549afb231c37186c11af9379632988769b23173c31548b9806e22e26c7c5db0781363626b8f089b17099c0da4d89808a17941ea4d8784ce22c26c2c60d0c8935fe30786449adb2bf408f8ade8e7b183c39e41e583ca35fc6b681e11ae9360e2cb8e86970713cc5c14d8190ba20f26bec88d0c5f18bc2cb862c806703cc01980a90f2d200626f88009aef01c471d4b3d942a2e2408f8b3c8a63164c2984d73888a02c2640cc7f1902158a6b7c3991c19359e1af832c9ac7114c7434d5b9d0e165c1f04d599c2223026aace9b1181353e46085d10076223c70e83c0990b112425248bd917a1fc2463c06104ce17f40da48c18ba218a21f8c61707e122f674b84a691771b8c36a8d9089d70e8427548b988a639e21ebc3d70fe122de435860904ce0f5a459c48108fe356a458c0dd1db206d21ebc84b07ae06d20f2c1e51af607746b941e583ca07dc6b548af8c320732456c61f07e122a630883f0913303543cb489780d23c62445c06b1c6104ee0ef813a9113016c769488588123b922f7c5fd0bdd035e2e680d688cf180423345d580d21752441c7551bc9200e202880290f7015c6a747758d921dd23e0c05b0f8121e603288ae90ef0eb477a452f80d214ba43ac3a71dcd16a603485a890e705e472b48718e9e39ca437c4971ce105ae0af816a82e305840b8417582c205d23aec7470eb9064e0bc8192831b05e40c6419182f206420b6c15f02d905be0af816e82d3057c0b443bd874a0ef21e1c3a5078520de198888482e705840b941b382f606ca1f1c3a707c506d60bd81b48ee31d243b843df874e0f7a416c4111b191f6e41b87da8f9f20dc3e7482591062092405c82d10151ec641687b08f3721ec3cd484990f621223dbc87b0f6d214645688508fe722b43f948139172204a411c8c110452036460880c909f23044274827918e209a40ac8c710291e66454879886fb22cc1be485d916621723d9c8bd0f650aae45d82aa8f2322ec3c8465191321942305c88b0c1516ae44485aa8a9721e42a5482b90ea152a413c8710a95209643b854a904721cc2a5437d90560df21a7c827069d203e412834e901b208c1a742ab901a0aaa3ccc80f0555003e3cc800e8f231e44007479b8f36003a435c60900d2215e24083e08c6b018c31a484380d23cb218dc40706350bae1d782ea9077060476144af8ea612ba0c7c5d9031d1fc60348eaa8ed31d3c3b447798b1a39aa3bbc1f11ced1dce1d68e5e8ed7184c72e40f982c603e2380c7530e0108ce0c282328ecf1d443b947658ea21dda0e6c1830399072e0c181ca835b06040d641ab830206aa0d3c181034d06a60c081a88393060c0e443d9875a0f6232dc7550cb51d8e3a787668b471d3c3b2451d8e9e1d8a1f8c3af07e10ade0c382b6834b06040d244d18e9e1daa1eac3ad07a90f4e1d683d287df01e479543ed873639b21dfc07d1c450cae1d68e4284bf018c0348d54826f0d7c1ad8324800b00146c183bf00c604da0a7c4ad0a2904de6c48d58800b0cac0a780050c3e06e40368e30800b06e40a78005028635f2002c5a31ade0cac1d781b9029e01b41f68779000a07942848d8504be053c0dc81371ac60cac1d7806d07da04ac1f785ad0b7a1444022851d07aa009c22284d08b4735bc19583af0372053c03683ed0ef200140f283ef0c2e362c2768e631b1e1e3c2d187f08e5b1044703425f9b02104412f47298b321a92195c1b9029e04dc0dc84271b0a0cac6b7861f000a108c6c083f5075e053c0368d6309863634435883a867b0c5c71e432b8372108c6c084271b0a0fd412fc0050bfa053c0dc81370286358c6be81e51c0d053e0dc832b00de359c12f80671b06187c7188005029e35f40dc8d6704be019c6c18d7707ea108c6c085d1067a359c12f80671b0606e419582ed01463c7212fc14f0372)) (q (ReplayFast.packedGroup 6 0x346c68b8233190a354c1298250990b17ec09e8d4b081200ac6428e94846706940d482d50b5e08cc1b34f4590ae3762643c3f50812321c6e64ecb8ba617dc36781491d4937860158057010d029e0538ddf1bc23d1c7a68ee1112a3d146f080a71bbe17dc765862c9ea307fc3d74f4d9e8a3b2c7a5c13d011a352a7a4c509083e22b27a3c6cf1b751b3601585f70d9a0c7e18f80869e8b029c6ef813d1a963d0e20d8dd89e8311247434f3f827a021c6a5425184a20d9a780c8c90c5139ce1ec80cd0359200e26f8ddb1006378a6ffc5f70d9a11fc6ff40df8bbe3aaa053c13d1a96037c6e68edb1bc2037c6e68dbb1d96029c6cf83d71bb1029e7808dc51bc2037c6e68601027a352c0538ecb1a36345c03a8f3f1b2600bc7394f3f80a2168279ec04f10013c066f080df1b9a180409e8d4b1d9600c4739ce9508fe3762351c3c11d0e15b4255845f10a220aa06fc0a71d96378409e8d4b1a36345c03b8dd901be000402c805b1ad2367c27c8ddb083202343d48e731c3a39046e286a31b261684024804d1aa63c046b246a39bb204f46a584f91bb610640c18077075e358c7968d531aca02bc35140df814e01dc1f58de11d9636ec09e8d4b01be359401680830f4e1b041f28d9f0f52390470e80a71bb201dc68d8d171ce637147808d531e5a3cee6c980490b413cb609e8d4b005a18442ef81911d5600ec1648ddb1b7a378c21282071dbd39ce03b8e4881bf029c6ec8077027a352c3f380df006238467248dc48fcf04f46a58419081e39cc6ed40df9b7637840538dd900ee3b2c09e8d4b010e1ea43d38e1d0d820f946cf87e701be354a3f3c7e7009a013c6c98d631b891f9e68d8d170fca10846e28d630d53364c2d0c2030fcd0f9630183e481bf03a4053cdbb1d96378409e8d4b1ac2015c13685a11b7a3c8c06f86c11d061ee43548d9f0c26081c79680dd014e02a46a98e111b9a01f478e81cd06220a241138f3b008e03442248dd90daa3c3404384a510ba1eaa79dcd610b4236f409e8d4b1bc236ec06f86c10d52367c1038e8300ae38446e68f1d05da184c03e83ef1ad223346b280f31e7304942768e2681bf16846de8f23027a352c02b8ecb01bd3cde09e8d4b081e3762791c13d1a9600a4017802d1b26359434cc20d0bce0b640d545a1827a352c6dd8ecb1bc21684018802d1b8a35940a28ddb0d321e9c0468ef58832376234cc13d1a961b0474186a91c22367c6e6807d1c91168609e8d4b1b76378413680571d963cac3d38e83114a38446e68f370d321b4c2d04e119dba18d2354c6030f811a9e1618f228d3336ec6f08ecb04da04f46a580571e561e9c3d588070e8a1a9c36086991b163bd46cf46a79d9604f46a580571b763cac6f08f370f5621741fa84251bb238446ed45a18d4e16843544f379bc23cb62428dd89e5704f40418d4a9e5301ec3f24f2788923c962ef8e869dd3180c0158ee89e4717740c84d638bbe358a767c60100563b3a790c4430cb53c6e15683269e33378c78bc5db0996022c1e04f0d827a352c20784031b8a3d146e64f0b8c22108476f4f038c06016c774c2731db3021c75381b49d9f11fc74a4ecb9bc204f46a58ecb1dd2377c7678f031aa6012476c4f039dd2377c0148011027a352c6dd81df03ea07ac6cf8dbd1b260fbc028804d1ad237146b28059010a1ea470e8dd91e0304f46a58ee71dfa373277fc611084a191277ec7e51bb2109422988b71bb52a0e5418de29d9f3b3c6c985e707ea074c09e8d4b1b76077c6cf8efb8c261912767c13d1d9e352a77ac07d0fc93bce21083d49dd304f47748d4a9ddb187c0e64ee983f236ea773c60100ba00ac23f8ee599120f8276ec13d1a963b6e2018dd89d93015c7644ecb827a352c7658ed99b263b3e0f58dba9d9704f46a58ecf1b7a3b2c6cf8ed383be36ea767c13d1a9607d46dd4ecb9bc236ec6ec81d3027a352c68d8d1703f2377c2f387e70356015403e807505b237346b08d65080600b4764cc890c69094e16a82529d8f1b8c20086289bff37fc1f04ea5806a090473f403b80760b040c84e9f80ca0be40db4e8d8be206aa73bc6131dbd32162408dd8827b055409e4a73855a0e64193413d814204f20e7c29f1d3e18ba09eca73039e01c409e8d93008632140d585ad1c6132166dd81cf00e23a346ef8e7714e632147528a711c62185c3764ec386fe3822752c1f703c236f46cf83431e393a3674681ce9d1303342384c85839e01c41fa8c851d4937d60868df4990b32146ed4d85825603e2539c13d1b26376c1078ddf14e6321620b8dd894e736ec0e78071014604f46c9820f1bbe39dc1008d9f03a618bc44686c1118e3a220e7c13d1b26376c6e68d851bbe101407681cf03a608046cf8e891b7601846ec41cf990a04f46c980431aa6073c0d5837f1d85073e6ed8dcd1b0a377c20285fb039e04f46c98dbb0be617c46e28de314e600dc78388391d06019c0a18d689d873214704825d1bb637346c28ddf080a073c09e8d93008636ec7638d9f1d863a22763c35b06be01bc0e481cd06860c9c2dd81291d693b0e0f08267148536166e68ddb1b0a0ffc6ec4d859d12376409e8d93041e179c0e78dcd01da12046dd8d530152397c6c28de0990b073c6e6813d1b26010c6ed8dbb01d603b46b08dd91aa6018c1ff8481190a377c1078eb98bce06a2642c5fb0dc6) (q (ReplayFast.packedGroup 6 0x378c7528dcd0bc6354c0ab8ddb1dea04f46a5802d1d56371419c804b0d8a376477984490ed7164c25444c59b76358400d8d9f027a352c0ef820d0bce00b402b80830f521e9c70e86c11b16165c2d286091b9a3bfc6ed84c501e635a403d87e507ea10847558dc4898b391c09e8d4b005a006c6cf817b1ac2015c3cb80a91aa601240d582b905b6040c2628de285e707ac2ee82c901061f7c0c842c5809a1a6200dc8ed1bbe006c09e8d4b1ac236ec053861900ae0b146b482f31b8a23d46de81f510ae364c3b583f5085610840468ddb1b9a37643d384f309023a0c1ef4857827a352c0fa85e500ae00bc42b82c11e560b0c6b287a71bc6051426f804f1d06376c78483f5084237346ec84f309020f7a47ac5e5027a352c053861900ae081c4d386431b2610840f58dcd1bb2120418842f391da377c00d813d1a9635846dd8057014e00c41798de30bb623d46de89a71b2607ac04187a91c3a39040c882c91aca05446ed84131e0d269e10385e71d1523d609e8d4b0062029c0fa8f2b0f52390435388f485e723b46ef801b1ac236ec0538619150636f464282031b26215c09e8d4b0062358402b8dbb014e186400d88ed1bbe269c04287a91c3a390464282031b26177c7438449150636f40fa8ea51aa639fc11a82c11aca0bcc023801901a1321605385e31d152a0e2f182071d15168610181aa85e723b46ef8d1b1a2e0bcc2ef8f3a85e70ae409e8d4b0062358402b8dbb014e186400d88ed1bbe269c04287a91c82387468d8d1707823a1c25b84491506376c7558d65008e16846c981eb1cfe08d41798110950723b46ef85e30036029c7458203040e364c6de82c1029a35924d3c5e307ea18fa42bc13d1a9607d4017805701061ea472086a71bc6178c3d38e830322165c2ef8dc51bb218fc09e8d4b00ae0fd421088571b990b1609e8d4b1b7623b46ef83ef1b7a07d400d8d61014e186416289a711eb364c2f388f4934f04f46a58057005e020c3d487a71c823a0c0c885970b96177c6e2863f08420fd47a28dcc858b23b46ef83ef1b7a006c05381351aca0b141608de31b26178c47ac2031d1523b625388939b7604f46a586a983f20aec04640bf9c3a04f46a5802b0c161ecc0d381ab046a014405f8dc5074a17441e080ff01fa23d43cb460b8b9617cc2f88a831b89144603c83131e61129e0538619027a321c6a54385809a17c416f81aa867f107c6c6430f810e3b8444a86e111810aee7708895034b1b84317401b827a352c6b08dbb0d8a006c0e981a5061e373420482ba861f029c30c807d0422074c36282bb91da0aea16bc5111c4d0aee0e98f4a84d7174c752423f8be601441ec41a583a61b1409e8d4b035e015c05386971a2a34646ef863d0c72080c1038dd91b2636f40bc802f07423cac3d487a70f561eb47708e1d1c823a0c403885d103a1a9c15282a31bc608dc120823f04d6354c0d28dc5074a103c2ef83c103223a1c25b82b90576113c225871b10521bd432885ab0c1612041ef84a70b0212ac2a541a5809620046b282c1067d006e362813d1a9635846dd80a70c32006c6ef8dd90d52073435688931b2607ac4d38dc501de0eb405385e51d52346c68b81a51b7a18643548f31061e073413e827b06ce0984791813d1a96060c02b804b1e1a021c3d5880710ba0a7c11a8c85095e118c16b8384990b17941ec8f090892108425284811b99269e09e8d4b03d606946de8f2300ae103c2ef80870f52387472083c10322269c0a58d64934f04f46a5840f1e5a03fc6e68481134d224e68d8d17027a168402480ee8d5306946de83ef1ad23c8c09e8d4b00ae004403e8dcd0806120418881eb1b26179c34c81ab010a359415c82db0f521eac0798de31c8e217408184a5096e132c22483d91b890c4609e8d4b08063c8c04387a71d060f7c279823382ae376a0d2c13d1a96029c30c805703ea0e841198019002201f46e68403090202343d487a70f561eb47208e83100e217440e83e105460a94252859704c208d422481cb05da0cdc15c81a51b263a940688d52846704f46a581f5014e186468d8d17039a098415188091dc23cac014802f0d51006e362813d1a96029c30c805703f2006c18882331b2600bc7a38dcd1c620fd47a94233814e186479882ed027a352c11980511b8a10544494233814e18640e682610d8a04f46a581f90466373471883f504a50c46362813d1a9601f46e6840904a723b4046423383f210242fd808d0f563b844038895053e18a411a85cb0351006e09e8d4b03f21b14053861900ae346c68b8dbd0466072c78e8f3104fa09ec6e6801b00223d1c6c98c8506ce0b4415b85b1035508ce6de813d1a9607e436280a70c32015c68d8d1705da0c4c188830f1ad208cc130827b03860d9c12980291eaa364c0248051009a354c6e28d6501520e9420a85d101e6021c3d48ee10f2e22542d386289eab00a409e8d4b03f2174c7a38dcd1c4e38c427683f5010e1ea43d38e41119a3a946a980470e0a3592129cdbd027a352c0fc8057190a373471883f504a6364c0178f53810e23b677088ec84a704f46a5825305aa354c0d28de1046a1a727a6c807053d321609e8d4b00ae3d1c6c98253190a354a7a3c5fb08123d1a119c30f0622029c30c813d1a96015c0e68019002201f46e684090bf608cc6c98f47805e09462e9831e8467) (ReplayFast.packedGroup 6 0x9bc71384ed116a04f46a584d31b3e016c262802d0042371407b8ddf084a37646ed808909861eb443685930a5503de09e8d4b014e09bc2698d9f00b6131405f85371bb502fe01685131d4221a2010c101001a3734053826f116a04f46a584d31b3e016c26284211bbe144c77088950c5e3a6c6dd400d8202029c13784d31b3e04f46a5800d1bbe179c05f8d65005a0c0c01080f705b60b546f180f9035208cc1128dc5075a392c75a80af04b908ce09e8d4b005a016c262808a81f304f46a5802d00b613140288f171b8903de07b8d69060604f46a580bf1aca00b40068ddf0bce0f6c053826f09a6367c02d84c5035601446e28f19014e183409e8edf028e10d207bc303027a352c05f8d65005a029c13784d31b3e182402d84c501121e9c741806704650086181813d1a9602fc6b2802d001a377c2f380a70c1a09bc2698d9f0c1204040c0805b098a346c68b801303560b4416d82d51bc600846b480f9096202243d487a71c3a3a0c11280671b8a376c2158f088043009401080f70e02172432c836705020392181c13d1a9602fc6b2802d014e09bc2698d9f0c1204046de888904c2193c053826f09a6367c304813d1a96016c05f8d65005a131404487a71d060f8c27686c110860bb4181810102650c462f38102844b132c6c741038856191205fc00d1bbe029c080813d1a9609bc2698d9f00b613140268699060603d405f87a70206022205fc0f5014e09bc2698d9f0c1204f46a5805b098a1b04741884307c60bb42768132801b04f46a584c5044a00346b2804d070a0b646f181ab0b9e1102006c225014e09bc2698d9f0c120e9c09e8d4b00b6131401680890f521e9c74187f107c6003416d8de30b9e2212006c589027a352c0168e1d0c16029c13784d31b3e016c26280d30d2e345468c81ab00a201246e28d530ba20f0445c80bf095600341884225814e09bc2698d9f0c12040409e8d4b00b613146de8303044a3594016808911121e9c13086c11d06210c1f182ed09da11f4010813288fb0394137422582021314137813d1a960e1407a8de30b9e2214081c031005637146a980af1c950406137807300ee373409e8d4b0202377c2048303014e134c6cf86091ad2016c2628dd909920b646b2802d01121e9c36081b501e6210c1c8813d1a961024262805b05b2359401680890f4e3a0c3f8847d0f52391c16d8de30572040c25f8224899304f46a5826f00ee37340808ddf002213140d585cb088317cc6e280311109089609e8d4b081218241d3805b02f6131413780d3014e1a5c68a8d1905720b6416d8d651bc600b42e780890f521e9c7708e470f2e1b047418895020606d43f88ec70992089423c82790f4a152a188ce1d00b605ec01885d10f2e0f0474384410ada12443d0882a8607029c13784d31b3e18246b4813d1a96016c2858dbc8203029c13784d31b3e01dc6e6860900e635a409e8d4b00b618342f381011b7a19141fa850a820300442f381a9046a09bc0398d6903560ae4053860d09a6367c03b8dcd0c1204f46a5805b098a345468c8f23058a0b6c6b28de301e63a2c32286c507ea37646dd808906221ea43d387ab08fa11e472386c1100e040c0808843036a0a9426484bf06da0bfc18182630f85131613780a703a6134c2628d9e89a701d445744c5827a3b4c6a5426f898a052c262813504dd09c62fe8e7484df36f4137813d1a96358402b801b1b3e35a417c813b1b7509be1378f371b8909be262801b1b3e04f46a58d6100ae345468c804f09a61f9c26e8ddb028a377c4008d93005e215c2e9802f0bfa015c3d487a71c821b04439819110f639c40db82a906e209bc13886650fea0932400c01b1b3e131402787e709ba376c0a28ddf09ae35842f9823f067e3c242248dcd07ea37644358481108a217436f84a48fcf131400d8d9f027a352c0ec81e303ce364c6de86991bbd137626288011bbe37643f384dc900304f46a5841d09bb3d2c00d8d9f027a352c6b087a70d8213746ef887b1b7513763d6886d0f4e3a0c262804f0036367c6b080a70c1a17946ec87e710d637342108f09096e38fc76644d3898a013c00d8d9f1ac204f46a584d31bbe079c2fe88991002378c2e784dd1bb610746f081230c5513762698ddf098a013c44c88011bc6006c6cf85fd027a352c0f38d6109ae3c242f98d9315061fa426e4a83827a352c0158e410d4e05446de489987ea006c6cf813d1a9635842698ddf0bfa079c6f087a70d8213763e08dba89a713140a28ddb027a352c2698dcd080e3584015801b1b3e015c6ec8c8910d5134e2f284c5028a029c306804f08423c2426984dd0ab21f94766807b0a31137626285e5009e108478484dd1de602cc23944c58036367c09e8d4b1ac2015c6b2802d098a36f40f180830f520fcc70e8d691132165c30485fd1b9a377c03d84f91bb638444d3c02d08263aaa44ccd61027a352c02b801b1b3e359401684c51b7a078c04187a70d82362c6dd43f38f4e233436087a902f63a7c17c80f30b4a06cc44c83f291db0b040c644c59aca13146ef88ed1b7523d62848e2691db006c6cf813d1a96079c0168d6100ae231c3f78ee110af3d0c04344c58036367c09e8d4b098a364c0ec802d1ac2015c041801b1b3e04f46a584c51b2607640168d6100ae1ea43d387ab1c3a3904360885d1b76362c17985970c12))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc1424861873a38ca383c707059d215e0988326901f17b40d44279901e09e2415c079039120962f681a6901f1f643ff4803836209d2400c1bb05090b361a682370599117e21f845e8ff7070c75e47f58e6a1ce43f3c67b0f4b19bc2e446598192196237ec227073a0a2235fc19505c11a66309863e8cb30314013464f832a084a31dc55908e518b62f58f088c3710fc22c460b902e1f522f9c6b3073a0a142eac075051116a60ec8d9a8a571f3c43044df832a0b8a26ec4ad0a2d13160d88308888310fc248433b80ea009a19bc67f1c3d0afe34080cd04b90a0671b849084df186c7664253857e093a0b7c3710ada02f407f816e846721443e5421183760a0a09ec05b080e18240448e9107c504062ef8ea481ef07a475240f580ae020a078c03b014f1f7c046400d84de04f46a584c5042203dc07a800d04a608cc6dd400d801a359412980f10bbe17746e28f3d1bc50036053826f01e200846e6800d02020a046de82071b3e182407b80f50422131409e8d4b010e1e9c74183e3027e055c6b484f31bb50a0607b8253031203d4053826f04220034262813d1a960b0404487ad103a0a041d08dba85030cbc19b82ed0992084a129c0a704de03c40108dcd027a352c76d8101001a364c1068dbd027a352c053826f01e200846e682031b3e182407a8211098a110444487a704c21b04741828081eb029c13780f100423734080800d027a352c014802f006200b40158f231b2637146b28d531b7a060410183ad028a02bc76e8d9f1bb617546b480731bed03c607883f5098a3d2a078c10101e210846e6800d098a09bc09e8d4b0f4e1b04129802f005a00ac7918d931aca354c6de8203015e367c2d48d6900e603d47254253820203c42108dcd0f4e1b0426e8e831bb210ac6ed83f504220034262826f067636f41038d9f0c12210c74e825289bb0844262826f014e098413f8d9f096318240da433b820203c43d38e830d8210846e6800d0c7a0fd410880a70c1a131413786bd0d7e16fc32c833b1b26080c2588d9e867704f408080f1065e1eb440e87a91c82003431d84c504de029c68d8d1703121a9c1098de309920bb41cd84dd09be3594160833a89bb1c6c38a82ad14b912c630482818b52210c129c3e304a635a2078cdbb027a352c262821107ea371401880f11b26177c25382811aa5129e7518ea481e337140788dcd027a352c0188101001a0fd410884c504de080c10684411b3e36f43d386090d823a0c74f81b5036e0f8c6b4826104a70bb427684be81e304f46a5803102020fd410880a70c1a09bc1d78077084a11047138ddb1bb21ea43d384ed1c3a390436088cd04a6364c0788d69094e354c77e81351ac9129e080800d0406367c0c0813d1a9600c410884c504de0124057802701ea35940728eab04c2165c0da40f1820200341068dbd0406367c0c0813d1a9600c41d28211098a09bc43c82f919063a1c0928d6508a603c40268db71aa5094e09e8d4b0062376c1fa8f071bc60404006863d0c76131413780a70bbe358c0c88eab0782354c15c8d65096e02bc38d80470b8e1bf470780270b2203d428c4211814e0404306826f027a352c02a805900b601746b48d9f1b9a09fc1df81311c4d0406262813d1a96377c080805b1b3e129c1294101820237346ef80a70c2e09bc03b82111125094e6dd8e9b04a504060808d931bbe04f46a583db096200a4018802d005637146b28d530be6182c26e852b1e12054421d460b9bbe04f46a58409098a2322295c4c509ae200a26ec1011b260034137813d043201d405785f3075a06040138105020e39ca264c0751cd912fe039864f026512c609e8d4b1bbe10242208ee1112a36ec6ef813d1a9610242fd84c51bb21b8c316447d8ba600bc3d487a71c821b0443981911ce20dc410f80f885ab00bc751826a820304f46a581011b9a01746ef84c51b763a6c7a3410184de0b54080444f84fe0392220c4c51e7d0c0e02c808685ab377c053861704de01dc108813d1a9600bc0c4800d098a36ec135821b042e1f8c7368ee10626021c02c8d6881f317f402d8e7101f206da006c00d1b7503e6154839104f21ff4407400d81ee04f46a580a704de134c6cf805b098a00346c9802f010e1ea472080f900420a046a98ea504d6177c6ef84211b890b462fe85d30dc618a207cc2d11b9a0b5407c80a704de134c6cf860901ee04f46a5800d1b2600bc02d84c501a61a5c68a8d191d2a021c3d487a71c3a39043608e831cfe064442181b507c60dc41548391043e16241a7880d0ff609e41498f471bbe10ac6ec8dc508f23a1c1e0844f0956209216ac0f9001a364c2e98ddf0bbe371421582d19bb637642c9800d1b26131413780e91b76096c6a9824114790a06074826e81f300346c980a701f2377c30682810bba3b7c6f14281814e36ec13784d31b3e04f46a5805b098a03dc0068d93005e08ce04387a91c823a94080c0e91aa503e60068d93014e09bc2698d9f027a352c02d84c51bb203e407b84c50dbe29c207cc6c51e8d03de13780a707ea008476e8dcc804301dc45a400d814e04f46a58101001a0fd445a8edb1b9900360108d65070a378c09e8d4b014e09bc2698d9f00b600346e68101116a03dc6ef85cf0bfa1314464862a81ef131409e8d4b084210946e28ddb0062022c7834021820200346e680a70c2e) (ReplayFast.packedGroup 6 0x2a4c42480e51bbd2126549855b06ba073430e877b158a1a8455c45bb848e2ffc2dd8c9b039a187c3098cd519b6017420485cd03f21b3466b45bb84d2077c51640d78d920134021816502c6392c01481d3033616ec123884917fe035c64d891184d2180c02d829f1d1e06d206bc1d302ca058c72581ff0406330c66d85f711ae232406b48d78836335a424c24708ae175c3ba8a93135a2a744508269107e3a1c1e180ff18a22fcc101841518b916ee0e986c90c9a010c0b281631c9630845f785d7033e306c1018c290bee363a0cfc16504d2180c02d81b50fd6229c35280e51826121461240bb86ae0d8c12e856102c60d742aa8165017616ec0c081891c96113448a802708ea0ebc0cf8849048e36f46168c211846306c6db82850d9209a46148933041e18f45f783fd124921261d785550ac211d41b1835d1856344466e8ceb10920a146528269125202f446b48498c0200dc0e982010406302c68483fd00ba021c36781231181067e1ab836304ba16ec0b281630aaa158472584750cbe24441ab836304ba15542b0816502c616ec72584750302009c48a818901760d746de8285033d16ee05d835706c609740b1835d02ca245c4248d930cbe16ec1428183004e0eb418783ad122330ac6ed8cdc8b77364c0b181651b3e37dc0cf8d11191e09a401a8ca50306009c2dd8911039a34240e98dd8833f367c0b280e502c605946ef8183004e0eb40cf4df79b3e05946168de384da03946094d939bc6364c6154849922e02ec1ab836304ba15840b1835d0aaa059423a83ad004e060c1428dcd1bbe367c6f188491855378e1208247191d377e6ef826d04ce329a6efc5610ab615542af8c3904d2312a6e6c16501c9245e05d835706c609742b0816306ba15540b28cbb183a32f463c8917049611d41d6802703060a1464b8d9f04e637160728c3a81770d5c1b1825d0ac2155405d8cbb183a2454239891798f2092c32f84551965245660e8cbb06ae0d8c12e856102c615540b281811c9611340138475195e074c1d784570bae00dc6588915129e3a1c051884117f61ec46e6491587f60ff465c820f17f5237e64d8267187d212660d8c131832099c1218d9e889b058c0b28848817711341ab836304ba15840b1855502ca02ec121824718320604725802708ea30841d785b3184606a41878c250dba0fdc4b0894f014618f421b48d382ca03941308ed8909306a40c085b3004d02ee1ab836304ba113405d85550ac211d4187865f82c6059448a8917004d0c3e187845508a23082187cc2508ae335a0cfc91b122e237c06c8c3f08ae304a05dc44d06ae0d8c12e830f0ac2058c2aa8165075a392c01385bd123221242398915085e23ac42a80a311d60fd446985c30b7a171c0b18165033e247432f8499184a300c0028ce501763712217c909085e370e6e181d503d62fe26e1cc7703be2fda484c90903da078463b4909991a0754651484982ca058c1d680270b6a15842aa8dc2889b0d5c1b1825d061e15840b1855502ca30ac652844d004e06042da8c8f04820754475884919ba24644848dc388e60f52484c35706c609742b08555121211cc48a49098b8616f42e3816302ca028c0cf891d093233da42ace310846108410b484986ae0d8c12e8181191e30ac12085610aaa0ed423a8ddb122911361ab836304ba0c3c6528c2b0d2e05941d683af19ba33ac01b860900d2113464782410bbe075473f88490fb9113665283af19d601a430483ad19ba00dc2d981650352074c2268d09041e302c1fe80870f4e21263608d8b092306d478f8c46889b074c65283af19d601a430483ad19ba00dc5f5836302ba0d741fd85d11b8620fc42483c11d0e22e41f083e30ada113425585891046215424880d304ce0a0c46b80bd1211370e30488951d8e33da187c56102c615540b28183004e0eb41d785b308ea370c6158cdd19d600dc6ef8c8f0352074c10082031816342420a805d0bf60c3a6efc3ad19ba090448b8ddb88a633da6ecc3ad19ba177c1208037075e33ac477820918160ff46e24911875e33ac1d68cdd07f607b4439891111de1f8c0518ee11816373602e80869b8715542b083ad08ea36f42aa8561075a11d412189171b8630842288c249b870eb46e14dc580ba129a313ce41111e189a6dec5b3075e0eb46de8247122e370e22b845519ad36f66108c231832175c0d481d30402080c5f78c290062105402e86d71b7717ec18f4db7985a30ac2e6835706c6097460e816306ba059460d828504d2367c1218c190302392c0138c21075e308c03483fb0bdd367e0b181651212241c0134d93848630626c7c16502c6392c610804317de105478048718af60e044384d8d85b6069a6b4c0bd02d935960dd83450431067e31e82170302009c0cf85c89ac319b433c85c89aa70ecc1d785169a97125c2b380bd02da08cc6434d1b8bd617a427046578cae158a68cc18503060a0a449c2df112534561168288990f159c22f4c858cee19ac2e44c838e1a1c442e44a838b7216b438d4a71887a10d43088e2694bb19f423a4a138b0a161c50948af9b86351c1fe8dc8913306ec143424d86d60a4412648938be206b22a2c1bd0425112e1a281c104250a2e2a2844b09990a1e145835b050d093610f824c9113197470f48858cfa11b243cc4ab104d215e35988608e771cec42b48698376)) (q (ReplayFast.packedGroup 6 0x1a7e06a80bb00521a7c2ec81eb1d4a1f8c770877500ba020a3bac77503d6176475287e1113e091c040802911060fd4077802119ca33bc36e84551155220e0f585d91d4a1f8c77087e11c42091c2538de1000e030422a830f1886339421080208eeb1dd4123835706c609742b0855508e62b0a426c84d19ca1064673484d8806101c679477583d617640148455061e1dd41fa8421094e0174672477588aa11240f585d91d4a1f8c770877309aa33cc04680f5080e310c0108ce48d3f0354123835706c609742b081630aaa059434f87751c9611d43f6c30f15851ede4d685550abe03fc55d853909c51dd6123808106ae0d8c12e85610aaa1dd4239800501de1b74560863d00422acc2018c7e8eeb1154002469f8d3e091c040835706c609742b085550eea370c239800508aa28d23bac24701760d5c1b1825d0ac2058c2aa855f02ca392c02685e708ea1dd43db8d8d09d21fb40ef8c9b18a232a422b880b89962aea3f6c30f14691ede1238c991986077c48b4775848e07d41d08a308db7134c077469f81aa067c286c165089d0f0e2df87b4833f020407740d786c2157c3af86da81ab02ec00a801706ae0d8c12e85610ab60d742aa83610abe220c06a828501ae074c0cf81eb03f207d432683c31922342c2868cce8c9b0d842af8c191852307c286c5e70c261d7c3f643c38aaa158405d855b0abe220c1b1835d01aa0a1406b81d3033e07ac0fc81f50a1a11d436482890052005400b835704ba091c326869f061e184c2ad855f078631f46618cd50bce3d443af8e251dfe14621e1c24713fa26b4364815d0bae1dd445088a30f6e20fc40583c31d0e199c1fa8e3117cd1a7e66d84570dda2b02326c64d19b6175c3ba845707fa228441f8e868c9b18041d382470c9a184c34f8c7b1986179c2eb877508ae172444d89130dea1e4a34fc61306c2157c1f7875f0d3e179c3f6c5c90db73634380469f8ab60f6c2af851f18fa318c64a845709f62af2286c015002e0d842af80511832323463d86130bca1d7c2e487011dbe3c2c1fa8c7f1dce00120cfc0d703a60d8c1ae80d5050a0a242aa855b0ac2157c44180bb002a005c1ab825d06c2067c2868bef048e1a7c1da82eb03da07a46048bfd0c2617941f7875f0b922fd460887011dbe3c2c2158c010a2e300c27d847f158d1a7e2868bef048e2f841ab836304ba02ec1ae80d50512067c36480290ac205742aa847517fe175c3ba84571142228c4d689fd0f6e20fc40583c30ccf15c4069826101820a8455c80ad071a0db42c681750fa6381441184bd02d514361b1835d01aa0efe0758288833f03ac60640d786c6035413080bb06ae097406b8029033e1b241df8bef008a010c6108d931832175c14f8e7f1c8220121dfc6c9048e0a7c402850d1c821dd40c782eb85d601440228bf685d72ffc0218c7c833f15842aa8c2d181a091c0228475033e337a06bc36306ba0354142828904c202ec01482eb1b26035c2ec8e7f0fc2201c36d829e85d70d8c1ae80d5050a0a2405d835704ba15840b1855502ca392c23a816502c6392c130802905d61a7c36486670fda30841fe83be8ccf1b240b281631c96021c3d487ab1c3a201c333469f84c230b466f824708ae28d41018d0b0dae10540e742eb82ca058c725800705d602343d487ab1c3a1ecc403869f185a213466f469f8d92199e14f8247063f30842eb830f1d0d0bae02e83f5077e0c7c1758cec877f0fd41758c22863f1b24123829f100a14343ba8cd505d7187c17540d7805215842ad85550abe364c64886c9063e0a7c4048ee1011a020c1fa805d1219035605d835706c6097406b8d9301aa1b2449283bf17ee199c34f891118ed1a7e06b8925077e199c5fb835706c6097405d80d50d92364c0148165063e38bc49987ab100e245434f4933811a00a42b0855b0aaa157c1fa808300ba01646408c63026222b2486c2eb19010c7e2fa861f0c2631fc646805d0b9a102418f469f81ca30da333cbf703a6370c0fc81cd0c2632321dfc92501ae0efc0e98dc303d607b40e6861318110efe1df835706c6097405d80d701aa19346c986c90bb2063c3f0889f0cce1154403891502ca039462143bf924a0d5c1b1825d0176035c06a8d930aaa156c2b0855f110600a460c8bef0bb207ac73f87dd0d8224cc1df8c1b00b60f921dfc64d0d9230642ec802903d639fc3f0889f0cce390444787dd119a0efc6148613040e38bc1878c1f183205e400a801706ae0d8402785e5182a0b842e482c10dea243454787930bfe1a7c618873515450efe2fb862907ea1054204841d1842308c613804f1e9222b41df8c15182e13b417680590e0924ce1ab836304ba05946f18a2c924b025c05d491584da0a7a0cfc457013228d206acd930ac215546168c91122a0354606804508ea337c22b8a3503da07540cf40d5985a00a40f5818f0fc2388406a491788ae28d206acc2d0ac2155406a4915985a00a42b0855503a6063c3f08e2101ab11cc67c84550ac2156c2aa855f02ca2a4c4fe80c101aa21260728c4a81af0d5c1b1825d0ac2058c2aa81651c9611d406b8cdf185a16ee22b82471585067e6538d0b0c26073206bc5550ac205940b18e4b08ea02ec021835706c6097432686c901ae16ec6108bef0bae067c60d81cd0bea184c61481f91b1d067e0ef819e8b77059412385bb08ae) (ReplayFast.packedGroup 6 0x325c6338e2507ce04c479840d780862fec01480d707ea10541fe80d581aa32e206bce8710821ec4042805d00b601646588c9708ca319a006c5550ac20ed423a8009183a32ec22b85d7017600a41ab836304ba0034021804d17f6035c0c98cad063e2a740cd8a3503f6078c65c8c970c260f345598e8710821ec4248842519620174042449198a60ed42aa855f0b9a32da1e6c3f51dbd0c7e62989ad076a15542af87b701fe2acc55d841507fa138c29a8cb9115232c20c9c0d70be2314c1da82db1b1a2a7410687b71972105455940d798a60ed42aa855f197e13a4405400d8aaa15841da84750012307465d8457017600a41ab836304ba0034029814b17f631e422b85d7195a07bc0c78a350fc6086c41f8e8707ea0ff406ac7e51961003663c804118a600341608153195900361ab83610325002605d835706c609742b0855501aa30ac18f847519ba002460580431b26003404d8ceb19ee114c1fb8ab2801b035405d80091816003404d88b4801b035405d80091816010c647835706c6097418f8cdd185600a406b800d079a34242068cf6879b035405d80091816010c647835706c6097418f8cdd1856035c014866681af0d8c1ae81d303aa07b46528d090c260734214888b0511003608087e3107e0f32004c0d506ae0d8c12e80bb063e33746158029002a005c3348c8f009a002468481f9082a003424880d71a2112466e6827f1146329206bc6cf0bee356467b400d81aa0d5c1b1825d01760c7c66e8017002a00a46158669191e01340048d09082a07e46238de10f52387445c8cf6801333743348c8f001a00241fa83fd0fca33aa006c5e70ac20d8c1ae81d303be07d46528ccd0c26073406b85c90cb6134c3da400999ba19a464785e718be16ec3d487a70f5a387472386c1103a08946898009001a33ac2488ca50406184c0d38d8d1e620ae4666875985da3aba34fcf4f0c8112460b286090f821242006c5e70c221a7c21282f70c8a0034101820d194a1e3c666469f98be33746808ddb116d00262f3800900ba016c02c8ceb194a31c410184f9034e340415c87c68b7716ec2e580871a0231c402e84f919d519a60f581010fc63b8434f8d090cd233ac02e83fd010d1a7e0f581010fc63b8420a8de1010e3b2c623805b1a22373413f8ca48cd307ac333c1010fc620fc1f583cd9ac633da18fcc2b00520144022804f1b26323c6058c5f03d60c7c1e685bb1a02172c63886671a120234041840900b633ac7a48ca48ccf00a42e58c7109f233ac02e8087080633da2e5c059010516ee046841919ed0f3661581eb0f521e9c3d58e410d823a0c4038e7f031a09ac47685970b96177415c8d09199a344c2dd8d01079a33ac7858339040e1b14652829f00b6362c1308dcd188d16ee1ab84d507a61da434a43cd80ba101c18d8a3307c6345c1a284ed1e250c7e0228c0b00a2323c0f58029079a0f2c18f87a90f4e39047418e7f031a09ac2ee82b91a12344c210842b19d6340418d871b0df6345a18fc3f501190c3e1ab8361135a2aec51a80ff153a0d1c17040d58176025c06a4193953a054c17040d581aa0d5c1b1825d01760c7c0c9869e85d702a40604193980e091c1ab836304ba15842aa8473180611542c98abe81ab0d5c1b1825d0176035418f869f048e00a42b08555061e11cc60186dd08aa03bc2dd82eb17fe17640278bf30cce2acc010819318021f84200889f181219a43b984d50eb2303a333c5d90856107c6048c0103da17ec7638e45031d16ee123845513fa26b436e8be102ba05942eb85bb07ea3a1c41e8e21100e03943338539157516ee559802107ee30020c9c5d90312091c0c7819303a6370c0f682c90c32302476f8c0e861f1a7c2b08555008a11d42dd82eb008a010462b8247061e026451a81ed01361fb466d45bb8aaa158402284750b751fb6022804300821fb4306809d1dbd1fb64d683570aaa0d842af82e909d22a7407f8aba8d3f15842aa8bef008a010c23a8d930fd9173627184c315750f0e2f1863e863f035405d80290d3e0c7c6118617078630a436b85cd03f220644928e411c62223c1fa862e903307e4014816302ca392c6108415184a381c326c81910810f0e06a869f063e308c30b80bb0052058c0b28c250dba0f0c7258c21061e175c2078e87107a21742548e31084a164c61343c38d3e309436e8081017600a46c98c190bb207ac4558924863f1a7c06a80bb005224cc4868c290c1a0f0c18f840318490c7e014805d010e1ea470e8e41063e30642ec8924863f00a40b181651c960c7a1e1cc290176005400b835706c609741ae81d303be07ac0fa8c1b183219340e685e7078524ce0148c250806245a492cd931cfe306248bc05d02ca039413f8c1b1227077c488c60911a5243602e86d70b9a07e42048dba8eeb336c64d81f911451a7e34f8247010202ec3ba8455061e33d402886d703f2001413588ab8fc2201c450c29f04c2373407747758eea15842aa84730d3e020406a80bb00520d5c1b1825d02ca03bc4508cf519ca07e401083f501ca09fc64f88a380b617f446948a1848e2282441c3f50836008467447758ac21554239869f048e02ec1ab836304ba1dd444188a18dba226e3798ac0910701741ed808102c6059467a86d703f23d1c20480051566392c21b477580ba11541878cf500a21b5c0fc8f470009))) (q (q (ReplayFast.packedGroup 6 0x32ca005c00d197203e465b8c1d001601140218041195e31e46298cb3117221043ce877700a70564656400b801a32e407c8475047a00a465b8c1d17f6002c04383c300a632b223ac5d10ba632bc0288c7880a71ea47208e1d005212246608475092232bc029804d18a6089465f86fb05b61c6a029c15100a512460148051009e31e4629819105720b246da8cbe88eb390470e8029096e0f04657805118f211d40c844899dc22254232c5f90c55115e0d0825687871ea47208e1d049232bc45c8cb2849301440278c790eee314a005c16300ba016c02c8cb1192e319c7a4850902660c846578cb31982114c2fc800a847b03e40148cb7001a32e460e80090bd617b42f48caf197e08f412483c300a50f3602e805b00b232c464b87af18cd0f0e65c8bfb082a31e41e187e30d4e054465643c3907e0f32124ccbf18f232bc1ab855506c2157c0208c5309d20ba426582c90132295a11ecc7903e207cc656815917f503e607c8cb68207058c0b285c51d7503e60068cb917ca3074004836302c605741ab81651966040c0138181030616d42e1825718f2325c01a85d30bfa076c1e1845708ca18a4447888d112a39043608ee11cfe0644124823d08ea18b4216841f17f632c47678de101f111d626b84d518a60b2465f4465830231e42da835706c20fd478484d709aa314c1748cbf059224ea22bc00d19721b7c65943c3996630742b08555195e11bc2068d590d8a1a3a081ccb3001a32e460e85610aaa0eb41d78caf08de32c42068453129e10dc36f88b9107a2174229840d01d612942408c3a801b15840b1855502ca00340818027075a32cc2378c1d075a32bc2298966831f0f0c3b1410388ae32dc1ab83630302095c2e18183001a00242f08c1d0ac2156c1ae85551966040c657846f08a61a3c3738cbd050a38cc49389690d422572081c18118f200d405d81450856314c0818183192e074c0c7809f17f5115e659859313090f366b18cb2862f060c64b80690c12060463c81630d823a0c033848907c6319c66084ed02660c5c1768cad03ae210a05dc16302ca1952006c00d195e02ec60e8cb31d02114c6598cb702ab164c5d140bb82aa2fec05d81d3001a32bc60e80091966103c1e68425196201741f3c3e71c1a32f21f3c47f0da2398a1e6c155001202ec0e985e101de191418fc36306ba0594306861306070a140724155801a0c0c0aa8cb6860732bc0208c53183a15542af85210986138c6598e8108a6102c04d8b7e8273130c53b40bb817632dc0068caf183a04e45fd84131966114c1818c530c9a22da181c4130052013463c864d1ac504e60068caf017632dc0208c530986157c2aa84e3183a32cc7408453013229da05dc00d195e30741b1835d017618343098611197a325c1428cb102722fec2188cb31d02114c1fb809914d504e6034816507fa3ba46e240bb801a32bc0148009183a0d8c1ab80bb008201345fd825718f204e465e8cb3081e3b3c6b18cb1108213e43d8830318cd0bde1fa842519623b3c65941398bc215842aa86e70ca6035e237868e8177003465780290012178460e8c5301761b9c32982f707ea10942188cb119663a045fd805300ba114c34780870342065c3d48a55134a387407f83bc8177314c0068caf005200242f08c1d197a02ec0218bfb1966103c7678cb1084a191409c8203192d02ee0068053086200242f080990c89003601480090bc230741b183570ab60d741b08051008a013c12b8c7917f6314c00680bb0856035c659818f192e0bdc31f8e330c8a081c65682e105820c7c26a86950cfa1dca18fc3570aaa1d8c58c8b2f0efe2cc217bc5e103a31b9c31f418f80b604e4658860908063a5424088d3187504e602d84f911520bdc63384ed198203cc2e583050272049206bcc5317f6184c308860f192e32c466081d118ce051c6608c9718a631e41ab835d06c232b41708213064a0b0417d8a5081ab058c1ae83610266051c19240bb808a2fec0148cb701aa02ec30986110c1e325c6588cc109e204f206ac04517f617841fa83c9084232cc6588ee70e5632f205dc04517f632dc6598419011a1eac42e8cb3196e005400b83570ab60d742aa859313a62adc05e8b5309521e0c36286d10f122e3c65e8b8d0a0a1ad47338764801b156c2af81d303de07646568c970ebe0fbc3098f311982319c1768059020632dc28c84f50e0a386c423831b19621084454400986c60d5c12e80bb001232ec60e800d195e01440228c7917f6035406b81d303e6076465c8c970bca10ac77d40d786ae0d8c12e80bb001232ec60e800d195e03540288c79049601145fd8029031e1f843f18e211dc2035c65c8cb308aa106c0608007010d035e028804f0856307465d8c790496314c1ab836304ba15842aa836108e632cc3b9845509aa32fc17482c9153903560228bfb196e035c1fa8407083a03520c9c7df0105035e0228bfb009e314c65b805118f2092c2ad855f0326074c0f981ef03b2035c65c8cad192e1d7c1f78613198214646338f3109ea26bc56680ff06862a7a0c9c0a7031d035e0228bfb00a231e402785550abe0f2c2728a3303e6076465c8e77192d00360048c1d197602ec01485610aaa157c1da85d708ae11d4006824b18f2010c0268bfb18a6035c65b84e30826269c261884116fe1ec4046808503a6017402d80591962) (ReplayFast.packedGroup 6 0x1902189c2030c81050e60083fb17fd014e0a1805307ea0c4c601840100423002189c05302860fd420d8409004233920a1c05302c605940a18e4b0493092420a88d68493300c2068bfe8287014c0058143083a07e420a841b0812335c6798c251dd633e40028ce50d9e090413587e10fc6201c770829f04d2327c7a481a58b9631b20a1cbef181a2fdc36785f70ba607b4313826a814f340c5268cd880a7002c0d281f900a600240538c27184a1b8c18a83c31832174c0468ee1112a18a42fa85f90492050a053c00b034a029c18986e1062d0c4e2b0855502ca058c0538e4b08de00242f681a50016108c0fc83130ca61a3c11a808d0f56201c37088a1001510ce1308dcc862715842aa816502c6029c725846f0016069421180530c420c4c371843319b210f42298b808867002c02981a5014e0c4c371816502c6392c0fc843319be232472c431382ca058c7258cf319f2335c3678432814f002c0d280a700160694232831306ae0d8c12b81f900a6188464580050dc611dc64885f71ab231f420f843888ef002c002805319160694232831303f202343d48e1d117231f420f8021804203ba232c02b03f205942fd805d1d2a0b540028ecf0902324461b88d301ca09fc63b431383f218842b0855b0aaa157c64082d51d96016c02b805919da32746208c6b09a639b4189821a889f335416f8c7c862f00ac0fc862102c60594725831719aa335c2fd8e951d9e120466f8c3f089e1dd218bc02b08ca33942fd805d062d119632688b88847002c21181a4887300ac0a6814102ae02346278c6304361e9c02c80f311f623dc51989a3016a1e42219c1f91192293446085f50bf2092468f40a783f2029c135442383f2023477088950d8a07e431744119cce1a521e1c1f9062a0ebc0b18165030217b47258027184200a40268c15011a1ea47708e1d112a089452688c1185e30b42fc85fd0ca630c460d86fb1d510c560b1816518460c542fd805d1c96308401883179dc6230218acc1918460b7e02e8f4685bb01a42f742bb815209c62458e5e834b2fbc0d28bff00a6301c0058c030dc2174445c8e1d111e18942fa85f90bf6304460082498a0e389a10ac1ed04d506965f7800b02c605940d241778792009a029c00b02c60594029817717de2ffc0d2ce4b17ee07b41358e41111e05940b18e4b17ee07b431786e3180505de354800a828707e46188c9505aa3b2c02d80571a3e32ac2868c4c80a7014c00540f981f2186430a8caa81f3347c30e8ca680a7014c0fc82bb00a607e4046405380a617445f78bfd006e03e40e981ed03c22fdc5fc8143105a3c1c5f98385181d050e3af8c110bf214842ad855f10723874741888f0c4a1b3c60686190a222fd428c80671c4e300207cc0f90bea17e42fe8c1117f20c543af8e2f03fe09845fb82410dc2073a07cc0370ba2058c315872d111e2fcc70e8e4107823c1c08084b7181e2fdc16e804d0221014e2e8816303ee014c315872d111e225470e8e411dc202345f78bf3006e04041e08f0717ee12dc607804d05be0442029c1f700a6223c0d240538bfa17ec0fb816302ca3874720882d0dc218bc44a8ee1011a2fbc6008bf917e604040c18bf7009a0ebc013400d8ca63aa2005c009183a003465c800b00a632b407c8bfb005607ec20e808d0f523b8470e8e41112a050c1d683af195e32c42fd8e748287050c65785d11e0e09c473a8465197e325c2fa85f7198217a437d81831c9a32f20a1c16302ca392c1248c79004e174c0c1862b0bfa325a07cc00d1972002c0298cad183a0d8c1ab8491028606040c1825718f2325c10a80350ba607c42fe80f911f218ac475888f111a02f470e83171d0e32c42118cae8287003465c800b00a632b424881430a42058c0b28027075a0ebc21983ad195e003465c800b092230742b08555196611bc229894e828701140218041195e31e462981f11d6d03e60c088d103b631e2029c143001a32e40058053092204fc633852102c605940a9814b17f6314c02c80f301f2009c1d683af196210e4279895481f330745fd802b19720d8c1ab818102ee060c12b8c79192e085c0ed847711a223ac46780f8828730740068cb90016014c248813f18ce14841b1816306ae156c0b28d53004e06040bb818304ae31e464b803503b601940a9814b17f6085c629808d11a223ac46780f301f31ea405a879680a7002c290800d197200242ad855f08ea104464b80f91982050c633851900a60fd420288ad1961014e27a80530786054c5fd43c388ea058c0b281f318f2392c0268caf18a6269c70b852c80a711d402984648287330429081630ab6157c0a1831302662fec28a841d0f5e074c244808c81f311d401486cb0c3a2fec20e83c3195e03e409f8c668923105c6594411892210742088bfb008a32ba248c4910bfa11d43158053911e225470e8ee100a602345fd449183b6079c63c804317f50f0e3af81d303fe023463c87a91c3a390478383c1032232fc25b82b90bd236d207cc059083a11d401480150ab60d74028804f18f2314c0f985130f523b84720889503220b2465f846519821bec18a88770e7e194c7194053808a0104657882d18a5002e0068cb9196e03e400583c317f6010c63c81f100a50f0e0fd8157195908f664488748017003465c80f9001608f45fd841b196508f60228caf081a)) (q (ReplayFast.packedGroup 6 0x25344a780b5004e013462e80d701fb1ea404240d79c3a1e5c07e83bc818730a46048cf519d202b402e8403005615840b1855502ca030c64681811c9611bc21b8cdb13a22acc4a78027009a068462e8b1b01fe021475083bc818702b402e8403005605940f58ecf010e129c68587a90b2e1ecc1758c4511a6039413f8ca2815b0174201802b02c605942298cdb1c9632340f58241010e129c3d58597100e3a5424084990f7a3112010c0530016035c0aa8c0919ea008468586d5015a30a40b281631c96323412081eb075e060c013804f18ba33d401480c3083233fc7a48c6f0b961ea472088ed0243055c66540c3985205940b18e4b191a09040f583af0306009c0278c5d0052030c637808d0f523904476813f1995030e30f80c30b960bb43d58e2f100e1cba056c00b00a6055467a80211a161b546048be9185205940b183af01ae060c01380290c3e057466d840f08a60ce4646804d18ba02b41228239024231bc02c80c3010a0bb43d487ab1e3a387442e81ff077a129466584c7097a120c23d82f505e21f0a090c16502c60ebc0c18027005230a467a8339191a013462e8453081e187c7a88ccb03ea02343d48e1d116e23d467f40c380b203cc04287a7119a3ce2056c00b00a6035c0aa8c29181233d40108d0b0daa336c207845302ca058c1d78183004e00a419c8c8d015a013462e85610aaa11bc5f4815d156610f43db8a9d03363bb478e8e2504c20bb428480ab18dd02b60b28163075e060c013804d18ba2fa4014815d046a065c7768f1d04c20bb40558c6f1ea2332c0fa889d10120a7a055c05901e602143d487a70f5638743d988cd100e3a1c1de80c10186049409082a10b36167c26384bd01fe02b405581670b160e3415587c28043002c0298155181233d4614816502c60ebc06b8183004e00a42b08555004211bc66d84530672323436d81ff0272332a19cc40f0c56108a010c0090ca6014c0aa8c2902ca058c1d780d70306009c30f800b06c60d5c2aa85eb1c963aa412b8c8d048200843498e6719ea0ebc1b0855f0e02118c1e9841f19fe164c5694021879200820aac0d700120d8c1ab85e102aa194c3738e0d0406095c34783391d0110ce1038e0c82ab00242f080d70ab6157c7248155040e1ebc77f875f0a3229c4454415587d60552152c2a519b2103c67942a58826106466b41559c92035c00587e5084a10cc15286c50c7a3bb41308155184a307c61381f50742164c53241558ac21554237815503ea02343d588070e8905566638cc31992114c0aa42a5801610cc3f284250ac21554724846f0bae0a946638ccf1986332422986d50b262e82152c1f5011a07d43d588070bea33e436982a48beb1b943d5880703ea0a961d089c916b602f415245d7984a30b460f8c270daa0e842c98b72886715842aa8e4908de002c5f78c0317fe114c5fe813987422d72080cbf303a6081c5fe88ed0fc2201c1d082a481af10cc1f586270202300c5f784330c2200242f083af0ac2058c2aa855f02ca199c32986e701ae0604725802708de2ffc02685f50d1e114c5f98425032e301c271813881af002421986670dce194c2f0856106c60d5c2aa82570bae035a333c62702022fe46018bef0866002c1b1816306ae0d740b28285181a09a436a86671c96108412b8bf704822a42333cc0317de15842aa846f17fe114c5228aeb0c7a2bda313c10117f2300c5f7843300121784005856106c6058c1ae85550abe05940e981dd1b862ff472582c51dfe11bc5ff8bf309c6301c22984c31c1a0a14606826915e5040600484330bc2002c0b181650202074c0ef81f51b86306c64f8c991c9600ac1628eff0c9a326c6288ca108a622dc420813f0f62319402c80848203002c21980090bc20ebc2b0836302c60d5c2aa81650202306c02d86670d4e11bc24880870f4e1b041f2862718591a9e33381011836016c005843302c605947258421004210e46168669810e3a9c1f246678202306c612800b02c605941fa840f1842392c0108439024e30b2080c43307d6040232ac04f18b5193664f840f1935049e02d812707c9190e67c840f19bd17d600485e106c6058c1ab81650ca61b9c347864304ae065c0c080268203002c21980090bc20ebc2b0836302c60d5c2aa81650bea11bc08086278ca61b9c34782570302121e01381971c19040601583af02c605940808181004e0134243805b010e1ea43d38e1d0d820f9467c8cdf18c2114c45b8f2f1a05121e080816502c60ebc0c08027009a184464f8c9b18a2114c04687a91c3a22dc2438ca0820300ac3138c9f193631dc080862b9c32358a313c02b00b6021c3d487a71c821b041f28c910202337a312cc9f193631dc2298241156517d672484328baf1084010443387b6014c005816302ca30a46048cf5194600ac0ef805b0bae342c2198cdb1c9632340778883094e165c469443380b6077c0158453081e021c3d487a71c3a1b0474385970f8206d42198c448baf016c0ef802b02c6059436a826907ca1fac3f788071dc20a7c0438241081e32347258cda8b9b07d466545bb9836329c64e82bb187114b61428dcc892300ac0188c208913177c253447783d607d463d4465840e1902189c6130625063e1ab8555031d10e6017802b1831108e0f5810087870134449431b8d821f04622431780ba3a4c18d4315832e) (q (ReplayFast.packedGroup 6 0x157c07e8c8104822b2207ec4490f2a0d742ad8e3302ca058c72584031592090405e8c9101fa27843b781d31b8611dc3af8c948183001c224800b00a60084056800906c6058c1ab855b06ba05945f78c0108a62ffc1d68e4b04ae2fdc3ca80350482303436a847f1232009c0778e33009e03945658bf3050a1dbc0608101182207a43af8bfc800f00240058053004202b42b081630aaa05940038bef031e2fdc725846f17fe07fc3ca86e70302058c0b286e512c2121a0ffcc0107ee00dc0b28c0d0daa11fc30082bb05ea2fc442d885901ca387445282610e523a1a0c7c00b000e2fbc0108c0100a602b4004836306ae156c2af81890482095c0c781d303d2370c5fe83ef0ebe2fd428f8c1109f63834563847f1819063e1ab83630312095c0038bef001609040048053004202b42f0856102c605940608bf3031e1b9c30687951d0208e41d6804f0c7e009c73788eb02220d1c109418f9802058c0b28c0d08fe2ae448c891b13523a02060c35706c6062412b8bef0016090401a80211802014c056835d02ca03ec0608c0d0daa11fc51b810101af0c0c07740c186ae0d8c0c4825717de002c120800900a6008405685e102c60594373860d0f2a3a041d6863f07920a8401340ab8bc20302003c0090016014c01080ad0bc215841b1816306ae156c2aa855f02ca02ac1fa8403081e308c66a8e4b04ae32040f58241000e020c67680c18ca61b9c306818f0d19020e0b286d5122a0a7c78f8c40800f00ac40288090f663b840608007010502ae005800900a6008405685e102c605940558c2300ba035c0e981df03d6306c60c8e4b02aa124461086c50dce356c0c6c47f1859035e02e800b02c6059406b8c191c96124461080870f521eac70e885d1d0e0bd42cb8c2d1d2a05de24089171825035e02e80090bc2002c1b18357031200bc12b80870f521e9c3d58e1d1d0621747928c2105ea30b437387950472306c435860911a6304a055c00b00a6008405680090ac20d8c1ab8555005602ac0c481eb0672095c06b846f19aa1e547678cde81af035c00580ab03d60d5c1b1818904ae05dc010818d135a197c55980ef009e0f2c55d830f03fe31620c6c3ad06ae0d8c0c482570016014c01080ad02c605940c68027121e18f4150c6e5123906361ab83630312095c00581eb0056008402783c907a226ac55a80ef03fe316407f808d0fbe06320ffc1eb0056059402e8ecf094e021c2cb87a91c82063407288d301fe314463081bb1cd905de0b1816511d628d44778a3302ee3a02055c02b0016014c01080ad001215841b183570ab615542af80ab04ae320402e80fd03ea322415040fd80ba00ac2f08ecf010e32443d386e70f2a3a0c740823903fd02ae06b802b001600240298021015a17842b081630aaa0594725846f01fa02ac0e98203193a016c04387a90f4e1ecc36082eb07ca0f0a055c16502c6392c0c080ab146a29ac4d288ff086a009c02681a118b2295407f853914ed02ae0b281631c9633545f3802b02ba077c0fa8c9d198a184c0e68f3107de0b140aa826105da31ac62c86c5015503f6015805d191203f209cccdf027230fa07ec05d0ac215540b281631c9611bc06b802b0016014c01080ad001203f40fa80871d9e1ea43d587b3100e0bac15583c3840606040b1816508461e540cb8967004d0aae004800b00a6008405685e102ca03bc18f80e504c20a7c36286408273134c64d40fd80ba05940b18e4b005604e407e82ab078611ec3f883e11b06326a23dc47f09023834211c56106c6156c1ae85550abe0594142884887a7156c1ae86e71c66347439e8d1e878701740b281631c9600ac2f0815d0c26073479883ef02aa098417686c50dce0ef4731847f018631cc5f680aa877b3b9c66f42ab80ba3cca0aac6130c8103f602e816502c6392c0158cc302aa077c64c82ab01f90bd636a847f09490aae70e87b31d0e0bac2cb8c3d07c2134c23f8cce82ab05940b18e4b198606040438a35134a23fc3d480271c3a01340d083bd18aa03fc52a413980ba074c101820d193221ac30488d31879035e015800b0012014c01080ad0bc215840b1855502ca08d412081390f521e9c3d58e1d1d0621740aa82a11c9611bc3ca82ab03a60834662805d01ad0aae0b281631c96113402682ab0daa129423f8cc519aa31646c6822519dd0aae66f80c3199e08946c68d1c854315842ad85550abe320463d805d03fe081c1f7875f18c621d464a41ff80ba370c150415582721e9c74186c10f52002c1208235005600240298021015a17840fa815503fe3b3c06b8c910dce1e547408239054331dc435860911a630da11cc3ad0c1a058c0b28183004e0f2431f40d79d9e0e9c70e8235005615840b1855b0aaa157c0b28e4b08de1e5466f8e870b2e167c2ed8e951a3a12041e18c4b18c2234c653820301ad07fe70e8241046a15840b1855502ca31fc725846f19aa1e541d28e8719da167c2ed83e519de32741e1820318b2035e4d280b501ad055600581f500a60084056856102c615540b2805d00b6016464e8c7f18d6392c101846f14d6050421a41398016014c01080ad024a017402d8059193a31ac1f78cc503ea0232092c02b0109030e6488ccf058a3182056c56102c615540b28c29181233d4674802b08060e9c02e80ad0186090464681811c9611bc21b8cdb13a2) (ReplayFast.packedGroup 6 0x223c6138e41084e064407f89a282ef0a84027816302ca0f6c0bb8c19185206340f6890314da077604d802682ef09042298c8d1922360417a4155800e00d41b1835d0412184c075c3bf039902b661282410009013e0bb8c20806b03ac01a40458ac2156c2aa855f18460904640403582aa0d5c1b181dd04ae013c003800b00120d74141823d015a377c0ff890904be00d4120826b042a1f843f18e21107e011445c88de808b17ac02280c101460f5422482eb1882011405d850e84d731141338ca284bf31dc1338c3683ff194c3ab40ad801608f41ae8363050605541ab81dd04ae001c05685bd120e235412080bd18fe249c2878e80815b013c005823d06ba0d8c141815506ae077412b80070ac2058c2aa8165054211bc12f80ad07ea009c0ff890904d6090463e840d191909ae04c8a2c83ff15842ad85550abe07fc3f2826a8543058c0b283ad008a009a12fc04f001608f41ae8363050605541ab81dd04ae001c2b081630ab615542af816508de02b4013825f12120a84214826b84d63272150c9090ac2156c2aa855f0fca1894135c1d51901097e04d8099148508f61ae8363050605540ee804f000e002c6118c1b182630640ea8267075e058c0b281ff0176009c71880a311e107fe2b08555008a11bc04d8099148e290c24a8a4482ab0774027800700160d8c0b1835d02ca0554075828303fe306c6098c1903aa12041338a47125608e604c802683ff0d741b180eb050615840aa835703ba095c0278007001600242aa81ff047a11bc11c845304d6097c120809b1565097e63b825f186e182424080a904ce3c12135c16302ca009c32f826b12b908f61ae8363050607fc0b18165008a02ec01385c3047a377c4ea89090542028c487826b12a10a86475890104d709042408c36847b248c051842f11e107fe0b1816507ee08e402280bb004e170c0ff89d51bbe241c4958241116508e663e8c3f193609042408267152907fe1ab836107ea10041ff862d191a33fc26a84d70482343462e82e90592242a0c9c36306ba14b20aac0eb02a905de1208c7c82ab17041ab836303ba095c00485b30ac215541d6846f0d1e1b14027800b06ba0a0c0aa81771bbe1e5448481931946326c2fd84011ab107760278007001600242b0836302c60d742aa81650302392c021846f0176009c05680eb050605540bb8ddf0a0a1b143738193194630e464d84010902018c73141938c12099c61f83f7188a07846ac4177925224b42298481187d055660d8c1302031204133892c81d703ac00340ad875e001c0058c2319aa114c07583af193a0d8c1ae82831882099c494404f800e058c0b2804f19ca0ebc05680fd8302010c01340ad993e3094003800b06c60d5c1ae8257000a09040ea80eb0506310c1338a2d0132367a027cc9f000e002c0b185550abe059402780ad03c207540ee8cf5000a331c0c08e4b00860b14732802719ae316c67d84e9099624bc13380d781d6310a056cc25000e002c05680088183058c0b288eb11de009a056c60900d205940728c4304ce02a46c58d870fd21fac2458e41100e33e432980530d7a183405d8cf5008609ac00240538d8a0a7c151823504820e840028cc70086082c226404f86c60d740758282800f0d8c1ae81650182001c06b402181ca03ba003c00718060084672805d0202002c6128053015a0d8c0b1835702ca060c07e815504ae001412081ff040e331c0c9804f004e0eb466b83fd0911013e02e8177009e0ff466b4193998e316c0c988ec83ff00141208ce501fa184c0c181630ab6157c0b288ef004e07fc1f7875f0a3e31b467e84fb147507fe002824119ca01741ab8361198e05dc1fa8edf19f60b8c1618a2e82ef090404384a70f52177c7208cd711da19520aac00b00a6008405680071806339408080fd0c26017400485e102c60594725820319ae07341fe8261010e1e9c3d58e83100e055434f8cc682ab0fbc3af8c6d10ea33f207ec05d02c605940e981eb03ea00146638e4b07de1d7c66b8c6d19fa0ff411e40c1800e300c004800b00a6008405685e10dce03040e981df02aa327a060c0c10012194c0058053004202b4373860d0d7a001c6018ce500ba04041b1835d01fa0a0c4888c9e81fb0024329800b00a6008405686e70c1a1af413f80ee818300840038ce51806002c02980ad00120d8c0b1835702ca0fd41fe80ab19ae392c12b408383be182474a400781820404003800b00a60084056800901fa1254041818f08a6308c0bb818c831f335402e847f0902337c61f86530dce183435e827f1226326a041c0070182040407e8499092a002c2248053004202b4004856106c6058c1ab855b0aaa157c0b28e4b04ae1e540c6818f190233b40f5824101062274404418f8ac2156c2aa855f02ca017423f84811922312c0f5824101ca021c130869c831b0634611410182c6059421c8e4b092103f6060802101fa308c201800b02021804616891701dd040602e8ee481fb030400384490016014c01080ad0012114c07e8cd5080604043ca83bc8203002c0298021015a001c22980fd0202030466a84030012063c37383bc831f0d5c1b18257030200240058053004202b42f0816302ca25bc0778027063e0c52080c6e5001503f6060800b000e014c01080ad00120d8c0b1835702ca392c12b816502c6392c2b0855b0aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e145854177823e1c9c63a4167997a077c653415999721024658415594da290c06c89f482a331142008c40829303ac09ec485090233b207bc831074503ae2b0855b0aaa157c6218c4b08fe3102060c15301dd014e0298007011e03ba029c0070dce01ac03b8075006e019c0ab843b109a014c52f406780ce325c0fc8ca280cf077c0f38cb880a71b9c1978007011e055c01b80ef00ee038c21d884d134627d45218a6f14da0db41c687790f1637c453a882f0cfe0e8c1488a32809f01d4077404383ea3262020cca518e233ac6668cf70c12100c285403797f60d5c1b1803704ba2fbc60582470ac21554601847308aa2b0a01bcbfb006e01043698c0c8083010c003804100a62fc201bc043000e01045f88077180201d45fc860900e62fbc5fd80550022013c0608241006e2fdc1068bfd00ce035e5fc8bfb181a09a4275404f8bc22fe46008bfb00220d8c2ad835d03a6370c0d48e0d181a0a14134804f0c1e35fc32083f50cfe300c719847f160a22f43be8b028183010c003804117e201d45fc8bfb00aa02b460680538c1a014a033c04301360fd403340ad84d220841f2409b8bc2026630681d080cf300c021800700822fc40398bf500ea2fe403b8c0117f614bc1eb8c11181a183c029c6e70ca6038c35e4043800e01045f88077180201d45fc860902f60e9c0398bf517c22fbc5fd801d003e057460481e1008609941348263181a300c37184010a5e35646088bff0c2a014c32e86530bd621dc2e48c0f0dea173c763888f111a224439886c11d06388c42180670fe22ff417f8c0708f205443288bf3105209140b382c7073e1d6c1be40539812300c5fd86e317de15841b183570aaa09746058473048e115444d404397e201d45fc8bfb1812078403b8c010c1201cc02a801d036a1fa43f586c11c3a201c44680431816038c0278053180607843048ec707ae22e42e78c0d17fe303c329861510ed014e60084011805013e5fa8bf91802156c1ae83610abe3044196851f09f60c145704043848e1b5c14f4037846a00da020c0d301dd00de120880f17ed00d6279813c801700b40a58c14800f001c004803501ae00dc0058cf504123832005c007006a060c150803719ae035c30c800b0012058c2ad85550abe059402780410bda010c0d58027075e33941fd805303ee331c3af85111cca0b6467e8c6d0a3e33ec62d84e909f6132c5e14053814223f2020c037184a002c01a80d7009e18640e68261000e060c1508cd70012194c2b0855508de0d8c1ab855f04ae02b400281ed042a030451a87e10082026c4038a3300a60edc3478a390bd213a2027c007006a060c150803719ae1744612800901ae194c2b0855508de002c1b1816306ae05940e982050402331c12b800501ee39044478099004e0ebc2d98ce50d1e0fec2fd86c5118100de003803503060a84005816302ca03ac02781d30412080401b83af047100de0a48cdb191a33a422980370482177c73f83f71c323a1a0a4c5610ab615542af86e30272052445c8d59108217ec3ce82151901052666a8c7d0bf608542e98148809f001c01a8183054205540ac804f027310042068cd4809f05640aa803501ae18640e6826101d61a5c0038183054206bc0278cd5027217ec03180a909023c12027c16502c600d40c1804f004e03ac2b08555000e0a8423784530142253a027c159001605543718009006a001c0c182a101ae383426980eb06c60d5c0218257009e114c45c883d108221743ce84a5042a30dc2408c7e82b300d4003818301ae18640b18165075e0ba4013404f8086013c161809b1465055600480350ac215540038183054211bc06b8e0d09a6002c075836302c60d5c0b28cdb08a605541d780270086095c64682411585055662282a119b6058c0b28ce907ee12044af81dd16f903ae06b800901d605547068c2882ab002c01a80d701d6134c609800703060a84610816302ca10340aa8043004e0ebc61184810142254a0aac1830542308420686e31826058c0b28c1903da055401383af184612044814155983207b40c182a11842010460a81550ebe30c42fc8d4f0986056461341558082305460c835706c2307c17082c10136294a075c007006a060c1508c210016074c1048205040230a460f8c19013200f42e8840d02c6059401383af184617ec763888f1c3a39041e081910eee12dc15c81111829035e2b08007006a15540c182a108de055406b835706c6080412b8009013208f206bc155000e00d40c1800b02c605940bb80eb184a33e467a86cf01ae0ebc776802704c2010c00281ed042a3d343f040d782aa03ac67a8cf9000e00d40c182a119ae30940058ce507f60aec06b40eb800e00d41b1835d0556010c05d80ea8557002c003803502aa05dc2b0855503060a84237800906c60d5c12b823d0556187c174c09b1c610aae2b0855508de0aac55c8a370586114c60c81ed18510b0e66d81ed18f90aae0c6825f08a6026c55983f7081a33a212fccd508fe337a11ec16302ca009c2d985c10de21a3a0bbc235047a05dc056423d808611320bbc1830542013c0bb840d18520904646417783060a8402781630ab6157c0b28177008a0ebc30f80270052010411e8241191a22ec64885f71ab207dc63d87af0ebe389c71884270a3108f660c8c29185a30542ef81ed0dc617dc6a78a4d0986) (ReplayFast.packedGroup 6 0x342468085e5067e3c2462f84d505e6344a080c165001230ac07e804b06c6006c1ab825901a211246478cbb03d601046238057005e0eb45f5815d06ba021c3d487a70f563904360880710ba040467586e5095204646528283118e362c1338d090b2e06cc151829f08420644154836b071208dc4db86650ad61f140b6411982c605940c1807d004d040600d8c8f005e32ec0f58041188e015c04387ab10ba05940048c2b01fa012c1b1835704b2034422484811cd503f60208c470036323c0048c2b0ac20d8c1ab855502ca3374236803d01fa33ac24083f704b232ec06881010022302c08c81eb0106333474a8ca50bf618146848d17040e1d7a08cc041188e337407e8ceb07ee018c00d8c8f0bbe15542b0846d001230ac0b281ef01e202dc62f8235008e034207ec01b191e33742ef803d0aaa15842368041188e0024615835702ca0404605840f00ae03f404380b70f5208d470e8e4101a20f040c88047096e0ae462f82251a26387c34a410186c60d5c0b2803f04b2034207ec1d30036323c0ec81f303de329468482c3199902de2ef803d00ff3a8c73f401b801230ac0b181650302012400d8ca5016e01fc725802719ba0ebc67580690c1232ec07e80e7181600c40ef88d281fb002461581650092058c03f8cbb0302009c1d78ceb003632941b1835d188e0a0c080407f80fe31c408c8cba80ff03f467580b7003632940898041188e01fc65d411981fa33ac05b801b194a01cc0368c471816077c030407f86c60d74069848104ce01fc141809315d903f602a80b7003632940048c2b009215842aa816500e201dc03d8c0b188e31c407e8cdd08da00c406882351976099c0ef8d55010e34243d387ab0bce1844360880703660a7c17c86c5199a083432040fd80f631c403b8c4700e2302c02a80b7003632941b1835d01fa32ec141826703be27c452183e91492047c09d40fd988e31c405b801b194a0024615804903a603f468485fd0a16333465d826710f61b8c3f587ef100e3b8414f8087046a00b441d82d918bd03f66388c47194a0d8c1ae83610842083465d8283199a0c8c13382f915b902de00d8ca5016e015407e8c0b0806106c2078419054233ac6848cdd1a0231c403b8145188e317c016811903a608342e583f3199904662f38efe81fb02dc1fa8009185601240388ceb08020fdc6848cdd041e3ae40668d88816f002461580490302058c0b28e4b0232009a00dc16302ca006c05b8c0b00de03f47258119875e33741fb8cea816f006c0b181650806103c6758cdd00fa392a00dc0091856012400d805500ea01bc03e8079188e302c6758c71090202dc0a68cbb0232179c2d0861303ba080401680cd18be043411f4201810a1e9c1888e831a0213cc1ef41dd9976311c6058ceb090233740ee8ccd03ea0e8453041dd80620b1416d8c5f1a263ccc1124119981634240fc8118829b01242b0855502ca034474b846c823333ac68485fb181612045368e95087600b40a68c5e816f074c1018d090bf63aca00dc009185601240c0816302ca392c01383af19d60104623848112a6006c1008203086d006e0b28163030200246158049004e0ebc6758c470902392c65d890301da302c0fa8ccd0ebe006c05b83ef086d02de1d78ceb0ab6157c28f8c7109f625aa020c00901d230aa004c0b3058e311c15d82e903ba302c00481df1975002615581dd18160b1c62380b305ea3424004802b00b6021c3d38e830d821ea40d7817b0ac21554059847300ee01cc6758c7100820e9c304884307c6083408f811913ee267405b879685eb0774605802b00b6021c3d48e1d05560b1c62385610aaa02cc239816302ca188445c8cdd1c960cac11f807705ab14e421d42ab83ba302c01582c717d6057464782ab1a12106c0f985d305ea329402d86cd010e0b5423e42f5858e311c059807500110aae1638c4701660aac174cca500ea001a155cc8f05d2337415d81dd1816076415542bb83ba302c05982ba85570774605805b0bca00ac1638c470ac215540598473010e1e9c3608e8305ea0aac1ea42f5884210ac6758d010c12210c74e83e3036a0bb463884ed04c212fa174c1dd181600ac19c8cba83bb0b1c62380b303b903f60b1816501f90b1e05982c718160ba42408ceb00e20022174c2e9194a034c2b08555016611cc1b1835706ba097465d828304ce26e457880bd15290ba61638c0b016601bc00442c781a602cc0cf42c387de184c2ad855f00fa1d7c7188e27084a146215dc5610aaa11cc201841b081e33ac6848cdd0bca3bcc155c01100110a86201841b083233ac68484f91a0109961398603090a22c206dc17b0f721b040da81b301b6169408a8790848b038c00342058b1e05d20eec06b0011063603b8dcc8183100c44140538182001c035803700ee014c0ab884c80a703041b1835d00a6001c03a828500ee01ac01b807300aa0774102821502ae02343d386c104820634540878514f909066598cf9047b0f9464f418d831a00ac11c81e11d9e049c64e423999da31cc65380351a0508562ad835d1c6508162ad835d148227cc53083950ef216343ec88cb040a38cc53442058d4233b46398ca70a5e1dc20eec55b06c60d7414286c502ce38cc0ee81f717822d9414a8785196632c445e8c9683ef07840ef8c9f08fe32720f0ccb308fe32c20eecb1115d2)) (q (ReplayFast.packedGroup 6 0x15842ad85550abe059464080f519a9067e0b28cdf01ea324206dc165187e03d461b4067806a002c00d800902ca32c465e85fb00ce036c07ec02901f9019e658818300ea04940b18165005200c401383ad195d00d6005801b0012059401a805b0bfa019c6588cbd08ce30ec06081e11d2a03f6018802f195e31e407ac46b04aa0342060c05b002200a44694067806a002c0338ced003615842ad85550abe33e403080e91895019e2fe805b003600240b282690d9e0f942f780ad0fd61fbc2cc85d1046a229c77086a5010e00a4068846b04be335a01ac00b0102006c0048c97193a329c02e86cf05be31dc2f6820f04aa012410c81ad05b632a464f85cf1bfd002e00d800700ce067c03a800b01fa00d460d8c9d194e3b3c64f40358036001c0cf80750016019c07e80c100e601542fe80f5092200ac0168c1d1846305c01a8c2d182a0b7428585cf183e207c61740f58bfa001c02a801b010e1e9c3608e7101ea09a4658812583c23a5207ac00700aa006c2fe80870f4e1b040db82ed1d060d74039855b19da31cc29783e31a3e13b471987408183001c02a8cb91852328c685802b0cd1002e00580090ca6001c0cf807300ea019c00d80c1048a04946748ca318de14bc07a8d0e824b019c0cf80c10036221c00d8067033e002c06082450012194c003807300ea03d40928c9d18d63bbc6784125800e067c039807500aa006c01a81250056021c3d38e8305461b8c64f8c6d0a5e33f2151cc6710ea3302060c0c119ea10246724125803600d401582ab024a328c637852f1a1d00d66148c17183630c4204852e80171b14003819f00e601d4033805500360a8c01a802b1852305c60d84090bf6142c0058c1e806b006c003805500ce067c03a80730d8a0a8c15d8125194631bc01a86090a1604860908cfe85771b14003805500360aae2048f52854733a46118ce50056106c7a941fb86ae15540fcce670ab60d743b241f58ba23a1a0f1c1bd0d79059e733868a82b3379468640fd81fa1024092c40319e903f6674841b19c9037661b86351921036e0ac8cb1187632e465e85f7010b122c74a4067800e020402740538c060f940da82731875013e03b80ee8087310c6368c25193e010c01580a904ce036a021c0871bc2002a00dc00903a6010c042806701ba083c003807d03a6010c04280dd041e001c027806700ea01e41b1855b06ba157c02981f919d231bc622812500360b1c1448d0b0a3e343c13680fc824b33a42408cf480a7010c042806703a60374107800700ea32c461d8053090232ca06ec0dd197207cc63c40dd83f207ac6464085808608040e9803717f6302410781ed17ed006e329804303a60d842af80670c32013c288805303f207ac6748c4518de32341d3805d0bda083c0038c29003e004401580a91d5206ac0d482d905b608d462e870101e6349413080dd0f763b5c3d98797108a1eac17585a7003602142248cdb07ea0caa029c043009e074c0ac8cb119720f340f985fb18f20f84107884b183a1ec4092404f809e07ec0fc8cac809f173465c404383a60a8c1078007040200dc029804f0085014e0b381d30bc20a8c10780531da9059e15582a303a6083c00380111d7217840d5801f040200dc0c083610abe059c66081f503be334c65582db0c261c040f142ab8402074c151820f006e001c03c813f008507de2dd8c9683c717841554167854608040e9820f006e078c309860d02ce18443b7835d0ab61dec10081d30546083c01b804302ce014c15d81f70da62ef20f1c2a303a6083c00380111d7217840d5801f03020d842af82f505d20be2021c1e30086325a0f1c1df03c632b217cc3610abe0a8c0e9820f000e004475c85e1003e08040c086410cde1724380838502b50bd615181d3041e001c0088eb90bc206ac00f8201006e156c1ae836105ea0c9c17c8e0d0c8a38cc0b384250ede07dc5e042f986c60d7403a81cb1c1a0a2217ac1810bc20d842af82e985b61c04155c7a50c81083e024820e8547178410081d30ab60d742af82ab05d22fec5fb81e917fa0fbc5fa8e0d181a0b1c7198c0318221dbc1518eff1802147c17a42a398222fd42ad855f0a320a8c60342e984020aac0e982e918f211dc1f78c630bc2156c1ae855f1c1a0b1c6488e33192a1dbc17c8eff0a320a8c64542f9992a00146488c630ac2156c2aa855f0a3e320417ac4fb08fe2eca174c1d303de07ac6568e0d05860b1e1b1835d1a4a17543af42c386ba156c7068e33197a0fbc63381790c26060c2f083610abe330416182c70bfe1dbc658851f197e1c041d384fb0dee177438c89810c961722163ccc107de319c30985e10ab6157c2328edf0dce32f43b782bb084a32dc28c82a389ea0a8a15dccbd1982319c2ad855f1962147c0f084fb17650aae6e18c9718f207645fd42a38ede2f4a150c6190a09083e2f682550351024e049813a840303b4047800683bb35b450041b3802200fc003414d86ae1554348868f0bd21d8a09ec16302ca17042e18026827703b400341018ab6044c2af851f06ba0d8c1418cb3187632c464b8cbd198204f413980fd89f62bf207ac6150d7900260048cf681b7036c3d3404183be099c17c80f51d4e06ca00dc3fd07c1002600d800901da30aa00dcc0b197604040208c4700ae006c647802f001230ac07e804b07ea100c20d841919d6) (ReplayFast.packedGroup 6 0x2343d48e1d1d563cbc650400b80220fac000c0810012002c00083f509b60924000800b00120fd426d8cdb081e33d2000c00b0036000465c803519b600c407c8ca3024233a405f860900b6021c060831b0f4d02fe00080f91946016c0058cb9006a336c01880810036002405f8087191a1ea42f6820f04aa06b470e821905b20b6c62e82251a19048600080f91946016c0058cb9006a336c018801b00120594090801100ee02fc6228087191a1ea43d382551c3a1b040688d8b0892360a090c3af0002002c0b18165024232340c08049004d048600580f90002328c65c801b00b600d466d8031010e1ea470e85df017e011c62e8eab01e2048207cc001001632e401a8cdb003603e41d78119008e012462e8c8d0bbe03c40ac8ccb00b231bc0a3808d19fe1ea470e89a682b300040058cb9006a336c07c83af0232012464685df008e3174018801b010e03c43d48ccb1c3a3aac0ab8cfe81f300d466d8031003600240b28ce900ba03e4646825500920344224808719ea1ea470e8e8701d2165c622812389023a5207cc05d006a336c05f804718ba177c02e80310036002404380f10f521e9c6658e1d1c823a0c1e082251d56064425b8d0d19fe0ae42f4871b0df6343c43a814718dd02fe01a8cdb0bbe00c400d8165014f021c05b87a9046a38747a080d0806b006c004816302ca0eb42f5804b08d6136c1ec80d1046a0954646802f006a328c0c18119004e33a402a807500f2021c6228c6f0f521e9c7208e831cfe18d443a85dd1a16343c07c8158806b00bc040805b010e1ea43d38e410d8239fc2cb85dd0f8206d46868c4504c213540c6843a8003002c040800902ca00d40008029006200bc122815c800300d4000800b014e02fc09183af0232012c66b40bf8036015403e80be814f00d4000801b014e05e402a80bf80ee32cc05f8c9e82f3029c01a8123993e016c659801b0bfa234c05fcc431da221ea053c00b00020ebc08c8047006a316c00d8001075e046400580491192060c1da8035001202fc3d48e1d1c8207d411281230ca632cc0028cfb10e617a411a868f0d8a029a05fc8c900fa021c05f850d024733e45268cb2817f015c6214035806a1b8c00d88c9003618ba053c01b118217e45268e410ba20f0425b861f075e0024112882d02f2064415c8123003600241ab85551a0a029c05f8d0682f3324464a8c930ca61bec2f48ea88247390425b85d10c3e0ebc00d800906ae15540c880f10572055c6678cd119a602fe3298410806b002c01a804b0092011c00d8c79195e11d462980f1195a03a461d8057017e055c65b4035806a00041d7800b003600240b181650232048c224846b02f2067c04387a90f4e387436081b71cf231f464d818110f6009c03b80da833f058c0b2805500b6009c0c08c7682f3002c01a812300020ebc08c801b02f20024235844900361ea47708e1d112a06dc73c82d11935048e00083af023200d4005801b02ca034411a812310e61f8c7708179810e016c02b80e91871048e004816501a209541d78119003631e463b86e300b617f404387a71dc21b0444a887b1ce22304091403580020ebc0058081003600240b28029006200bc01680fd02321b8c01a846b01a208d412a8c771afa073c091c0db04c2063201acc7d18ae17b41078255035a0b6410c40018016020400d8009006a194c0cf8123000200a4018802f005a03d42fd81790dc6097c235844f18ae09544498ce101d230fc6c884811e1d097e0b280d104aa31f462785eb09b60f6426b843a82f3097c004415d81a209540dc4123824605e4059801b00120594672805d010e1ea470e8e4103ea034411a825510e6057412f41f5889207d4122412382f2006c09187a9010e0174128c05701d23102091c6e30166006c00485610ab615542af81651c3a390409182511cf21124068823504aa21cc0ae8c808247020400d80090ac2156c2aa855f02ca17ac23584db07b2034421d84d5046a09544398c81192601742fd85cf010e048c7634251803600242278cd5031217ec74a80e90902036a0bcc0090ca603240658049008e012c059801b02f21ea4046417980360024720817918ae113c63e86c50ba6064434782c90bd233820bcce411c3a006c00485d1078212dc0ae8c5918fe08940c88cef057217a4046871b0d1e3b8437d86c5112a33c42fc88c082bb17441d2801b02ba01742fd80871d2a1e9c7708e83112a0f8c155874b0e9a2f8c0bc8792833f006c0048165196201742fd80fd010e1ea47708e1d1c8222540cf81b701a211d431486c5029906de224846b196639e4657419f8036002411a825510e631e207ec16501f9019e4398e8507c100d6005801b006a060c03381b7033e33b42fb86cf04a223245264251803600240b1816519aa0eb4025802701ea0154128419f8166006c004815d02ca01742fd8e95010e1ea43d38ee11c3a3904741889507c609c45f682bb0556337c0cf846b10e60b7611a80d0855716242fd85d11d8e0aac74342bb97da16242fd80b300360574025804919be32442e88f251d8e0aae21f86a284e3006c00486cf08fe293416f825f00960124227425f848a05940688255000909162358cd6836f060c00d800902c605940008029000600c4017802d033e1b3c07a827101b601d401383ad089e315c12a889319c2173c6ff8cd681eb))) (q (q (ReplayFast.packedGroup 6 0x1eb440e87a71d061b043d48007074e00ec0058009000217842b083630ab60d742aa855f00a60a2402c861300f2020c2cb85a70c0230b46258c73094e02a406e87970406168407981cb05721d6406140838ac2156c2aa855f1d2a020c625848119f1020e23f848b1885014e02e80870f4e1b04003807500a6020c23f823c8107017404387a7000e01d404280730d820f6c6538239010631ca042c6010c12329a041ce9f02ae333a02cc3db03ee377c258405381063a543008ca68077002400085e1007632f4306805903a100ee0048085007632c4029801b0c020492042c02b01fa307202cccb3001600ec65880530002006c02c842b195e00c4042860f011202ea042c085000201642158caf006200ec65880530036029c06080d5187601d464b8609017e007400f80090bc2006c1ab85550ca61b9c2e48e670df61a2c3468cbf089208d412a85db18f23a1c70c8e7e81ab007400f80311966002401d8cb100a6017400085e100360d5c2aa8481010e3a543d485970c0238747438cbd0892194c37381668183000402c80a7010a10ac657803119660024005803b1962014c02e801b06c6058c1ae8165020604f404387a70d823a0c44b8c970306009c0748c3b0c6a120465e890307be1b9c35e84ed04221d0a053c00100b210ac6578031007632c4029801b1982181405380bf824a32f2053c01b007632c4004805300b232cc000842b195e00c404480a71982181432986e71d2a120435e827f1875029e6608c970a5e319c29b80d481133304302805d010e3a543d384811d0630ec03982a2810b000402c842b195e00c46598009007632c4029805d0bc2006c2b0836306ae15540038c1d08de007c00e808705ee114c3d487a7197a387436086530c1a1e5474385c907ce095c2ed820d040632fc6568c970df61e3c66040599966002401d8cb100a6017400085e10102006c1ab8555196e10d41d68059000e307400e802b1d9e021c18b8cbd0f56330432986e70c1a217473385930d16112425184810d7a038c61d4059875a32cc004800b007632c4029805d00021784040801b02ca03f423580d1046a095463c8087062e1ea43d38cc11c823a0c3078e7f0b2e177474e8e9507c632fc63381e109da1bec65e833d07a619043298ea90425014e2018cb28077014c1fa805900ee30ec1d7800b0232325c02d80010036002404d8cbd007630740548265196500ee27b803b195d014e02c807718760d741d7800b02320d8c1418c9700b60004308801b0012014c60e8ee90109014e02c835d075e002c08c836300ee0a0c64b805b00021844004801b01fa02243d386c100a6021626c8cbc80b30ebc0058119192e016c000801b0012058c0b28007004e03f427b8181195e31e42ef803b014d005e22482dc80170044003804b001632bc00b803b881e32ca00bc011000e011c0058c53009231e40258caf0052000400d8009017e32c400b8085195a3adc01d8cb700b213e46334017801602fc6588011000e00a4000801b0012325c00b8cbd1e0603a461d40178c22004400b8006817f004400380470016314c0248c79009632bc01480090002178400d805d007632b404280bf192e32f40c9846718750216103875f0585002e00880070092011c02580290002006c1b1835d0016037c30981270182057414481cd040e03c402e819f010a06dc044803b0f4e3a0c06e41b799be3b2461f40858022001c023802918c20214619419f999e30f4042c601010900ee751803a81e3335462c8c7f01e233120bcc7a90f4e390474183e10b2e180473f8c9082bb00440acc0e9000d049e00080df0c2600440038009002f178432986e7002d037e06f800b0022001c00480010bc2006c05f8011000e012c64d8c9d07fa00a465381930c02021461c40df8016004400380090002178400d80c101be02fe32986e70c1a005e05f8653002a005c090c3570aaa07e435c40df835e00a40088193019e310462183d71891033e02d81af010e1e9c3608e8307ca09044358cec81830044003804b006b00d41fe840f19c900d666a840319ad002e00880070002002c797805b0c220124023804b0052005400880170012178400d82a5006a03046278087016e1ea43d382351c3a1b0479283e508921e5463040c180960a9402d80490052006c00480870f521e9c70e86c107ca03044d38e871916340c22480b7046a1e52060c049003600242cb85df036a32441308015002e17841ab85550ca61b9c35d81f9017f1a2c067868c806b0a9402d801b0012315c63e8513024e0bcc3d38cdf19c21b0432985c90df6338c30387c111a630fa005c0010022001c024800b006a02fc0258029003604840a38159011a1ea43d68e1d103a030466180df18f5030600d8011000e012c02380490182157c2aa84e302ba31f426183a10b262d9a0aec01b05821c220acccd919163324078c5df01e100ee2ef803a828f157c00880090ab6051a090c001001600d407c86110241051e10383ef08660b1c28c8e24824300440038049008e313c0258c570bbe316c01480010036002404687a91c3a39047928e7f089208d43ca8011000e011c63086d506c60d7407482891866073413684850c7a2bfa07cc0110fc9030666b8c5b000a331c75b8cf2817f004479740358016000400880070092011c02580290036326c6288c770bbe) (ReplayFast.packedGroup 6 0x10ac5fd80090036001c00586530c1a015c0008431002f03a401b4007800600242f080070c261192003c4310002300c5fe8bfb0dca0e845bb4003801217840018699000600242f08e7b000600242f08001003600b400380170122191a00bc0010036002401b84db0015001e004800709b6000400d8016805b0d8c1ae828517f6325c0168007007e02ec31f402d996232f40358c3b091609cc015c095148d000e000801b00120d8c2ad835d06c2157c3738e330006184c3078633050a00ac003803700d601b428f832d005a377c0808c66805b27c45278a4902ee28fa015c0030c26002437380010036136c015400380121b9c000801b0006001c26d802d002f064c00b8cb1196632f464b8caf187601a41fb8466802f005c003403582c6059447888f3004d00b601a802d17f500d6003836306ba039c1048289039900b66008c03181a2ffc23f83f714da081c5fe83a116a1000e00486e70002006c1b1835d0006136c015806f00ea2fec6008c03181a2ffc5f8828902920fdc1368aec8057005c0768bfa802f03b4005cc01180630345ff8bf907ee0f5a001c0090bc2000401b80910c890006004800300160004040802b00ea03bc1fa801680570fd4003801789b600d2000c0090002000c1fa85e10132000c005884d0012000c005801707ea00ec0008081003600d426d8145000e0154077807300861fbc7708041005600b460a404387ca09042018c9c8083069420185cb18d5005e676840319f1002e040800b009e001a005c0e900120ebc005811900020d8c1ae828300a6000c1fa80011e520ebc00581190076377c1ae83630506000c1fa800909b6156c1b0864d054a190c38e877b065a005c2078c3f18d2338c2428031860a2b7a00bcc6d19fa0c143b78ae48007000c01d800b0002006c00480410086339401880a718fe00bc02c8ced0daa016c00b8cd480b7060c00d800902c605941d6846b004e034402a8075046a021c62087ab04da3d3202cc0430006002400080410062029c63f86130306002c2f0801b0ca61b9c00b8cd5075a11ac2e480590d15005e1288016806300ec001804319ca010400580090002178400d8165193a016c02e81810312083c12a80f5041a03440188cc50892021c3d487a71c3a1b0474383e50f1e176c6768cf119de194c373860d0df61b941d089450b9101760218003193a016c01d80410012000400d8c7f005e021c3d386c107ca33b432986e70c1a03a402bc36306ba39f200bc02f010e1ea470e8165016e005c7924043808203a41d7800b0232010c02d80571871010e1ae83af001604641b18283007605940b1805d004e060409e80410002002427b861100362754021405d8082000400484f7075e002c08c803b00360d8c1ae816500aa01ec03b828300a6377c021820f04aa0834068844900ba00c404387a90f4e387436088a51d0e09042cb81b51872329c2cc86e5090a1a9202ecc691936337c66186030a15014e30884d88087014c0218cd7048200c4768405382ca324466f802f016e021c11a87a901a23874793404382ca1b54021823501a2112402983e50fd61fbc42e8ee1094a021c2428031187d014e63b8c9b005e022c7924043815a31dc05b8c9a80830204003804f0036002c01d8003000e01040298055003a007c00480010bc20204611802b010e1e9c36080ef00ea32741f28ced0ca61b9c30680828083015400f8ce5184a046403d80770056327c63680431886010466340538892001c040805d009e001c02a80030076000400d80091846026c01580870f4e1eac360885d00a501767408449000e0154001803b0002006c210842b1846339c01580870f562174372876a80a7015467686d507ca129464e80750291000e01d800b0002006c0b18053005600b40018439182a0b1460f808d0f5a207402e872302210176000800300a600ac0168c1509220514613801b011a1eb44368c25096e14c2001c0090002002c029802f0062000c01d85e1003601740028c7d075a11ac07480db00c2120472f8c771922060c30986530dce020e35c80830d15017600480010016014c018803b0036059412a80a701a211ac1228c9b00c203a461f40538112014c02e83db0076002c000801b0012021405380e9010e1e9c74180dd015203ac0a4863519f102a602e801b010e1ea470e800902ca3a540bc8601046a0344224846b1e4a337a053c203041d0216074808507b63a540758149019e327a044c053001200042f086530dce022434580cd0d190226000860d00121b9c329805300ba00ec00585e10102006c1b1835d02ca016404480870f52387435e826101d20a0c75480a701a20c4c22480a91e4a3a1c61b81b90b2e048a054c3ad00ba006c04387ab10ba00242f086530c1a02241ed8cd7031e39aa053c05d0036002402980870f56201c01d823504aa0a7c1d6803b0002020405386e50371029e02e801b010e1ea472083db001239fc05b859719ae063c74a4089803e3ab202cc60d0dce194c2e285c70241014e0048001000e007c00e80530ca61b9c306812100b1020e32981fa80b3001c004800100a6016403a85e10c1a194c373805d0036021c3d588070f4e1b0401d836306ae1a3411a82570d7a098414e84b11c1a08341d08c9880b3183432986e706c60d7473e8e0d0c1a1b9c32981e3000d014e02e801b010e)) (q (ReplayFast.packedGroup 6 0xe341c48a0880eb01d479840a58b6216b43a1409b86ce382c11585c88133068c12d40939be60e8a025c04b07b102461e2846c811b0f1429c84e681171e245ea40898d6e1722043c7350b9102162c5817481071ad47904081832a00ac170407d8456196a03bc11f0b1605ca039c55d08d901c60ce821a80df08b4018406d814a01ae0ca821a80d3089c12c40678d5a1ac42e440658a820a2a031c3771a9501861b882cc80671604019405d87361cea02dc0950895016624b8c8680af15f452e405586fe137a029c17f0f3100fe1bb803e803f0dec00f404f8c2e0b5a023c0511d2d011603e88ac8087014441d4041873a1adc0df8648807f15d46b4403d8aea206c6b4403b83763af201cc50102e500de1ad835104b100d606981748067148c700403187320842016c43f0ada152a015c35f06a6065412c4029850a0a24057833a803f15dc0b6401b8d121da200bc6970ddd002e1ce86b31c2500262c687650ece0e1c34b828102e9001e1c48291043e0e8c1a782ef04e9000e6ab8d5d03b23482000c00906c60d740008003040200dc5fd8c07000e2fc460180170016300430884f717fe102c00f8bf90506099c014801b15d900a624284d91819006e000820117f6001c5f8801f17f2099c1ae83630506002c60083af002e00dc001800902c60d840b2802b00360604107820d004e01ec1f48bf50646077200dc001000608040058c01002e00dc00484f706ba001c1b1801f05062fec5f88bf904ce00ac014801b005a01ec1f48bf5148e28042258d6c805b0d741b18283006a052c109402997fe301c2aa855f005100ae5fd8bf117f2099c1ae8363050600dc27b8bff180e15542af804700532fcc27184c315f5007e00180010402301c6018017006e00240058c0109ee2ffc20583af00360464053804717ee2fcc75b814717f9002e00b82010002300c0038bf10006301c5fd8037003600240b1855b0abe05941ed848107fe01845fc8183014e2fdc00f8bff075a012c26d802700f22fd428b84f3143629ec31e81c1037a002c6b6401f980e300c1ff83db0ab6157c1da843514da081c5fe8eb717e604d45fa85171705005e10080011806001c5f88003180e2fec01b801b001230243718417002e300421d848100c617ec26d83e11bfa2ffa00bc003000208046038c031812105c5fd86e3000e2fc401b801b001205941d7801702322fe41338d55118e2ffc3f5846b100e034411a829e802f301c6018c09082e2fec01b801100962ffc21e8d551c5a2fe2005c26104da099c60682a117f1001e0008201002d000e003800300e204ea003c0090002006c00383f50006107c5ff8425181217441d7800b023200a401b804717e601245fb8039181e17a403e818317f6300c37181630cb2032c00f8c0d0bee29346a7888f096e39040c882b90e3616fc378814c803f000401b8003075e006c003800b023200241fa841f17fe109460485d10052011c5f9804917ee00e460785e917f6300c37186531d521bec60885f91182223c720802a8017107c5ff842518122fec60186e307ea2fe42fe8d5511822fc444680770d82002c30b818d1c4e098428481b500ca2fd2005c0770325001e0008bfb006e000c1d7801b0012058c0b280071812002c5fb81810092029c1078255041a009c5fc80ab17fa01546068c030daa180c06b400b800200dc07480010012000c0038c09180613e45fa8bfb006e0ebc1b1835d06c22fc400580ab181a0a24242826d0fca1c7403e8c11065a00c45fc400b89f22fd402f800909b62ffc01e85df075e006c11a80c91cfe04643ee8bf90d820f9404d8c0c800f000401b800909b609240008037000600240038c0901d203e45f88c0317f60ebc1b1835d02322fe41418267013630342428aec800f000400480371806136c5ff8bfb00060ebc00d86e3000e04645fc80e91aaa2fc2003c5d1002200b44478a4d0c5230342fc83f10a0e3042001c01f0002001c0018009006e136c0a18bff0ba230042fd8bfb0036300c763888f111a3a0c005802d9c82011c0248bf317ee00ae3bb815717f9002e00080370056015400583e0805700ac005c4810015007e00f813a8057058c0b2895112a6009a00fc1b30006001c00d800906c60d5c1ae836100de01ac141802d003e32746728c41118e099c37187eb0056201c09c829f0bd63bc421684db046a011426b81a9035a082c172401f8036001c001802d06ba01bc1b1806b0506156c2b0806d003a007c00485550abe17ec0198c43187230d420086e307ae14bc6258c4d0ca6185436180ed1826356461f85eb0b921ccc39a8b3c8067006c0038003005a0d74037836300d60a0c036805500560e9c00d800907f6100466b8c9f18da17ac21684db02f6231c26b8c250fd200cc62d402d86ba01bc1b1806b050632c46598c3b080200ae04881548007000c6748001181232e400d836306ba33d409d806f00d600b40a8828304d6120401540078126001a016c06f00d6328c0308c44800f0fd40018001003600dc5fd8c011806001c0168bf8807308941648eb0805b0184005c0e917e1001e6048c010bf6060c1fa801b0012058c0b2843718060eb42f5804b08d6009c1ec80d100aa01d426b823504aa2fc45f98bf7090200e403340038002006c00480030862300460180070dce18f4606847f14fd001e00080030862) (q (ReplayFast.packedGroup 6 0xe7e1b6856b07620eb43e98df11c0a21f40b680b300ae0e1c2ca8521073d0fce4b988e90ef224e21f8c7a1110216521f7c3e70ef10fae2c1858711c10f9e3e8859487cb1a0474443e38ef210fc06c849705010f861c1867f0b450cde1c18336876715f41d943df83e614ac26743d785220f4e10f80b781b202da1e6c49908bd0f260b98f3503e50f1e3598288878719fc03443c187020b921dfc57b09c501560158054875f1e2c4ca439f875e0eb41cf43bd8f9e00b21d9c3b1075a22121d2c3b107662624293852912fe25e42bd8e1f06ae252c2b187850b22266a0a3c415028d05fe156837f0d7d05f60be817f10190e7e0508434870f259c24b897280ff176403f438592da238c06c893086fb2a1c5ea862317150d8e431859486c3184410c434f95aa2c341488b7683d71a04377418f81b2063a05dc751017501fe12181eb00fd0cfe14b83a2867b15e4270433b90ca165219cc14d1e6a05ca194c39d1c250c8e1ee8853091d0c7e3388f2086371a0c38784d0862f0364140430586e605aa090c78502410b7e1b68304840b0d141024083845e020a027c07b009d06ce1b180010cba0d5c12e40078ffe001a014c1b3005100f61bb803c83bf077c16f431586ee05b2182c3770609006600c801101a10abe08282ae83b334cc0ec8d96809711ac02542318462196a189c37702d50c461c084d0861f0d641a882e2861b07540f58d2a85ff060417f430b886e0eb41e385c8860b0dec55741dd83be07ba0b3c67f03b9039e1bf81a101ce059c170430386da05b217fc18504b10be62b3856516ad0bde2b3856515e507be6d08d3503de35e2157c4b5055d0bd62f28f0885e715ac2b3856513ad0bbe50f85231441059e1bf816685db0ddc14b803c85d72f4c2918bca85d30e0464184d085bf35e46cc81d91a69077e0ef8d2d03aa349a0efc1eb03be35c2166c18105990b76065802685b70ab41cd8322855f0abc6c242d98ad215ac2b389dc85af0d64257409b86fe026a169cb5d155a00fc4e542d192ae14a44ba42cf967601dc5b842cd8306084a164ce05007d0b1e6e38dcf08123512025c5eb009508f61cd873504790b161b6836b06de26d2161c7d102e50a961528b6e8583055c27142bb8ad2159c5af40bf9c1602fc1b342b796d214a45aa42ab87120c22152c52316d1035e0cf80d68547160427e42a183e60a7e79a8076853b0e3c1c68a24851715ec231876284f303fc0f881f284a304b40e18328804b0094128427782a60552139cdb50ec909c619a8b7483370d1c0cd809d042509b615481e78726079a135c15f02c2267a102c1290409099e381851c83c70aa40f1426586d20b3a12fc263060d095610f8371101908e6256823884a31bfc04440938662024a126c19904b504f631c813c83c70dcc0f181f2849319cc3428086834b0d3415381a504e9091675f84e483eb0dcc0f98e1503e9090602485a284232dd41088b46847b0ad419240258b8a009415b42398a6a139210dce0503e5006e1c1801a832f065c04e821a83c703fc0f1423785660c9a11ac67d0a390896089871f106d08461988b2a841f18f4379420d8df61cfa105cdf300ed08261cb858f03a205cc0698113040f00c41af803a840b0acc01d4201835e09da0fdc237069d07e615983668357179c0d541f78bce096a0dcc1b90aba39ba0fac0ff0e0d07ce1b9857101fe05aa03bc39300ed01460288e9883e31f2440982ca83cf047c2c5830b0c1605ca0f1ce15059d050e2bb837b0286007a024c25d04b2012474640898d6a0222026c381009a134207ec19b01f907862c7839702e507761c087130af613420e8c3970409073e1c483a28397179c2f182e6838314cc25681b9878a38a20dbc113060d06d64308e130b2218743a141b3830a060c14241a985c2067c0d441b1837e0a1a0d6c4ad0a6615e41e284e0826b04d45ba419d97ae06745ec41a5835e0c8a0cfc2e10be20b920cec77f16e9063e10f818e809b0b8c2f6804c832718f410c419182f22dd20c7c69b016d06360f88d9a82871f3c0a1417b8bd2178c37441198d5604620bcc12117b105de25580398b1600e20aac1551af616a469b415582aa079c0f98d6a82e304b43fd416786be0b4c12c415d9b4e36943638da282ab348c0ed8d2882a30dfc38886850b4505361bd8df88293164443040358b1600d20a3c3fb1a7d051615683228287230c3ae413d8c66172209dc60b061902ee1ce80ba82733814091413581162f5a093c38101f104961b6836b1361048e2b8816a82431e0c5ea41198cda3c82088c10d05cd040e38f86970ee102ee35b86b501750406340825a815f02bc2a1817481fb042417040f98cfa1da2055c227073a1acc00580ab0c3a192207ac54d0c7503ce3aa822b06cd02be0b08df10ff202bc33240f1823e162c1d180ed9be605ca06dc8150ff206c419980da81d7058c1578dfa81cf068408482e681bf09343fb87ca81bb2a1c1998b4681b713141a6827480f301e40e640d78e2a0b92036c63d00d902462bc809081ab0f1423840cf8166007a054c35f06aa0d8c05440c386be0d5417140c185621c02026c2e305ca01340d440bf855e009a05dc37f1bf6382c15885c880e715e41e2807309c102de3bc839504f102be13a82ff02e102b63e28df102e9021e39c808681570a1403a82888153382c71d8366814f) (ReplayFast.packedGroup 6 0x261c1b183f10f0a26644b8878b1326236c1d58497093625944ac80f9046a19f41aa83810e06046449e83df12ee024407285590d5e38ca1b1c98707e21b141a889490f161e144c9899908220e744b288e7126e0d8c24b897086c70fcc4b842a391b6261c2b583ab074e0d8c151446589361652219c9870b020eac1d3843285830a44160446384ce078a15acd6f065a0ad404444538af61d8c28e83530d0619c4043830b095e0222227c53901420f1421e444b89660302221c6ab0899027604e8205012a008a219c11f00ee39a4281442f92fa148c4bb44238d5e11221f8c9490f1a26321d4c3a707520fc4246441181f226321f9c39507e51026221802687f7042c01183d109c50f062c583c087eb1c7c27e43f381b20fca067ce05019d0176156834300b90fce1d383a90b1a38e40ba43eb9bce03921e3c0a102b50f0608f84ff10ce1f6c03b419d833a0f043c5878517bd0f060ce8b790efa2dea07bc38f0e92087c1b580f687630ab41e043af873221a21c2cb890a522f0a0e1c39d0c91000e00181c282c7000c0b14365800610ba18ec003089d0c2e001844a825b000c09642e98006108a170c003082107a600181e883af000c0eb42cd80060ba2145c00306150926001828a83bb000c124408980060222043c003010d07660018408831b000c1fd40678006019a085c0030215061600183f48307000c1f9418180060faa0aac003078d04fe001887681cb000c1d840d180060eba013c00305c1008e0018026804316743b1401d86a61d84380400380060d9200ac6a107a5000e4a38003063a0b3409f891f052e04fc0e985bd0b6a060c0c080a10c8a0632001c31d059a10cc0c28015003a008c001867d01a20082001c31d059a04fc0c1818108a610cc0e985bd0b6a055432281d9030a005400e85c70046039400180ef070a03442c9857d01f208d41c0871b0a7202441e281dd0aba09da229c31d059a04fc219818508c504fe482813f063a0b341b2409386d2024a1b2c365128d10ce4a3846d1309103619a82ec86cb119c4c240df817a037c01f431d88a611ac4a14069833201a218cc31d06320d9a1a5c57101fe133a141c573087e152a0fcc57b03cb178c2f0851c82c7058c1e381b280a3014423841c38732089c14181c30e9e0e0c0f283c702c607e20f2c3830e9e0e6411381b31ca6079206dc39101b50b0e29182c2852714d42194147881a051a0c7c293031d0c6e2be831a834b178c76040a986b602a2003c835000d061e1a581a4804b061c01241b5873a06d206dc29501b5039e08480e681fb0d1c07e40a986ca02a2227c5911cc20c7c211442f8b22108c3b242cd87060b32080c0cd02010bfe1ce836681270e34049807684cb0cc41548264859b19fc17f41858306061416643c387060f0a160c331007909de0a582c0831b09dc0c643d586da15d40b542cd873a11d210bc4ab07bd054e1a0842e827f054c1668217123e0d144a3836b065e16f449f8389027e23944c2897b1c7a1e343c280771316265c6f8800b105e24d4168c2910745085e0a982cd0b6a171c1a38716827f16f42da8183003a171c0c08345068e04fc0ab814b0e3615ec25684e310aa16f42e384dd08ca146a0a9c947059a16d40c180150302055c0a58153042e247c472898511b2161c2b5878d089e262c31e8957046a258c1ea803f093e139c70282d11e2908d62be823488eb1acc142446d8f0a265a235c44f1309119e3c6898a88cb164439f4463923e0a3c49a41dd830606040ee42cd813e0b320f3c72703cd07d615481f488bf044c0f040f7901a03da22ac5870b1e16345dc4453928e113e3c5899084db0cc4136444d8cd61134719854d0ab2387c1aa865a889b0d441ad8e1f0aa2196a225c0871ca9112639b841e83c70cc40f1443989321102219c7131be910c63088a58885f06ec727442d82c6059401381591a310036144800d050510a61c98b4e884f0ab41a182e4884b1d1c2b78822882b10543e2431f845e0c7a211c7370e660b820f2c2271c560a0c70481e504ad107e2c88766882b37c43bc4317862e1de21efc57101fe0f7a208c6151c3e194c1d7404388e2010c00242c38956160427f412d825204b40f4409b8b0e0b0c2ca405780ae026a174c05705d102fe02b80be8517015c145424980ae0922044c057011102ee02b80ba8153015c054408780ae021a204c0570fe900a602b8028801b015c00643fb80ae1f9a033c05700cd042e02b810a87eb015c64243f380ae35821f5c05719050f1e02b86588767015c75a43b180ae118a1d7c0571ccd0b8602b85c8804f015c01341c99cae0c9c0e4413d80ae0b3409e42dd84aa20c20f6c35f06aa0b820f4c057018e0b720f2c0570bda00320edcbab0f0a2d720ebc057047a02220eac34314e5015e4c48057075d06360f2818d03d207b40ea8d9c831b076c0eb818c861b100420d8d3883b3001418681d883b736540ed8da280af015c4a58785133505a607d80b302d1091e1bb824702d90ebe4a5878d131d0eb619d81f2874b047c0bb439f881234ea1c3c39d078d0b26164887e80af252c1d788dd00ae23a41f983b30b0e0e340ba839d0d66215c4b9896701a61bf42a683c712420d54444806280af252c1b6856b075e1d441d883ad0fa637c4702887d02da02cc02b838712ce00fc490867f07d60e7c2ca83a512b5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c0e287710d2e0a2468a822f015e0604213403b9656288c1568343007e0bb43e28a871be2117c01d420995a627a4298829d144600fc20687c5150e37c41a2820884731c0c2bd8238891b14c45ec4447887e15b216bc44305ad108e2cc876685af081c261836505d21c2c16b433595a60cd458543a988860a8c07286770b36061219aca2313d210545da42cd8a821de214dc4230a09096622185510aa61ce42a54201963e07cc5cd41fb8ef22e5a020c0411745068e1b68334817715d405e83150f92204c3d1833105520b2c0fd803c80530e0c11382591c120e743a880eb034600a435b86b5017615541664137843a080409b4271811e008a12bc271150d089634b848c81c70e6c7278f1b0a1e1dea057c1050212008a04acdf1015d010609a8b7513d206445ea8a23071a038c1c1836d0e9e08941ce8227000601a404a8bcd168e01dc3e98df11c0a20bc2b483d5074602cc14d8e0904ae2a1c3398041032a09242c44225976a0b8c5854095844e084406e80eb012a111a071c0e317a9081e29a84ad075105661a2820681c72b4c1e68bb48007089c1c1839d000603a40718159098e3824048808903ba39520a7c14f044a137203fc195068e01fa0a7c535029d0a7e14f803e8b3b0414011459b810e390a2c4cb2b01fe2f122b6c58910f10ede2b6843f092a0eda2ccc60f0dd5036e06d882f06670e2c14a83330745079e15481e68b2f0e043b18e1f0e221c3403381850de2184c143433583e60cd440d45738fb2001a16ec38b06620aa416e82d081ef0a4419882a901ed105620a803e879b15d433080bd007e08cc1e6456f8522024a2b4c575060512361ed848c8abf10f430884348abb1a5c22445038a062d722a8c44309f615162d685448a971cd4043818509cd1516357830a8a872d146f88531082115066f982d186d60e2c16843ef892e0fba298c4430d66215c22e854d0cee079437542e787c2154c1b1808685cb3cd416941558682051205fc751073a03ac113837f070e17cc070816302aa115c05f416986be0d5417240c3832a030c0b482e6835706ac12d450b8a162d721d4c57b1a360ea2240c65d0901143605180ee89f3055421641b18d6206c2268cad90f0a2ab2254c4f90b291296358850c89030ed430d443981c2038c01142418376359c0184069873a164443086b506ca1d9439986b70e9e089c1c181b3087201a41204121895204843c68bdc83670e0c1ce822701d612042aa8001036619740648ded09a200a40d1870d011112061ce8227094a3b0c6f680c903461202217c42f139d14be702887f0a5b14542ca452b800603a4216433b807e127c19d451f892e2c02129c5670ad6276a0a1c3790cc61d1c01f80bd0f8a1f2c0a186650fee094a28bc49706750f8e2c383e28a2b125c5e04513893e12f2288c65d09cd026633d80988a1f186403c450d8c621bc2060c1810181132e2808b6485071d1c1414441892e1102236c6dd099504d6257813486eb0da41ba442d870611b20a9c39902a5001e1b5800686bb0d74216450b8f1a2e9a284c38b071a280a282c443070213ec0c0854f0b4619dc0c282e90181140e3c58ba88a031e2c5df44fb870206043b144f9892e2d92217c03f15610eee1718b6487730eec1dc842e89ef1e3458644f39c0a0b4a275c22b06c9139e1c087110b45111e0aa8e028463111c11844e185be05b226fc6130871136e2bc83cf09c5083e340820e8883160c22044d98c72009a26bce1f0b4615ec54143bf895a0efa0fbc5e103ed134e2a68f1083db132410c407f83da380a017c02f00fd133e6d984cb1ba61b3c6eb44cb8d921b5c6ea40c3832a030c70144c784ba17b412b44c5882a07ca261c44305d2009c357841e86eb0dd41b989cc897b15ac29483ac896b10fc06c8008895f12bc3c6878b17b512c61ed8434895f2ddc3c38b7889532dec3c08b76852715ec14944a78b22215a252c5910ce61a1405d82e91cc10466115811881030dfc04044a3895a145403d8ef688eb11d404c44998afa0b32248c583087e125c247448b81120c72244c5690ad62732243c56b0aca270a242c5190a2a04bc45a448396622f2c0f989ee83eb0cc40fa406d868e01b217fc751044e0bfa240c0bb005111f60ca8dec88f72d943bc8ae888ef02cc43744758d0e19d4013439f915e051c1cf8dbe867b0f3c19e4095868e065404a854488d704bc235446d8cfe3822235c12b0045119e1f4843488bb021c005445b80ce1bba132c0fb04c9113632e83b508b910e63428673004d10ce1cc8800876f0edc22d409d8c7202746b2442f885e10ca048c7531ca5003e048800e886702442d5442f81221e6a208cb090ef22ec206ac68101a90fce2c68bae84bf1f4c3ea880d102e097a171c58d05c50fc633180de85c71a6c06c87791c6e10e2127c65d05c6062412742818b0a125c21f877901b21a84140421b843621fa1e3c06705110eae04f80ee87531644256857b0e9e147470f870f06a20d5c1b286571c650e9e29c83c686c7178c37941f98c6e1bca048c949130e0fc43c2899912e202442c981f90d6624dc1f988e6854715ec072851c83f3261c048836307e21e144cc878b132638cc709844d0b22239c38f897d085e10cc4a0808703f21bc2048c98706c61e144cc89710b06236c2b5809107521a5c7198e130b221c7c151897c8123) (ReplayFast.packedGroup 6 0x2ee5958b75017600c44f48b47178a078c0a9803a82ab2a0c1a8815c81772cac0aa803102f22dd41b8829d17b227a45118bc5161616242c78571060a1f1470280bb1062079c19f8a8682f314c4585415582aa00565ec8b7505220054511403b80762e8a0aac2610062110c0aa823502f21a5c5ba829114460f4c5da417982f60c2a0aec0f508e204fc3b241559746017c5ba41538afa19f4133413b888615141d44103852e0a4452540bb872e37c446281d103c2034c0898899020602ea09cc1e90271005600a8bb48247047c09d807681db14d425680ed0b220c7424587330e16048a0a2c53900e500c60188b74827b1c7c19440918a7e13fa041c08308a619c4341870b01120c2a018cbd500622b4a026c57d06860ab40488311009a06c40a9409187020e7438880908107020c22982a30e1e1adc18540318062288a09cc47108e60f442228022806300c40bc4123835a1212018c031008204f40918125824a19c4341848b05d21c3422541258afa0c4404184990e221adc18e4123824a0fb41c6829904220e8c41788311be238144f481390b2214d4256814501f605ac29e81730226048a0a2c4ad0afa139426d870b091504e61c6829904220e8c4188e05037e2caa091cef90e66122c076c70f0679024638681bd0112393c18f81c5030100c6020857d024a00c40768381027a0e74048832f01ba027c3b18e1f0e221c343388027011206d4709860f043103b6108809185320e340c2403181220104092839b00620e0415680ed065e0ec40cf870d027a02240de831f064a071401340ed87020e3414c83a3105e37c4076812302e6044c21381d50e2206f2076c82f1be20e3414c834301da044c091817281db0ab41c0839b01da06a40a28011039103b61c0839b0afa05541a08e5d1e36080c17081b102b900c6020813d00620cbc0f3809f037608f410c82130bce022418f8087075d00c6091838d053204941d1803101d9048e2c583f280630e3409e8299024a0e8c4178df103ae20cc3f988311c0a048c59580d30226010414c835500620d4c1cd89e9150e07cc0c58bc5027207f40d7832d051a114c39c86b501c9048e1c68299024a0e8c4178df103ae034c0918b2a83af02141f981748247044c1c68299024a0e8c41987f310623814020813d0afa048c1cd89e9150e07cc0c58bc5063604e40fe81af056a06f62be82e1063e021a09cc621089e0df2091c1bb01760b841434091824a03ec04889e9037a21c40918bc502721f4a0dec091042202441c68299024a06161d1882f1be2048e5a38077179902461c680410afa0a64092839b01220d541c0813d02460e8c1978b2b04ae027c0dd823d050a08640f28088824704f409280fb008202441c088311c0a20bc6f8838d030a05d40b9835501a6044c1a9814b01f604943fd81bd024627a40dfc1f3178906f6083810b03d235ca048c04107360e342be8299024a06f41d1832f1c3e19c434181b106161d942ad813d03ae022413d8090837b010407d838d024a20bc4188df11c0a06140b98113037e0e6c2be8343037a3c6a0dfc38d105e37c409280fb106238140c28173022605d40698041027a05640df81e784ae2caa0dfc82f1be20e3409280fb106238140c2817501a605cc0898159029620441cd81bf064e0944153835f056607a46b9810b03ce048e4de81231649079e165818b150d06fe2be81bd9c3e06c63388683010d061629e858b02d6279209ecb0b031e2ed208ac68309310306170876481770e641204081868611f40ca808100db016c11480ae80c3010401d805f13d20184585836d017611545958bd9176a2d1c21f87790d4237c418b882f092a0ccc5c5806d150d02ee33f8443066e0f842a68b2b03021abc211406193d2018459581671789018605d867f161612dc22a857502be2cac1a180e717b21d245da843f0ef2036435087d30fae0c5c41187a1092a0544255849317160f640308bcc817719fc22182e7066d0296035822b0e1a04f2030c0a10a6e12c202fc041007627a451183370af60ae4585858907aa1f146f88779176900361ac835f0562003201dcad300820cd401d8061144627a40af836b071a00fc3e28df1118a02943a4876d0b1e07840e880d300be2cac5a38077022a2f3405d832f01ba0bf417887710cca1a5c10e8289050e06c406086f1041a080c18740bb855e00fc3e588510fee1f1440a88c5017a15d40af836b05da00f454380bb10e22f144c187490e4a1c8418086650442088c11d83b908c210fc5da40bb8ee21a5c14381af01760c22052c9e9007e1f146f880a500ee2f642538bcc8183165c377854f0cd603040c240bb837e06f41a383810e9e0a9c07e835d004608b41b3827d01761c340c08185046102ee153834d0702093c2d140a5807e1f146f8838d1692117c06e82ed14b5018656982b9042227a40528a23071e1d240af8369057200fc01e87c50f92204c5a382a903ce02ec3328bcd01f6162411c8060814b27a415c8211091a0d242618a250572129c00580a513f1130e1c6840d150d12364f48a23071a00fc3e28df117b2117e42b857f02ea034c0d8838706aa0346221800b10ae153406840a5852e062c05281a71ae900ee020833513d212341048ad30a620a741cc803b065e2cac5118381055a163c01f87c51be223140f081d10226034c0ea81450ff6)) (q (ReplayFast.packedGroup 6 0x168c37786f30a9a178c357863d0302009c02486fb06b61d92014c3830cfe168c37986ef0bc60352006c47701dd00063a8839d019203ac01484390cba1a1400680011bf504be09780c182ca0302083c533020d08c61b9827883f30e3420641338266272a0d9c74f0365064633c81f8827304840c840c9819204e2018c357006108ae2db854480570ae401542158722097a010c753004107860508539078a085421a8431087901ce1e28072826307cc3e28df1022604c411181e10851088e2c383c8844316042c38a0c8433148c5e342058d2e0f5a0e0c67d0ddd05160508539078a157c2bc867d07d60512083c0a1078a10d43a884ad0b22070410a83e9020e05960b282048337066c5e7421581420f140e0843507d2042a0dcc539037105ae0b58aa703e62a6a0b5c03f02d62d5c07f8b1281ef0e1c1aa80f6840b15e42b184450181066e2938b9081c30cc44e0406f85ca01da011c347055a06ec10281710336008c070806e8407080c142421380ee2ce2106c6b30ddd06f60de89e684132b442918ace8403149c2918b8683fb049c5e440738abe10f432085e30bc201ca058c22d01c2111406380b083bf0a2c283843c822b16b42d7811480eb01d40ef41fb8806372a0c3c4a5030607e422d416b86ee15ac0b54139844e0dfc22b40d58d5e191204cc7390e6a061a04bca270f1a284204ac0cd01a901762c3877909360f9a01bc09704e100ae02e802b02ce00dc04a8a210f161e145e88bd304b2279c5a2836d01322b4402a8a850822036e6f98332813310545d8409580ba2dba01bc05d006e2e7a02ec0370056059c04a81390f1602640fe819d026601741b68b4d03f62b5c265859101b2125c1f184b50d2e1c7c39b87331c6a036c0c6835b08fa2a2a0fec785053627bc0fe867f1782005c1f141fd85361e142688415178104e604a80370056059c04c813903fa06742658591092e0f8c25a86970e6e1ccc0c686ee83fb0a6c5b2828116f504e604c813913962ab40fdc03f0f8a37c43bc84ca8273026414d8b6505021de479a842e8133140c14d81da812b00ac508878503ae0a6c5154037806e00ac04a878b024e2f4204acb6f006f07ec0158167024e067401b80990f160b140998ad709960a4410f856b024e06741f6878b169a16441ca80d907a6025434b87c5105e38cc3b384491bd60c0c168835906a21ccc0c180fb01660cbc00980d68133049c26583950b0e03643bc87d30fae37c470288bf0ffa21f409c403786fe0afc0668099006d04e6093819d07da2ce44e58489155a0b7c18a816b016603ec0fe8201095a15e40e08b7914ce2d5424d85950a42139438182af068e027c3ae815b0cba04bc09c42018912299c1a3809f01de07b431e82b708ca2d520f6c1ed0de107f610f828f100507ee015812703ad07a61ad8351057d075e508878b145107563bc87d31c0a091c1e9402b82ce00ac5e781c58f1a2dba015c1210b220fb40e28a2716ee2d2c4f581d50a160db409a8871178e15940908bbb09421de406c8415096a1f4c56a871f1c0a00ac06d8a8883ab04d41c081210afa006c3b4867117762b541a784fb0aba0f4a0e2c1350f1a06b650881ad0776142a0d6c01b155a063c5b2416780d62b6a061c11f013501ae0e280c3035201ac43881671611030e0e280c3140606a4438812705ee2ba45848af9071a1e14588825915c6047c28f809a818707140d4806b853606b4574402b868e027c061864f00d600ac38684de838b13dc57441a983522ba2087c10f1cb906fe5b7852716a906f629189e2835b1e1458841a98f162c3a0d2c0b3002506262c085831761061e23a802682cf148c58341578cfe02cc0d685a282a31e2c597414b8ad615944f141338f1627b2094c517007d0146066868100a20402079c7390e6a060c00940a987321acc11e80a9050903062bc83fa814b069476085e90dd5019e089818680c304a411b401388e239441e784088023004c008813280bf351c16384051a7d01060a58157048a09da01dc1510cfe019c1f0403786b613aa015c151032a0e0c70f85a3005600dc2a685550e1a03cc71987650c2a009a018c5550ab6030410a4015802a006c5ba8a23002a010402f8031085a02cc1e18167047e00ec15784f900c227a45d18bc5176a2e2c1db82330ad10186047853708cd00ee01d858f002a010402f803104d610b405981670e9227a45d18bc5176a2f3425583bd0ad100c60188b7480ab19fc23e809f068e029402a405f802a01040d4801500be01042958211078606245ba8b2b06d227a45e28b47055209e202fc061141e017c50b4061802a010403087d31c0a06f40d4c57b066d018601d81d1035201840fd8af4837b06f4030820113b1017e02f8a04837b2d9c58b81f3138d010600a801b008106b612d825d0be20d6c139403b96ea005400d8bd90082005419b854d10ae00c65118061174500560188015070203e401d41a996c6036457341a38cba139c2d180678dde1c3403340f780161acc068861d050d00ee01d8b7481770a5c0d1401595a62cac5ba80bb006200ec33e817b006202ec00a803b030a09ac5a38b0b01ee2f620c2c67d088603e415183510d5e16647094015806202ec09d801516ea2c2c5ec8209174619f40bdc57b0a3a1bbc387870b00cd05e60708d14802b00c405d813b0029054e3e982bd04a9) (ReplayFast.packedGroup 6 0x1c0c032c3df1631015600789cb02be2da425584ed054a076c243858116f61d2458c80ff02de1f143e48e05104e217c43f80650b29011e007819c807301dc08f816106d2024c19882a9042900ce0a88b188053060c377400f8b02003c2218029008e0e34037856b007204ec2bd8871066e061402a80f700161acc01980d30e3e19740ba87d31c0a0c0c046826d16462c840318aa0811b2a9405e8b3e80ab15ec19b88710276160404680550b26026404a809081332b8c14f8a98812b10fc3bc80d9082a1f5c5528aa10f4209041364055827615ac02a8b01012315ec19b887102762d04564856f1645023657c8b3f158615bc5904055871a1604119849701862b8a01cc00f0052011c037856b071a1604276803901ee14c400586b310ae034c38f854d02ea0cdc3e98e0506060154291808d0411015602a80bd038202341d28b3e807301bc2b584ed0072148c1008b070092082404683030f8a37c43bc8bac811b110c05980bd173a03e433e812702aa08d201cc06f0ad60e342218581007203e433e8127046a0d443818a8302ba02cc18187c50f9237c442f8175012203645d6808d164502465838167011b12ac1a5403980de00e412c808d173a2be45cc84c5164102362b5858100ea2eb45808b23095607cc07f83df0f923814381885f10fe0f842668ac90b2a114406f40758ad6125c1198595160e086c0b34055959e0e94552403980de15ac1c6823b023e01dc04d87d31c0a00e45cc849f007e2e140248ac8807301dc6f8882f06da058424b8b9d15f20a8419980d9164229e402a8039158501be037813b0af621c44e08337137e26cc13680930e3e0a4400589ba80df0e34276814b037a278c25589df00ea26ec298806f001501d62c082330ef2276c3ea8df1003603e43cf887d13660d442ca8291043e014c05b406f8e3e0e944e040478052003c4e584ed008e049c11a818516321c0c152821716d1011e2768b5d00de0a945b4804715d214c40058b3901aa08da037c13b0af62ce419b806e808f160427682a504662d92014c00f09da26840148127046a0614503870305de085c50f4029801e28444d084ed143200a429382ef142a04ec2bd887114160cdc503838913fe103419889fb007a18f414886f10d66280a014c56b0b0200a442b8a1d0a9a125c19b8595059227fa014c509140600a450f813b0af621c45058337140e0b044ff40298b0212ac02389ff07c20124381802907be281a023c56b007e381443f8595092e2872019c5990545003e0858133001e1e2c0eb838d008e06a400586b310ae1bc437784cb0e3e155c2f0860f0cda060c22e86fb169a047c03b826d0fa61f545978e050f3e37ac01980fb03fa02343df82390a420242023c00f0216075c1c6813306da1e2c2b58047169a0e6c265877901b21f4c3eb8df11c0a1ff4417816d016601d456b81190d02040437980f50bce021c3b2407584560e6c148821f05a23b1413a832f0d2e06bc719823d030603d2023c00f0216075c1c6813306da1e2c2b5815f023e01dc3e987d51be238143cf882f02da0ccc0598a8b0756034c01c8ad7041e08e42658527012100e603b8df1105e1f5c3fe87d9023e0e34148821f05a2001c13a8547196a0bec2c98038801f04cc2b5810b09da003c00586b310ae02c40eb871f03d61bc4377854d0ab21784307866d010e2ce41c9811f00ee07b43e987d5014218f4702879f09c200cc059846f030203bc2158047054a01d4531400f826615ac08584ed0352075c0078119019a1a0407a84cb0ef2093c3ea809501d61e7c1bf82bf06b61d9438f80991672047c0198b68801f06a408581d7072a04cc2b5858109da2ab416f821f048a132c3bc87d30faa37c4702879f10fa138418980b3017202d407d824f03720a942ca800f16f1014e34b847f07ea384a007c4ed054a3814265815f0b021d1c113817d101a2da408b811d095607cc007842500a611e437c84fc849f08e40df805c848b2ab40d4810b03ae0e54099856b02be13b408f80770fa61f54702879f09c20c4c05980fb03da06e4152809b16f2089e2c08b6909560b0c2128479099507b603b87d50f3e047c2768239037e024426541b583da0eaa085c50302161e2c0da800b0d66075c265871f044e2b5c05f8b2f04da091c5a642278266018c32e86ee836b042c28182d90352075c28085810ef2125c11980d907c61f4c3eb85210a4e1a5c42787a10472124405083db0dde120421a410b8a0604cc16c8581036a09141ce800b0d66215c0bc84cb0aae153424b843f049e2ab405f82270dfa02942f980d30216139429085390b2a08e4191887c849f018c3318b78848b04cc0af85030352075c2658581046603643bc87d70fb62de43d0828309de12420dac50302660b642c084ed054a075c12281a900161acc26584970b2a21f443f81b51c0a00fc556824783b21bba122c4ed054a160411984ca848313c4247423f8d5e1bc211dc581167e2b8c5a08b430a4608ca048c58109360f74048809a84732d543c58b92846f1c7c1d242338ace0fba0dacdf109da058416780770e8e2ccc2238b34830302840f080ee804b12e4437402180060e741c182270062387c3b182ff00421a1401281b5038505962c18585178103ae107805081ab0e4c1c68b3881930e0c33f84d701a100a602a802880930e0c33f8443066e))) (q (q (ReplayFast.packedGroup 6 0xf345748069155900960e28b6c801f000c018878b001e0094017812701f2006c5948a0706a22c8c55084a71c6a08140b3402f805e129c14d8167140e2c8459182d70f9a08cc4df8b270a52105458e8049154100be5948b9f005600ec43883810f9a2b4406889e71762014c2528384804b00cc0128bd0801f00c400182b9008e110c007818501f208d400d867d02960d443818a8302ba02cc02a8bc314422b444f3831503c6150c3e2400f86d20134253859107da0b5c12985090f9a01440b0805d160226ec57c8b0715c607cc21f849700ea008407f81e304460aa419887cb1c0a1f3c25d84c115de003c08d8851106200b422c80a1074600bc602405d80ba2eb45a089df03c60cc40f987031c0a0f8441882d1159101761b487790fa6381402e81f3173a2d0c1548331001101761b480e113b62704154800880a31f344d08a031416287450f8331004207cc50a8e05009220c416889fe809b0ae45cf8a21071a2ec40c489e7009a2c2406480f715a2034c056803e809b10541198ad100920cdc2bd8384808f00c41b482b90f16000c5e884a707da06a45a682a90662011c0268ad703ae0b34280404d823207a4028810103320d92023c0310f16000c5e883ed169a129c0d485910a06075c280800987161de421f849707c603643ea8df10012205c417871f074609a415540318006011c018804d05362c62026cb15005600ec093887104422aa45ac82a516c2014c4e240478006011c2218b6f009a03e411a867d06a201561b18364809b2dbc2c884a705ae0ae450889cb06e601343e28df108f5013617c816b02da0e0c0ab404782661224023800316de129c0d481d700062dbc2c882b909961de43e98e0503e60c145b480fb095a14d408384db0f7e3b04242841e808f000c5b784a70352140c0eb83750266132c15d8591092e0f8c25a87790d2e1cdc39987d31c6a3814279835106b605b40c68dee806300cc5b78025894e00aa010c49b0979007602980250059003e0f883048007003c09c801d0f1a00c4007813500062c640008aad09da21c415289cb0ad62d9424e8581012e0f342ca850b10fa01346f88212803b000c0078135165a21c40078bc7043200c409a8003165a000456a838113d62eec2c0809700a6142c08a857d009a1d8c5a5870d0726047c044813d02ed000e0078135057200c42c084ed012e000c3c68b65139612742b58373003a15ec0108aad079a142c058808301aa2ce408f807701361f4c29081bf1c0a02840f0816d00e602cc286401d8ad62da415283ac8007003c0188097026a16044f580471696000c56a801d0106142c01f87c51be22ddc6f4838d03f2044c0ba8a8901a6056200ecbbb026a0e742c0821900a6142c2be8bc7042e1c0c28e87630d0606c472a87650112155c00e40538ad604a2023c00f13d60dcc2b58135057200c41ce8b7700ee09b402387d30e3e15ec70283290eca00840b686b50d6e155c56a80bd04920a8c2858683003a0222023c2a1178d00c6018800f024100c602a878d001e2eec02a800f0f1a01ac5a58a2713d615ac586838b008e13b43bc87d30fae1f546f88e050ffa1e7c43e8deb060603ec0598031178e15ec02981b90a1610541f18ad50d2e0e0c72a81dd1c3d014e0cd805d172100c61cd80310ad62c343a785810a4612ac0f982330b2a2cb4285805306860ab41c0801b0ed206c41b3834f026d01ae00780550f1a2eec00780550f1a27ac1b68b0d144e01dc6f8882f06662a242b587d31c0a0c0c0598deb01f61f5440b87d70f42047c1c5804701b201ac5e38871165a024c19882a9069e0c1c00d82690882142a035c0770faa1e7c08f856b161a148c15082c301362cb423f807f15aa0d3c1e9405580aa011c00781ad15d101560078b76808f003c2574019872a1d1c0af817302a60ce2007c00f008e006409381db10e20bcc2c084ed00aa1e144f782eb00de134401d806b145608cc5e0406f8f0a049c0ed852f007d015600780470032049c0ed887105e6160427682a513960154268803b00d62d941198a1080ab049c0ed803f1c0a21fc254404382f62c4200cc00f008e01bc2bd833709a201543c289ef0b02006433e8145046a2e54293804309362f02021c56b0b2a21fc7028303016611c402184d50496374200cc06f008e003c02a878513de15ec0ed8091066e134401f87cb10a216040468527172a02842c9852113de13440ed80bd09da2f0443783b5087a10d4538873d003201ec6a884f51a99024619b84d10f0a147432e8063178102362bd833709a200fc702887f0ad61e14296406f80aa003c3c289ef0ad62cc4023858109da2f2c1758483042e3814381887f0b2a08d43c2851503b501962bd867d0a3a01945aa83c51bce039431886f280ab011c00780550af60cdc4e584d100de0514050853903b602f401f87cb10a202342c980050c7a1bcc226843c811b003c4e5804700aa01bc0a281db0af60cdc268803f1c0a21fc2b58581095101be0238055001e272c2c084ed037e2d54032c57b066e134403281db00de126c5b2406f8af619f428e870b0ad60cdc268859510fe381437786f3062a18340d240658ad60cea002cb1909a2299c0c58005034e20942d685af0545015602384ed00aa15f433e851d0e060a945b489cb0956019202ac047001e13b41528b690956272c02a84d107c2) (ReplayFast.packedGroup 6 0x261a2800880af028c0c9402f805e015a039c40b006501260418073052a012204ec4ad09463bdc09580c080fb158403e40459aee011204dc021026902661ee8032812f09fc0ff403f887600fc0194023886e008c01940938cde1aac377408f899e023c36f86d91b71000600080bf026901461b7837900a1001629a815f05520da41c4877901b216343e987d70faa37c43d08817105e00141318269101a152424983db029d017e06d877880b7072416d403f807e017c02d80931a8101be010806e812b18cc26c409380be10046a4405f807e016c20b83ff1a85016e20d841903f500fe02f82c7083a101c6e4402380460e7c0a3830c805b021c071402b86fe06840874023873e008c20783f71a85008e69e84031b81005618c882a801300b40ca802b02fe031402d859c8007008400a80030012067200ac021002a02fc0ce4015865e0084026819d006a0ab40b883990d6605e405784a700b2002c39a822b004201bc02385770046006c0b087470de21bbc0e58183015219140358321074e00fc21f801500c502462f285eb0de501b60a6806c811f11b426786d50dc63772046c7c51be20222045c08f013e0732022cecd008a0d82036c3d500d9022600e87790069000e00181e68107000c081407b8006084203bc003014d01d600180dc80e7000c54b406f80062f5a036c003174901ae0018ba280d3000c59b406780062d1a032c00316cd018e0018bc480bb000c5b5405980062f3202ac003141d014e0018b1680a3000c555404d80062b4a024c0031479011e00189e88087000c543403b80062eda01cc00317a900d60018bb48067000c5c540318cf60932017c7530eaa009a016c19506fe380c0368e5c80570dfc1a3819701ce03f431982b103190066001800d16e9001e06c8006802b15b43e2400d8006003400a89e917ae022c0018a2300062f34012801517ae2cac2c5802b1746006458586b300161bc4377871f0c1e060c1368735168d0066001838d17ae1d1c0af829105ba2d1c1cd8bb50ef2036416687d30fae0cbc00c82550ffa019a015c003071a057c331803f0286037c3e2821d16160e1c6f88034801b000c5e68003001e00ac01089e915a62f6409a80031446000c5eb838d005a2c2c35986fd0386034c0d780850fa638140f9801f029a2f1405980fb10ae002c0f580a50aae153438f84e509d2003429c832b168e076412d402d80062f5c3a38039168e00b4001839b17ae1d947198bb503b21aac3bc86f3010e1f4c06781f6805b000c5eb874700722d1c2ab854d176a1de43e98e0503e6007c0a68bc5016603ec001822b176a00bc5d1802d1716028429c80ef09ca138c52c8ebf07960b5472a86e70c7a06aa017c39b0d02033407980f50ec900b62c58779087e0f7424a80d91c7100ae3b68025833a00860018014803b000c585401b8006288a004c6b3073a002200bc00316e9003e0018b2a800b0cc4002400d85520e4c0914009845606ec1a28285015208b404e400586d2073a001c003001204e40ce80050f0a2f4c0068127003619f411a84d10e062f040b28a2b001e010c148801707a5003e1c689ef16622f2c24181e302621f145a78df102ea1de40698b1102b202ec546400d800a1e14004800317a6067409c81db13de003c00682930af614d45158b31066e02441c684d10e0602f4206803f151a1f143e587c91be221444098de902ea044c0698bc10ef221bc58883b502b20efc1328b4e801b002400287850006003c0ce81db13de04e40068b31005600ec1c084d11782068c031400f8b0e28aa006c0050f0a00240018bd303b627bc5e581f30f9621443e288531be204e42898b950a6e0284515838d02ea034c5e0843f092e03bc059805910de19741da86ef044a10d2002cb650012067409c800d1422284c4e5856b0036134411a867d024e003c5b480650e16164c002817b0dde1bcc57486970c6603640ea801301d2357a007c00300122dbc0ce8139001a284450989cb024e2c6411a867d03e604c401087c516aa37c429b877915d2061c37984b30df6146428d842109a500360048003033a003458c89cb005604e401d84d103b6284c4388b6916f61d245b283770ace02f40b687cb10a21f3c0af801c801b00240ed819d02722dec4e58a11001a15ec19b84d105a61f146f881d101a62d94140806315d2197470f851d06a20d54387870b078d0036508800916f616144e5815f0e92076c2b38b6903e61f143e58e050f9e37c4428887f03a2034c2898b5501422d9424b802d0b2a12e400640098006003c09a80250f1a2f3c004802f008e2cb2017c0250f1a003c4f58003179e002404b878d07da2d2c198813500362b542be859117760b34586839d01da1d945e3803108c5002600780250f1a000c5e78591026a142c4f58009165a00ac0d98149073a1ad45dd8ad50eca0ba42888062801300943c6800f026a27ac1b68003179e025c28583ed16960e242c882a906622eec0048b0d02920e7403486b50eca2b541748063007a081c1218231178d0096007813500060094019802f1632011e092802a8067272c0078135005e006c5568b77012e161c2be8003004a16445b2818f15d205241ce80ed0d6a1adc3b28b6905d21ccc018802103ca14745aa813f0142077a018c6830ce20ba2017c00f026a000c01280970a162ddc4e58b6505c6)) (q (ReplayFast.packedGroup 5 0x36400840138a120dbc1d1882f1be200ca004c00700061d44010807b003200742c884ad0a6a00b401180830af2041c39987370306004c06380cb08d6137472d8009008232b42344023805a01ec023850900d600f4026401f8c6608fa008c39502c215cc042400780220834023800700de000c00d803900920234029806f000e000c04f8011029a007c07d80b3075612fc0ad853b0c7a015c264802a8023000c008803900de001c01180510035008e003801b004600d402c806300ce12ac0528099078100460038053007602d404f8071004614ec022803f002e012c0ad801107423c2405080288097042417a83a10011008e04f800700a618f402b83f90046012c0da4053865e00ec01c806f000e000c00d834700a3010c00b804f80ee0144026829700b203c4033404980a202c201dc047000e000c006806900aa019402e82a100a500e6001806f000e00640008019008e006c1bd80890fa6381400f814d016603ec03f80b0800f01bc00380468067022400d40078066006c00b800306f6019c01a8007009a000400e87790fa637c4702882f003e053419980b301f601fc02140078b22001c3bc88570039001e0af87470b221f6442b8007003900ce1f68047001e005c03181f500cd00ae376808f007100a60398dae802b0d1c0064009806636ac6d880a91a69000e00b80290042000c01b800900420e6c023809b003a006c1f6822b001a0ab41a1837f006a1de43e98e0500da03ec0cf80150056393a01bc04700d6007400d804d07e2105401d402f803a00b6148804c802b0d0c1cd802d0e72071c0308014805b0e6c03c8f1b0057076439a82ad0736021c01786ab00f900561bf8343055a1d4402d81cd02c600542dc8229076602bc01580d680130274004809a8007026c0018094805300b404d86b3005100b600b8037019a026c1f681190d020f94006808101ea02441a1802c806f005c1cd809b07da08ac0068343005200dc78d8e4f0eca04b4027808b01de03d404b8141007d00de04d80290d560d0c11583ed0e6a021c0c1819101221bcc1378471039618e42f380c7020a04340248043006e14ec05081ee805308ac72a8735005101c631c8070813b0fb400c4095808e026c115800b0d661cd4014801700360e3404a8043048e02b204ac433045e025437840739a6a02746d540338066029c0398d2e806734cc0198da88143028469980a31b59028605080a71a61016e1cd82ad00b502d603a80168163010c00b801d00ce0ccc00d820b00b102b603582ed009900ce20980328153103c01940a7883200ca052c5250065028e203803281430ffc019409d87fa00ca041c5350139) (q (ReplayFast.packedGroup 3 0x4641f280f5079e002c0068001032a0042005c75105d2020a002c025000e01dc0048047004201ac00981d3003600d40338093003e002c00e80890fa61f5470288170ad201b405980fb006201fc013807b001a003c3998591055200140db8ef880270094037800901560046021836f0036007401a805f00cd002600480250016009400181d3016a0024037801b094e013a005c0030d660e7400384a700161bc40068043002a183c3a1810d0df604440b48202801300840ce802f003a002401080368013001c004810d00de000c3a88013065e01d404f80110b2212b429a82af025e056a008c01b0e8e0134033803500b2) (ReplayFast.packedGroup 0 0x4d801700420004001819c800300240378025000e001434080cd0202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34609 : (runProg 6 (evenMask 217) (s34609,get4 s34609 0) p34609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h60 h64 h72 h76 h80 h88 h103 h104 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34609 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R (R Z5227 u79 79) u103 103),Z1018,Z1018⟩,⟨Z1824,Z5994,Z1824,Z1824⟩,(R u49 Z2587 49)⟩,⟨⟨Z141,Z3761,Z141,Z141⟩,⟨Z1194,(R Z5396 u103 103),Z1194,Z1194⟩,⟨Z1984,Z6368,Z1984,Z1984⟩,Z2776⟩,⟨⟨(R Z480 u12 12),(R Z4282 u103 103),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1376,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1376,Z1376⟩,⟨Z2212,Z6634,Z2212,Z2212⟩,Z2942⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4692,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z5757,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),(R Z7523 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1050 29),(R (R (R Z5300 u60 60) u79 79) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,Z2628⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3816,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R Z1225 u8 8),(R (R Z5440 u60 60) u124 124),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2044,Z6422,Z2044,Z2044⟩,Z2807⟩,⟨⟨(R Z533 u12 12),(R (R Z4360 u60 60) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1406,(R (R Z5622 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2242,(R Z6736 u88 88),Z2242,Z2242⟩,Z3012⟩,⟨⟨Z926,(R (R (R (R Z5070 u60 60) u78 78) u79 79) u124 124),Z926,Z926⟩,⟨(R u64 Z1624 64),(R Z5807 u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2495 49),(R Z7636 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R Z5329 u96 96),Z1107,Z1107⟩,⟨(R u45 Z1886 45),Z6134,(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R Z2676 u124 124)⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1321,Z5477,Z1321,Z1321⟩,⟨Z2150,(R Z6486 u88 88),Z2150,Z2150⟩,(R Z2838 u103 103)⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R (R Z4503 u60 60) u124 124),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨Z1441,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1441,Z1441⟩,⟨(R u45 Z2299 45),Z6849,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3048 u124 124)⟩,⟨⟨Z970,(R (R (R Z5135 u60 60) u78 78) u124 124),Z970,Z970⟩,⟨Z1736,(R (R (R Z5836 u60 60) u103 103) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z7735,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R (R Z5365 u96 96) u103 103),Z1148,Z1148⟩,⟨Z1949,Z6218,Z1949,Z1949⟩,Z2750⟩,⟨⟨(R u72 Z329 72),(R (R Z4224 u79 79) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1354,Z5526,Z1354,Z1354⟩,⟨Z2183,Z6558,Z2183,Z2183⟩,(R u64 Z2858 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4608,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5726 u96 96) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z7165,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3202⟩,⟨⟨Z996,(R (R Z5171 u78 78) u103 103),Z996,Z996⟩,⟨Z1788,Z5875,Z1788,Z1788⟩,⟨(R u113 Z2549 113),Z7844,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,(R (R Z5253 u79 79) u112 112),Z1025,Z1025⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z165 u12 12),Z3773,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1198 u88 88),(R (R Z5412 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1995,(R Z6372 u104 104),Z1995,Z1995⟩,Z2780⟩,⟨⟨(R u76 Z499 76),Z4316,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1382,(R (R Z5574 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2224,Z6654,Z2224,Z2224⟩,(R Z2968 u60 60)⟩,⟨⟨Z883,(R (R (R Z4700 u60 60) u112 112) u124 124),Z883,Z883⟩,⟨(R u29 Z1554 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),(R Z7541 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨(R u93 Z1076 93),(R (R (R Z5310 u60 60) u79 79) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z6078,Z1854,Z1854⟩,Z2651⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R Z5458 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2056 u8 8),Z6438,(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z2812⟩,⟨⟨(R u76 Z541 76),Z4388,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1410,(R (R Z5640 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2253,(R Z6806 u88 88),Z2253,Z2253⟩,(R Z3020 u60 60)⟩,⟨⟨Z932,(R (R (R Z5085 u60 60) u78 78) u124 124),Z932,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5814 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),(R (R Z7644 u88 88) u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,Z5334,Z1112,Z1112⟩,⟨Z1924,Z6154,Z1924,Z1924⟩,(R Z2680 u124 124)⟩,⟨⟨(R u72 Z285 72),Z3882,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1327,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1327,Z1327⟩,⟨Z2155,Z6506,Z2155,Z2155⟩,Z2844⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5701 u112 112),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2309 45),Z6863,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z983,(R (R Z5144 u78 78) u96 96),Z983,Z983⟩,⟨Z1751,(R (R Z5850 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2521 113),(R Z7770 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3725,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R Z5372 u96 96),Z1155,Z1155⟩,⟨Z1968,Z6254,Z1968,Z1968⟩,Z2760⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z4244 u60 60) u79 79) u124 124),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1358,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1358,Z1358⟩,⟨Z2187,Z6578,Z2187,Z2187⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R Z693 u16 16),Z4618,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z7390,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1000,(R (R (R (R Z5184 u60 60) u78 78) u112 112) u124 124),Z1000,Z1000⟩,⟨Z1800,Z5931,Z1800,Z1800⟩,(R u113 Z2553 113),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,(R (R (R (R Z5265 u60 60) u79 79) u96 96) u124 124),Z1035,Z1035⟩,⟨Z1832,Z6022,Z1832,Z1832⟩,(R u113 Z2604 113)⟩,⟨⟨(R u72 Z173 72),Z3795,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1203,Z5421,Z1203,Z1203⟩,⟨Z2001,Z6386,Z2001,Z2001⟩,Z2784⟩,⟨⟨(R Z510 u78 78),Z4332,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1391,(R (R Z5585 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2233,Z6674,Z2233,Z2233⟩,Z2990⟩,⟨⟨Z907,(R (R Z4722 u60 60) u124 124),Z907,Z907⟩,⟨(R u29 Z1564 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z7553,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1088 93),(R Z5316 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1864,Z6094,Z1864,Z1864⟩,Z2660⟩,⟨⟨Z244,Z3852,Z244,Z244⟩,⟨(R u93 Z1287 93),(R Z5463 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z6458 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2820⟩,⟨⟨(R u76 Z548 76),(R Z4402 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1414,(R (R Z5651 u60 60) u124 124),Z1414,Z1414⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6820 u88 88),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3025⟩,⟨⟨Z941,(R (R Z5097 u78 78) u112 112),Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7660 u88 88) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z5340,Z1127,Z1127⟩,⟨Z1936,Z6182,Z1936,Z1936⟩,Z2705⟩,⟨⟨(R Z298 u78 78),(R Z4126 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1335,(R (R Z5496 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2170,Z6522,Z2170,Z2170⟩,(R u64 Z2848 64)⟩,⟨⟨(R u76 Z607 76),(R Z4558 u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1484 93),(R (R Z5709 u96 96) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R Z7014 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z988,(R Z5148 u78 78),Z988,Z988⟩,⟨Z1756,(R (R Z5860 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R Z7798 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1165,Z5378,Z1165,Z1165⟩,⟨(R Z1973 u104 104),Z6274,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2768⟩,⟨⟨Z406,Z4258,Z406,Z406⟩,⟨Z1363,(R Z5551 u103 103),Z1363,Z1363⟩,⟨Z2197,Z6594,Z2197,Z2197⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5741 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z7494,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3237⟩,⟨⟨Z1004,(R Z5194 u79 79),Z1004,Z1004⟩,⟨Z1815,Z5958,Z1815,Z1815⟩,(R u113 Z2557 113),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z5282 u60 60) u79 79) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1836,Z6046,Z1836,Z1836⟩,(R u113 Z2614 113)⟩,⟨⟨(R u72 Z179 72),Z3809,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1216,(R (R Z5428 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2033,Z6406,Z2033,Z2033⟩,Z2792⟩,⟨⟨Z528,(R Z4338 u103 103),Z528,Z528⟩,⟨Z1400,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1400,Z1400⟩,⟨Z2238,Z6683,Z2238,Z2238⟩,(R Z2995 u124 124)⟩,⟨⟨Z922,(R (R Z4727 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1590 93),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),(R Z7571 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1098,Z5320,Z1098,Z1098⟩,⟨Z1868,Z6118,Z1868,Z1868⟩,Z2667⟩,⟨⟨Z264,Z3861,Z264,Z264⟩,⟨Z1307,(R Z5473 u103 103),Z1307,Z1307⟩,⟨Z2138,(R Z6470 u88 88),Z2138,Z2138⟩,(R Z2834 u103 103)⟩,⟨⟨(R u76 Z594 76),(R (R Z4412 u60 60) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1435 u60 60),(R (R (R Z5660 u60 60) u96 96) u124 124),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u76 Z2283 76),Z6839,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3043⟩,⟨⟨Z962,(R (R Z5107 u78 78) u103 103),Z962,Z962⟩,⟨Z1729,(R (R Z5831 u103 103) u112 112),Z1729,Z1729⟩,⟨(R u113 Z2512 113),(R Z7673 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),Z5353,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,Z6198,Z1945,Z1945⟩,(R u113 Z2720 113)⟩,⟨⟨Z320,(R (R (R Z4178 u60 60) u78 78) u124 124),Z320,Z320⟩,⟨Z1347,(R (R Z5507 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2178,Z6542,Z2178,Z2178⟩,(R u64 Z2854 64)⟩,⟨⟨(R u76 Z611 76),(R (R Z4579 u60 60) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1489 93),(R Z5719 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R Z7087 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3169 64)⟩,⟨⟨Z992,(R (R Z5160 u78 78) u112 112),Z992,Z992⟩,⟨Z1763,(R (R (R Z5867 u60 60) u112 112) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2529 49),(R Z7810 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1172,(R (R Z5387 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1978,(R Z6354 u88 88),Z1978,Z1978⟩,Z2772⟩,⟨⟨Z455,Z4274,Z455,Z455⟩,⟨Z1368,(R (R Z5556 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2207,(R Z6614 u104 104),Z2207,Z2207⟩,(R u49 Z2908 49)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4664 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),(R Z7505 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1008,(R (R Z5203 u79 79) u112 112),Z1008,Z1008⟩,⟨Z1820,Z5978,Z1820,Z1820⟩,(R u49 Z2577 49),Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,(R (R (R Z5232 u60 60) u79 79) u124 124),Z1019,Z1019⟩,⟨Z1825,(R Z5998 u104 104),Z1825,Z1825⟩,(R u49 Z2588 49)⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3763,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1195 u88 88),(R (R Z5400 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1985,(R Z6369 u104 104),Z1985,Z1985⟩,Z2777⟩,⟨⟨(R Z483 u12 12),(R Z4284 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1377,(R Z5564 u103 103),Z1377,Z1377⟩,⟨Z2215,Z6638,Z2215,Z2215⟩,Z2946⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4697 u60 60) u112 112) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5762 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),(R Z7531 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1051 29),(R (R (R (R Z5304 u60 60) u79 79) u112 112) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,Z2647⟩,⟨⟨(R u72 Z186 72),Z3817,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1226 u8 8),Z5442,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2052 u8 8),Z6426,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z2809⟩,⟨⟨(R Z534 u12 12),Z4382,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1407,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1407,Z1407⟩,⟨Z2243,(R Z6794 u88 88),Z2243,Z2243⟩,Z3015⟩,⟨⟨Z927,(R Z5078 u78 78),Z927,Z927⟩,⟨(R Z1627 u16 16),(R (R (R Z5808 u60 60) u112 112) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2496 49),(R Z7637 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z5330,Z1108,Z1108⟩,⟨(R u109 Z1905 109),(R Z6138 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2677⟩,⟨⟨(R Z273 u8 8),Z3879,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1322,(R (R Z5478 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2151,Z6494,Z2151,Z2151⟩,(R Z2839 u103 103)⟩,⟨⟨(R u76 Z599 76),(R (R Z4534 u96 96) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1442 76),(R (R Z5690 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2304 45),Z6850,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3049 u124 124)⟩,⟨⟨Z979,(R (R Z5141 u78 78) u96 96),Z979,Z979⟩,⟨Z1737,(R (R Z5840 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R Z7742 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1149,(R Z5366 u96 96),Z1149,Z1149⟩,⟨Z1950,Z6238,Z1950,Z1950⟩,Z2754⟩,⟨⟨(R u72 Z332 72),(R (R Z4234 u79 79) u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1355,(R (R Z5529 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2184,Z6562,Z2184,Z2184⟩,Z2859⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4610 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R Z7207 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z997,(R (R (R Z5175 u60 60) u78 78) u124 124),Z997,Z997⟩,⟨Z1789,Z5899,Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z7846,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1029,(R (R (R Z5255 u60 60) u79 79) u124 124),Z1029,Z1029⟩,⟨Z1829,Z6010,Z1829,Z1829⟩,Z2600⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3792,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1199 u88 88),(R (R Z5415 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,Z6374,Z1996,Z1996⟩,Z2781⟩,⟨⟨(R u76 Z500 76),Z4318,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1383,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1383,Z1383⟩,⟨Z2225,Z6658,Z2225,Z2225⟩,Z2978⟩,⟨⟨Z894,(R (R Z4710 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1555 29),(R (R (R Z5780 u60 60) u112 112) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),(R Z7542 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3601,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5311 u60 60) u79 79) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z6082,Z1858,Z1858⟩,(R Z2652 u60 60)⟩,⟨⟨(R u1 Z200 1),Z3824,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1278,(R (R Z5459 u96 96) u112 112),Z1278,Z1278⟩,⟨(R u45 Z2084 45),Z6442,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2815⟩,⟨⟨(R u76 Z542 76),(R Z4390 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1411,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1411,Z1411⟩,⟨(R Z2264 u12 12),(R Z6810 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R Z3022 u60 60)⟩,⟨⟨Z933,(R Z5092 u78 78),Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5815 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7645 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5335 u112 112),Z1114,Z1114⟩,⟨Z1925,Z6156,Z1925,Z1925⟩,Z2681⟩,⟨⟨(R u72 Z286 72),Z3885,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1328,(R Z5487 u103 103),Z1328,Z1328⟩,⟨Z2156,Z6510,Z2156,Z2156⟩,(R u64 Z2845 64)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1473 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6876,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z984,(R (R (R (R Z5145 u60 60) u78 78) u96 96) u124 124),Z984,Z984⟩,⟨Z1753,(R (R Z5851 u60 60) u124 124),Z1753,Z1753⟩,⟨Z2522,Z7776,Z2522,Z2522⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1156,Z5373,Z1156,Z1156⟩,⟨Z1969,Z6258,Z1969,Z1969⟩,Z2762⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4254,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1359,Z5542,Z1359,Z1359⟩,⟨Z2188,Z6582,Z2188,Z2188⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R Z694 u16 16),(R Z4628 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5738 u96 96) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R Z7489 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3209⟩,⟨⟨Z1001,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1001,Z1001⟩,⟨(R Z1812 u103 103),Z5935,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2554 113),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),(R (R Z5267 u79 79) u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1833,Z6030,Z1833,Z1833⟩,(R u113 Z2605 113)⟩,⟨⟨(R u72 Z174 72),Z3797,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1205,Z5422,Z1205,Z1205⟩,⟨Z2003,Z6390,Z2003,Z2003⟩,Z2785⟩,⟨⟨Z512,Z4333,Z512,Z512⟩,⟨Z1394,(R Z5599 u96 96),Z1394,Z1394⟩,⟨Z2235,Z6678,Z2235,Z2235⟩,Z2991⟩,⟨⟨Z908,(R (R Z4723 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1565 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 Z2452 64),Z7559,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,Z5317,Z1091,Z1091⟩,⟨(R Z1865 u104 104),Z6102,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2661⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u93 Z1292 93),Z5464,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2822⟩,⟨⟨(R Z564 u79 79),Z4408,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1418,(R Z5654 u96 96),Z1418,Z1418⟩,⟨Z2270,(R (R Z6821 u88 88) u104 104),Z2270,Z2270⟩,Z3037⟩,⟨⟨Z957,(R (R (R Z5099 u60 60) u78 78) u124 124),Z957,Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5827 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7661 u88 88) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3373⟩⟩,⟨⟨⟨Z87,Z3680,Z87,Z87⟩,⟨Z1138,Z5342,Z1138,Z1138⟩,⟨Z1937,(R Z6186 u88 88),Z1937,Z1937⟩,(R u113 Z2708 113)⟩,⟨⟨Z300,(R Z4130 u78 78),Z300,Z300⟩,⟨Z1342,(R (R (R Z5500 u60 60) u112 112) u124 124),Z1342,Z1342⟩,⟨Z2171,Z6526,Z2171,Z2171⟩,(R u64 Z2849 64)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4560 u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1485 93),(R (R Z5712 u96 96) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z7029,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z989,(R (R Z5152 u78 78) u112 112),Z989,Z989⟩,⟨Z1759,(R (R Z5861 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u49 Z2526 49),(R Z7803 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z5379 u60 60) u124 124),Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z6278,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2769⟩,⟨⟨(R u1 Z408 1),Z4260,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,Z5552,Z1364,Z1364⟩,⟨Z2198,(R Z6602 u104 104),Z2198,Z2198⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5743 u96 96) u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z7495,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1005,(R (R Z5197 u79 79) u96 96),Z1005,Z1005⟩,⟨(R Z1817 u103 103),Z5962,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2558 113),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),(R (R Z5286 u79 79) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,Z6050,Z1837,Z1837⟩,(R u113 Z2615 113)⟩,⟨⟨(R u72 Z180 72),Z3810,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1219,(R Z5432 u96 96),Z1219,Z1219⟩,⟨Z2035,Z6410,Z2035,Z2035⟩,Z2797⟩,⟨⟨Z529,(R Z4340 u103 103),Z529,Z529⟩,⟨Z1401,Z5608,Z1401,Z1401⟩,⟨Z2239,Z6684,Z2239,Z2239⟩,(R Z2996 u124 124)⟩,⟨⟨Z923,(R (R Z4728 u60 60) u124 124),Z923,Z923⟩,⟨(R u93 Z1592 93),(R Z5797 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),(R Z7572 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1099,Z5321,Z1099,Z1099⟩,⟨(R Z1869 u104 104),(R Z6122 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2670⟩,⟨⟨Z265,Z3866,Z265,Z265⟩,⟨Z1309,Z5474,Z1309,Z1309⟩,⟨Z2139,(R Z6474 u88 88),Z2139,Z2139⟩,Z2835⟩,⟨⟨(R u76 Z595 76),(R (R Z4458 u60 60) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5661 u96 96),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6840 u104 104),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3044⟩,⟨⟨Z967,(R (R (R Z5112 u60 60) u78 78) u124 124),Z967,Z967⟩,⟨Z1730,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1730,Z1730⟩,⟨(R u113 Z2513 113),(R Z7680 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R Z5358 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,(R Z6202 u104 104),Z1946,Z1946⟩,Z2731⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1348,(R (R Z5518 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2179,Z6546,Z2179,Z2179⟩,(R u64 Z2855 64)⟩,⟨⟨(R u76 Z615 76),(R (R Z4580 u60 60) u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1490 93),(R Z5721 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z7091,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3171 64)⟩,⟨⟨Z993,(R (R (R Z5162 u60 60) u78 78) u124 124),Z993,Z993⟩,⟨Z1765,(R (R Z5869 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z7825,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,(R Z5391 u103 103),Z1187,Z1187⟩,⟨Z1980,Z6358,Z1980,Z1980⟩,Z2773⟩,⟨⟨Z459,Z4275,Z459,Z459⟩,⟨Z1369,(R Z5559 u103 103),Z1369,Z1369⟩,⟨Z2209,(R Z6618 u104 104),Z2209,Z2209⟩,(R u113 Z2921 113)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4682 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),(R Z7506 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3263⟩,⟨⟨Z1009,(R (R (R Z5205 u60 60) u79 79) u124 124),Z1009,Z1009⟩,⟨Z1821,(R Z5982 u88 88),Z1821,Z1821⟩,(R u49 Z2578 49),Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5242 u79 79) u112 112),Z1023,Z1023⟩,⟨Z1826,(R Z5999 u104 104),Z1826,Z1826⟩,(R u49 Z2589 49)⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3765,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1196 u88 88),(R (R Z5405 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1987,(R Z6370 u104 104),Z1987,Z1987⟩,Z2778⟩,⟨⟨(R u76 Z488 76),(R (R Z4302 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1380,(R Z5565 u103 103),Z1380,Z1380⟩,⟨Z2221,Z6642,Z2221,Z2221⟩,Z2964⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4698 u60 60) u112 112) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5765 u60 60) u103 103) u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2385 45),(R Z7539 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1056 29),(R (R Z5306 u79 79) u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1852,(R Z6070 u104 104),Z1852,Z1852⟩,(R Z2649 u60 60)⟩,⟨⟨(R u76 Z187 76),Z3818,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1227 u8 8),(R (R Z5451 u60 60) u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2053 u8 8),Z6430,(R Z2053 u8 8),(R Z2053 u8 8)⟩,Z2810⟩,⟨⟨(R Z536 u12 12),Z4384,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1408,(R Z5633 u112 112),Z1408,Z1408⟩,⟨Z2244,(R Z6798 u104 104),Z2244,Z2244⟩,Z3017⟩,⟨⟨Z930,(R Z5079 u78 78),Z930,Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5809 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),(R Z7638 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,Z5331,Z1109,Z1109⟩,⟨(R u109 Z1906 109),Z6146,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u72 Z276 72),Z3880,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1323,Z5480,Z1323,Z1323⟩,⟨Z2152,Z6498,Z2152,Z2152⟩,Z2840⟩,⟨⟨(R u76 Z600 76),(R Z4540 u96 96),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1447 76),(R (R Z5695 u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2306 45),(R Z6856 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3050 u124 124)⟩,⟨⟨Z980,(R (R Z5142 u78 78) u96 96),Z980,Z980⟩,⟨Z1749,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z7761,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1153,(R (R Z5368 u96 96) u112 112),Z1153,Z1153⟩,⟨Z1956,Z6242,Z1956,Z1956⟩,Z2755⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z4242 u60 60) u79 79) u124 124),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1356,Z5531,Z1356,Z1356⟩,⟨Z2185,(R Z6570 u104 104),Z2185,Z2185⟩,(R u64 Z2860 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4611 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z7285,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z998,(R (R Z5178 u78 78) u112 112),Z998,Z998⟩,⟨Z1791,(R Z5907 u88 88),Z1791,Z1791⟩,(R u113 Z2551 113),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1030,(R (R Z5262 u79 79) u96 96),Z1030,Z1030⟩,⟨Z1830,Z6014,Z1830,Z1830⟩,(R u113 Z2602 113)⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3793,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1200,(R (R Z5416 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1998,Z6378,Z1998,Z1998⟩,Z2782⟩,⟨⟨(R u76 Z501 76),Z4319,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1386,(R (R Z5581 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2229,Z6662,Z2229,Z2229⟩,Z2979⟩,⟨⟨Z904,(R (R Z4711 u60 60) u124 124),Z904,Z904⟩,⟨(R u29 Z1556 29),(R Z5781 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),(R Z7543 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),Z5313,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z6086,Z1859,Z1859⟩,(R Z2653 u60 60)⟩,⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R Z6450 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2817⟩,⟨⟨(R u76 Z546 76),(R Z4392 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1412,(R (R Z5647 u60 60) u124 124),Z1412,Z1412⟩,⟨(R (R Z2266 u12 12) u60 60),Z6811,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R Z3023 u60 60)⟩,⟨⟨Z934,(R Z5093 u78 78),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7652 u88 88) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z5337 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1931,Z6162,Z1931,Z1931⟩,(R u49 Z2682 49)⟩,⟨⟨(R u72 Z289 72),Z3892,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1329,Z5488,Z1329,Z1329⟩,⟨Z2158,Z6514,Z2158,Z2158⟩,Z2846⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4553,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u29 Z1477 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z6924 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z985,(R (R Z5146 u78 78) u96 96),Z985,Z985⟩,⟨Z1754,(R (R (R Z5854 u60 60) u112 112) u124 124),Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z7789,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R Z5374 u103 103),Z1158,Z1158⟩,⟨(R Z1971 u104 104),(R Z6262 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2763⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4255,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1360,(R Z5543 u103 103),Z1360,Z1360⟩,⟨Z2189,Z6586,Z2189,Z2189⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z695 u16 16),(R (R Z4630 u103 103) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5739 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z7490,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3211⟩,⟨⟨Z1002,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1002,Z1002⟩,⟨(R Z1813 u103 103),Z5939,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2555 113),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z5274 u60 60) u79 79) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1834,Z6034,Z1834,Z1834⟩,(R u113 Z2612 113)⟩,⟨⟨(R u76 Z175 76),Z3799,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1206,(R Z5423 u103 103),Z1206,Z1206⟩,⟨Z2031,Z6394,Z2031,Z2031⟩,Z2786⟩,⟨⟨Z524,Z4334,Z524,Z524⟩,⟨Z1395,(R Z5602 u96 96),Z1395,Z1395⟩,⟨Z2236,Z6681,Z2236,Z2236⟩,(R Z2993 u124 124)⟩,⟨⟨Z920,(R (R Z4724 u60 60) u124 124),Z920,Z920⟩,⟨(R u29 Z1567 29),(R (R Z5787 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),(R Z7567 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5318,Z1095,Z1095⟩,⟨(R Z1866 u104 104),Z6106,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2664⟩,⟨⟨Z255,Z3856,Z255,Z255⟩,⟨(R u93 Z1293 93),Z5466,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R Z6463 u88 88) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2828⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4410 u60 60) u124 124),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1424,(R Z5656 u96 96),Z1424,Z1424⟩,⟨(R u76 Z2272 76),(R Z6822 u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3038⟩,⟨⟨Z959,(R Z5100 u78 78),Z959,Z959⟩,⟨Z1712,(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R (R Z7662 u88 88) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3375⟩⟩,⟨⟨⟨Z88,Z3682,Z88,Z88⟩,⟨Z1140,Z5343,Z1140,Z1140⟩,⟨Z1940,Z6190,Z1940,Z1940⟩,(R u113 Z2714 113)⟩,⟨⟨Z314,(R Z4134 u78 78),Z314,Z314⟩,⟨Z1344,(R (R Z5503 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2176,Z6534,Z2176,Z2176⟩,Z2850⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4568,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z7082,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z990,(R (R (R Z5154 u60 60) u78 78) u124 124),Z990,Z990⟩,⟨Z1761,(R (R (R Z5863 u60 60) u112 112) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2527 49),(R Z7804 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1169,Z5380,Z1169,Z1169⟩,⟨Z1975,Z6286,Z1975,Z1975⟩,Z2770⟩,⟨⟨(R u65 Z434 65),Z4261,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z5554 u112 112),Z1366,Z1366⟩,⟨Z2199,(R Z6606 u104 104),Z2199,Z2199⟩,Z2893⟩,⟨⟨(R Z748 u16 16),(R (R Z4662 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1507 29),(R (R (R (R Z5744 u60 60) u96 96) u112 112) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R Z7501 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1006,(R Z5198 u79 79),Z1006,Z1006⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,Z2575,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R (R (R Z5289 u60 60) u79 79) u103 103) u124 124),Z1042,Z1042⟩,⟨Z1838,(R Z6054 u88 88),Z1838,Z1838⟩,(R u113 Z2616 113)⟩,⟨⟨(R u76 Z181 76),Z3811,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1222 u8 8),Z5434,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2038,Z6414,Z2038,Z2038⟩,Z2803⟩,⟨⟨Z530,Z4354,Z530,Z530⟩,⟨Z1403,(R (R Z5614 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2240,Z6690,Z2240,Z2240⟩,(R Z2998 u124 124)⟩,⟨⟨Z924,(R (R Z5057 u78 78) u79 79),Z924,Z924⟩,⟨(R u93 Z1594 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),Z7582,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,(R Z5322 u112 112),Z1101,Z1101⟩,⟨(R Z1870 u104 104),Z6126,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2673⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1310,Z5475,Z1310,Z1310⟩,⟨Z2145,(R Z6478 u88 88),Z2145,Z2145⟩,(R Z2836 u103 103)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4459 u60 60) u124 124),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5669 u60 60) u124 124),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2297 45),Z6842,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3046 u124 124)⟩,⟨⟨Z968,(R (R Z5122 u78 78) u112 112),Z968,Z968⟩,⟨Z1734,(R Z5834 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z7725,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R (R Z5360 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1947,Z6210,Z1947,Z1947⟩,Z2734⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1349,Z5522,Z1349,Z1349⟩,⟨Z2180,Z6550,Z2180,Z2180⟩,Z2856⟩,⟨⟨Z618,(R Z4590 u103 103),Z618,Z618⟩,⟨(R u93 Z1491 93),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R Z7095 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3183⟩,⟨⟨Z994,(R Z5163 u78 78),Z994,Z994⟩,⟨Z1770,(R (R Z5870 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z7833,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R (R Z5392 u103 103) u112 112),Z1192,Z1192⟩,⟨Z1982,Z6362,Z1982,Z1982⟩,Z2774⟩,⟨⟨Z466,Z4276,Z466,Z466⟩,⟨Z1370,(R Z5560 u103 103),Z1370,Z1370⟩,⟨Z2210,(R Z6622 u104 104),Z2210,Z2210⟩,(R u113 Z2927 113)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4683 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1526,(R Z5753 u103 103),Z1526,Z1526⟩,⟨(R u109 Z2363 109),(R Z7514 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3267 64)⟩,⟨⟨Z1011,(R Z5213 u79 79),Z1011,Z1011⟩,⟨Z1822,Z5986,Z1822,Z1822⟩,(R u49 Z2579 49),Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1024,(R (R (R Z5244 u60 60) u79 79) u124 124),Z1024,Z1024⟩,⟨Z1827,Z6002,Z1827,Z1827⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z164 u8 8),Z3767,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1197 u88 88),(R (R (R Z5409 u60 60) u112 112) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1990,(R Z6371 u104 104),Z1990,Z1990⟩,Z2779⟩,⟨⟨(R u76 Z489 76),Z4314,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1381,(R (R Z5569 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2223,Z6646,Z2223,Z2223⟩,Z2965⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4699 u60 60) u112 112) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R (R Z5771 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R Z7540 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5307 u60 60) u79 79) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z6074,Z1853,Z1853⟩,(R Z2650 u60 60)⟩,⟨⟨Z194,Z3821,Z194,Z194⟩,⟨Z1254,(R Z5457 u96 96),Z1254,Z1254⟩,⟨(R Z2055 u8 8),Z6434,(R Z2055 u8 8),(R Z2055 u8 8)⟩,Z2811⟩,⟨⟨Z538,Z4386,Z538,Z538⟩,⟨Z1409,(R (R Z5635 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2247,Z6799,Z2247,Z2247⟩,Z3018⟩,⟨⟨Z931,(R (R Z5080 u78 78) u103 103),Z931,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5811 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),(R Z7639 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,(R Z5332 u103 103),Z1111,Z1111⟩,⟨(R u109 Z1917 109),Z6150,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u72 Z277 72),Z3881,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1326,(R Z5482 u103 103),Z1326,Z1326⟩,⟨Z2154,(R Z6502 u104 104),Z2154,Z2154⟩,Z2841⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1453 76),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2307 45),(R Z6857 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z982,(R (R (R Z5143 u78 78) u96 96) u112 112),Z982,Z982⟩,⟨Z1750,(R (R Z5847 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2519 113),(R Z7769 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1154,Z1154⟩,⟨Z1957,(R Z6246 u88 88),Z1957,Z1957⟩,Z2757⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4243 u60 60) u79 79) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1357,(R (R Z5537 u96 96) u112 112),Z1357,Z1357⟩,⟨Z2186,Z6574,Z2186,Z2186⟩,Z2867⟩,⟨⟨Z688,(R (R Z4612 u60 60) u124 124),Z688,Z688⟩,⟨(R u93 Z1499 93),(R (R Z5733 u96 96) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),(R Z7312 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z999,(R (R (R Z5180 u60 60) u78 78) u124 124),Z999,Z999⟩,⟨Z1799,Z5919,Z1799,Z1799⟩,(R u113 Z2552 113),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1031,Z1031⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,(R u113 Z2603 113)⟩,⟨⟨(R u76 (R u72 Z172 72) 76),Z3794,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1202,Z5418,Z1202,Z1202⟩,⟨Z1999,Z6382,Z1999,Z1999⟩,Z2783⟩,⟨⟨Z505,Z4330,Z505,Z505⟩,⟨Z1388,(R (R Z5584 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2232,Z6666,Z2232,Z2232⟩,Z2989⟩,⟨⟨Z906,(R (R Z4712 u60 60) u124 124),Z906,Z906⟩,⟨(R u29 Z1557 29),(R Z5782 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),(R Z7544 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z5314,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z6090,Z1860,Z1860⟩,(R Z2654 u60 60)⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R Z5462 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R Z6454 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2818⟩,⟨⟨(R u76 Z547 76),Z4396,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1413,(R (R Z5650 u60 60) u124 124),Z1413,Z1413⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6819 u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R Z3024 u60 60)⟩,⟨⟨Z936,(R Z5096 u78 78),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5823 u103 103) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7653 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1120,Z5339,Z1120,Z1120⟩,⟨Z1935,Z6178,Z1935,Z1935⟩,(R u49 Z2687 49)⟩,⟨⟨Z292,Z3911,Z292,Z292⟩,⟨Z1330,(R (R Z5491 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2159,Z6518,Z2159,Z2159⟩,Z2847⟩,⟨⟨(R u76 Z605 76),Z4556,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1483 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R Z6951 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z986,(R (R Z5147 u78 78) u96 96),Z986,Z986⟩,⟨Z1755,(R (R Z5857 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R Z7797 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3732,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,(R Z5377 u112 112),Z1160,Z1160⟩,⟨(R Z1972 u104 104),Z6270,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2764⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4256,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1362,(R (R Z5548 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2191,Z6590,Z2191,Z2191⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨Z696,(R Z4636 u103 103),Z696,Z696⟩,⟨(R u29 Z1504 29),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R Z7493 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 Z3216 64)⟩,⟨⟨Z1003,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1003,Z1003⟩,⟨(R Z1814 u103 103),Z5954,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2556 113),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),(R (R Z5280 u79 79) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1835,Z6038,Z1835,Z1835⟩,(R u113 Z2613 113)⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3800,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1212,(R Z5426 u112 112),Z1212,Z1212⟩,⟨Z2032,(R Z6402 u88 88),Z2032,Z2032⟩,Z2787⟩,⟨⟨Z525,Z4336,Z525,Z525⟩,⟨Z1396,(R (R Z5603 u96 96) u112 112),Z1396,Z1396⟩,⟨Z2237,Z6682,Z2237,Z2237⟩,(R Z2994 u124 124)⟩,⟨⟨Z921,(R (R Z4726 u60 60) u124 124),Z921,Z921⟩,⟨(R u29 Z1569 29),(R (R Z5791 u103 103) u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R (R Z7570 u88 88) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1096,(R Z5319 u103 103),Z1096,Z1096⟩,⟨(R Z1867 u104 104),Z6114,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2666⟩,⟨⟨Z256,Z3857,Z256,Z256⟩,⟨Z1304,(R Z5468 u112 112),Z1304,Z1304⟩,⟨Z2136,(R Z6466 u88 88),Z2136,Z2136⟩,Z2831⟩,⟨⟨(R u76 Z593 76),(R (R Z4411 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1434 u12 12),(R (R Z5658 u96 96) u112 112),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u76 Z2277 76),(R Z6823 u88 88),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3042⟩,⟨⟨Z960,(R Z5105 u78 78),Z960,Z960⟩,⟨Z1723,(R (R Z5830 u103 103) u112 112),Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R (R Z7663 u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),Z5345,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z6194,Z1943,Z1943⟩,(R u113 Z2719 113)⟩,⟨⟨Z315,(R Z4136 u78 78),Z315,Z315⟩,⟨Z1346,(R (R Z5506 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2177,(R Z6538 u104 104),Z2177,Z2177⟩,Z2853⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R Z4578 u60 60) u124 124),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u93 Z1487 93),(R Z5718 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R Z7083 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3158⟩,⟨⟨Z991,(R Z5158 u78 78),Z991,Z991⟩,⟨Z1762,(R (R (R Z5866 u60 60) u112 112) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2528 49),(R Z7808 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1170,Z5383,Z1170,Z1170⟩,⟨(R Z1976 u104 104),Z6350,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2771⟩,⟨⟨(R u65 Z447 65),Z4273,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1367,Z5555,Z1367,Z1367⟩,⟨Z2203,(R Z6610 u104 104),Z2203,Z2203⟩,(R u49 Z2895 49)⟩,⟨⟨Z830,(R (R Z4663 u60 60) u124 124),Z830,Z830⟩,⟨(R u29 Z1508 29),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R (R Z7504 u88 88) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1007,(R Z5199 u79 79),Z1007,Z1007⟩,⟨Z1819,Z5974,Z1819,Z1819⟩,(R u49 Z2576 49),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3586,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5295 u60 60) u79 79) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z6058,Z1846,Z1846⟩,(R u113 Z2617 113)⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3813,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1224 u8 8),Z5437,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2041,(R Z6418 u104 104),Z2041,Z2041⟩,Z2805⟩,⟨⟨Z531,(R (R Z4358 u60 60) u124 124),Z531,Z531⟩,⟨Z1404,(R Z5620 u112 112),Z1404,Z1404⟩,⟨Z2241,Z6694,Z2241,Z2241⟩,Z2999⟩,⟨⟨Z925,(R (R (R Z5068 u78 78) u79 79) u112 112),Z925,Z925⟩,⟨(R u64 Z1621 64),(R (R Z5804 u60 60) u124 124),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2494 49),Z7625,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,Z5328,Z1106,Z1106⟩,⟨(R u45 Z1873 45),Z6130,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2675 u124 124)⟩,⟨⟨(R Z268 u8 8),Z3874,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1316,(R Z5476 u112 112),Z1316,Z1316⟩,⟨Z2146,(R Z6482 u88 88),Z2146,Z2146⟩,(R Z2837 u103 103)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4502 u60 60) u124 124),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5677 u60 60) u124 124),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2298 45),(R Z6848 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3047 u124 124)⟩,⟨⟨Z969,(R (R (R Z5124 u60 60) u78 78) u124 124),Z969,Z969⟩,⟨Z1735,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R Z7733 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),(R Z5363 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1948,Z6214,Z1948,Z1948⟩,Z2746⟩,⟨⟨(R Z325 u8 8),(R Z4196 u79 79),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1353,(R Z5524 u103 103),Z1353,Z1353⟩,⟨Z2182,Z6554,Z2182,Z2182⟩,(R u64 Z2857 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4592 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5723 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z7147 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3201⟩,⟨⟨Z995,(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),Z995,Z995⟩,⟨Z1787,(R (R Z5872 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u49 Z2532 49),Z7835,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨Z1193,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1193,Z1193⟩,⟨Z1983,Z6366,Z1983,Z1983⟩,Z2775⟩,⟨⟨Z478,Z4280,Z478,Z478⟩,⟨Z1374,(R Z5562 u103 103),Z1374,Z1374⟩,⟨Z2211,Z6630,Z2211,Z2211⟩,(R u113 Z2928 113)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4684 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5754,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z7516,Z2382,Z2382⟩,(R u64 Z3268 64)⟩,⟨⟨Z1017,(R (R (R Z5219 u60 60) u79 79) u124 124),Z1017,Z1017⟩,⟨Z1823,Z5990,Z1823,Z1823⟩,(R u49 Z2586 49),Z3542⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34609 ok34609)
