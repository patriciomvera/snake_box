import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s38650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889558125) (lf 5239505895649074839560) (lf 57349)) (node (lf 303139) (lf 1144008874291871788) (lf 7231871356900223533078) (lf 303139)) (node (lf 12953559213) (lf 7527046288075924013086) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 139654889193596) (lf 6510338135) (lf 6510338135))) (node (node (lf 1122313) (lf 3309861) (lf 8707745983091911983112) (lf 1122313)) (node (lf 1417261) (lf 16913031292) (lf 8781587017975575740452) (lf 1417261)) (node (lf 1630279) (lf 9371954882630858309662) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1062934733606715404) (lf 7986815079) (lf 7986815079))) (node (node (lf 401417) (lf 3490145) (lf 7305703363693911605260) (lf 401417)) (node (lf 11879702701) (lf 8855247886883911794712) (lf 8781541992974418231352) (lf 11879702701)) (node (lf 114912724033677) (lf 116559910174766) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 1130534358420930582) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1677910037) (lf 13087473688) (lf 8707800029585975410702) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 9297933718055750565916) (lf 1062977063999078504) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 9298122883533751631926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919587504) (lf 101163660148763) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1335435) (lf 1148555360443678910) (lf 8781289765007005958152) (lf 1335435)) (node (lf 8412526040113556504708) (lf 878307492533633076) (lf 7674728322658879438870) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 9297942726354516951070) (lf 4228309023) (lf 4228309023)) (node (lf 12987084341976450695248) (lf 1130485978969063432) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 13624270987) (lf 3211569) (lf 936823497874341896) (lf 13624270987)) (node (lf 103915728511141) (lf 6420169582758764707864) (lf 9076689888258703278118) (lf 103915728511141)) (node (lf 44535120453641) (lf 9371756731943835041836) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 792718756098211854) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801155093) (lf 3375473) (lf 9076680866765797359628) (lf 46732801155093)) (node (lf 12282388627) (lf 9298023787849274884120) (lf 8707755023276515573828) (lf 12282388627)) (node (lf 6510223437) (lf 8855256909476329340980) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735787) (lf 1130504672680280102) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416393365) (lf 810737553593761820) (lf 8707538824106122330132) (lf 12416393365)) (node (lf 12953526455) (lf 8855247889082935050268) (lf 12953526455) (lf 12953526455)) (node (lf 1843353) (lf 9298077853035035983936) (lf 1843353) (lf 1843353)) (node (lf 13724936101522781798484) (lf 1130538759554515012) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 6789077433839769534472) (lf 9463472261)) (node (lf 11208532105) (lf 918841539252813888) (lf 9076843001849941131286) (lf 11208532105)) (node (lf 1581121) (lf 9371765731446508404766) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1062934733338279944) (lf 1925351) (lf 1925351))) (node (node (lf 918828891447050372) (lf 3408193) (lf 7231763265011608305676) (lf 918828891447050372)) (node (lf 61026184060943) (lf 7084261376612771282968) (lf 7674728336952530599984) (lf 61026184060943)) (node (lf 128106595147913) (lf 9371864818334892130348) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908965) (lf 1130485979774369812) (lf 1908965) (lf 1908965))) (node (node (lf 7822230220957885309074) (lf 3219847) (lf 9003074034455920082956) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 138548666662936) (lf 9076861041537218084932) (lf 103916265447573)) (node (lf 16309182611) (lf 131953475846196) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 828759098861748272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 990895282651873420) (lf 774708756708950046) (lf 7305793440084505690132) (lf 990895282651873420)) (node (lf 516147) (lf 9298023790048298139676) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 9372026958916594040896) (lf 1810587) (lf 1810587)) (node (lf 13798732086116386390070) (lf 1044949473161969744) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1543626759) (lf 3277079) (lf 7231916385199915925512) (lf 1543626759)) (node (lf 15637815433) (lf 963880284506996808) (lf 7231952429390097743908) (lf 15637815433)) (node (lf 1614019) (lf 9298077834343338311710) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 738675560435449868) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739465) (lf 3490125) (lf 8559964867118130970636) (lf 1006739465)) (node (lf 8781505959783715651750) (lf 9371720692151699734552) (lf 9076843016143592292400) (lf 8781505959783715651750)) (node (lf 44535388921869) (lf 7822239238048180518958) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930605) (lf 1130537656821645332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87421443301511) (lf 878287699444989976) (lf 8560027918612425900046) (lf 87421443301511)) (node (lf 65424767508519) (lf 7084261378811794538524) (lf 1062958372301406278) (lf 65424767508519)) (node (lf 134704470204565) (lf 8855301946572114755638) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 1107982275759226928) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 253977) (lf 1144021518340046878) (lf 8707908119275567382548) (lf 253977)) (node (lf 1400987) (lf 138548935098396) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 8855446073854818779212) (lf 6241820749) (lf 6241820749)) (node (lf 16577896681) (lf 1071986464089030764) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 548871) (lf 1139548161054703836) (lf 7231754255613330292744) (lf 548871)) (node (lf 1400995) (lf 900827139535339566) (lf 7231916392896497319958) (lf 1400995)) (node (lf 12685058205) (lf 8264916051025648255006) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 9372026971011221946454) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187370119) (lf 3260711) (lf 7674737322161552801800) (lf 110511187370119)) (node (lf 59926672416781) (lf 1135023667417153620) (lf 8707908128071660404772) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 6641611587432091074604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 1098963530625744908) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389090457404407816) (lf 3342691) (lf 9076590794773249785868) (lf 10035389090457404407816)) (node (lf 16174686383) (lf 7379517368183718068248) (lf 8707800052675719594040) (lf 16174686383)) (node (lf 130305886822541) (lf 138550143057966) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 792723704772952100) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825410071) (lf 1008913529116033048) (lf 8707908115977032499214) (lf 3825410071)) (node (lf 31339772813337) (lf 7084333436405832597532) (lf 9076897092324469669996) (lf 31339772813337)) (node (lf 14430150809) (lf 9298239977124063477814) (lf 14430150809) (lf 14430150809)) (node (lf 1085497268139327664) (lf 891820488761327684) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 7158066364012550996100) (lf 70927023841393) (lf 6124985639985762959368) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1008913530995081268) (lf 882787998927192086) (lf 10847144907794593103878)) (node (lf 8523341855) (lf 98966650126366) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 792718755695558664) (lf 843877) (lf 843877))) (node (node (lf 3020136461) (lf 3473717) (lf 9076842994153359736840) (lf 3020136461)) (node (lf 130304007577741) (lf 7379400274593406222360) (lf 9076843010646034153510) (lf 130304007577741)) (node (lf 57729259970569) (lf 8264961094718503436332) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1130511268139532302) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 3195253) (lf 8707754992490189996044) (lf 99516071190675)) (node (lf 1482805) (lf 7822320290746845429784) (lf 891820486949388356) (lf 1482805)) (node (lf 7583965257) (lf 7822284277342989189172) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 1130512369261789222) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 253979) (lf 878307490923020316) (lf 6789140490831622602772) (lf 253979)) (node (lf 12953526453) (lf 100066027552796) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 123158187999296) (lf 1007709) (lf 1007709)) (node (lf 16443662549) (lf 1130517868967493702) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 8559964864919107715080) (lf 10000375941)) (node (lf 15637815463) (lf 954870336271843392) (lf 1071939183277096982) (lf 15637815463)) (node (lf 8657575993) (lf 7822284265248361283614) (lf 8657575993) (lf 8657575993)) (node (lf 1990891) (lf 1098963530357309448) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3195205) (lf 8707502790911056789516) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 7895918115857467949080) (lf 7674737344151785357360) (lf 91277957943850287122169894)) (node (lf 15638012101) (lf 8265105209906579554348) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 1130500273425743892) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3441021) (lf 6051207674188580175886) (lf 1237015)) (node (lf 103915996881045) (lf 9298113859841822457880) (lf 8560226107782356140102) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 8265105214304626065460) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913457) (lf 891809493645049904) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86441664369572064459407374) (lf 878307491057238046) (lf 882786899415564308) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 7822320292945868685340) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 117661166649416) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 1071971070926241872) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4764917767) (lf 3391773) (lf 8707655911099364409352) (lf 4764917767)) (node (lf 1044931881714614408) (lf 13691543628) (lf 8707691955289546227748) (lf 1044931881714614408)) (node (lf 1613893) (lf 123155906297886) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1130500272888872972) (lf 15906709733) (lf 15906709733))) (node (node (lf 122889) (lf 3473749) (lf 7674584201973245181964) (lf 122889)) (node (lf 8781505959233624260750) (lf 7527055291976643887128) (lf 1062946277673500720) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 9297978763947629002798) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 738675561106538518) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985488019) (lf 878296495538143256) (lf 7674593210272011567118) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 8264852999531353325596) (lf 8781695128555888640080) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 7896107283534492270646) (lf 65426780905495) (lf 65426780905495)) (node (lf 111225898279995991730552880) (lf 138000521494576) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 794655) (lf 864785697394393132) (lf 1062930884510711828) (lf 794655)) (node (lf 1548349) (lf 8855392004271011168284) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 123159530176596) (lf 6241755165) (lf 6241755165)) (node (lf 2023609) (lf 1108015258624950299) (lf 2023609) (lf 2023609))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 8707493781512778776584) (lf 1204357)) (node (lf 10773348927598900822020) (lf 1008901984982138926) (lf 9076590800270807924758) (lf 10773348927598900822020)) (node (lf 16980091037) (lf 6641611579735509680158) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 9372081019704308629600) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490135177) (lf 3391789) (lf 9002902895471056437256) (lf 13490135177)) (node (lf 90673421184014633310388236) (lf 1135030264486920288) (lf 9076861023945032040484) (lf 90673421184014633310388236)) (node (lf 1035937878814244998) (lf 8855220876281263800364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 85221547442188) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3260777) (lf 7674674273965792755724) (lf 12013707411)) (node (lf 132504104607917) (lf 8855256894083166552088) (lf 8781695115361749106744) (lf 132504104607917)) (node (lf 8707854109071898132620) (lf 8265105211006091182126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 1130512369127571492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 31337759285257) (lf 1135014318682636312) (lf 1062927585975828494) (lf 31337759285257)) (node (lf 1405154423445291032) (lf 9297942725255005323292) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1761433) (lf 7896107289032050409536) (lf 1761433) (lf 1761433)) (node (lf 16443662547) (lf 1044942876092203076) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483101701) (lf 70927023743041) (lf 7674512142180183867400) (lf 2483101701)) (node (lf 12282290311) (lf 963877534855512118) (lf 9076689879462610255894) (lf 12282290311)) (node (lf 17114341567) (lf 9371756724247253647390) (lf 17114341567) (lf 17114341567)) (node (lf 942187) (lf 882790748243132424) (lf 942187) (lf 942187))) (node (node (lf 95118293049483) (lf 3178809) (lf 9076861008551869251592) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 7895909108658213191704) (lf 7305739412282139934768) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 8855301941074556616748) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960349040712) (lf 1044920335231418382) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516339658901) (lf 3162487) (lf 8707800028486463782924) (lf 99516339658901)) (node (lf 31339638464533) (lf 7896125281440327368728) (lf 9002947964452679057476) (lf 31339638464533)) (node (lf 132506252353741) (lf 9371810779537410097204) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017710) (lf 1130531060959739942) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269899) (lf 13087506460) (lf 7231952420594004721684) (lf 1269899)) (node (lf 1515701) (lf 9297978754052024352796) (lf 1515701) (lf 1515701)) (node (lf 778267) (lf 8265096213702441074752) (lf 778267) (lf 778267)) (node (lf 16980549813) (lf 1130533262130511942) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 9076473698983914684424) (lf 13221666949)) (node (lf 12416589989) (lf 1080969474624847936) (lf 7305658340891777351716) (lf 12416589989)) (node (lf 869299194305118384) (lf 9298023791147809767454) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 85221279006728) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3211591) (lf 7231790286609372577804) (lf 96217938911371)) (node (lf 97318524477583) (lf 9371657641756916432920) (lf 891809491833110576) (lf 97318524477583)) (node (lf 14027399305) (lf 9298239971626505338924) (lf 14027399305) (lf 14027399305)) (node (lf 15906726059) (lf 1130512368053829652) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832446984211) (lf 3359103) (lf 8707538820807587446798) (lf 47832446984211)) (node (lf 9002857885867424759956) (lf 9298167903037351002136) (lf 9076734941847163109446) (lf 9002857885867424759956)) (node (lf 16443416787) (lf 9298239976024551850036) (lf 16443416787) (lf 16443416787)) (node (lf 70926084186217) (lf 1044931880975925296) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 999886538786652302) (lf 954870333990141982) (lf 8781541973183208931348) (lf 999886538786652302)) (node (lf 2056381) (lf 8265060165114212745244) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 131955086458956) (lf 2056395) (lf 2056395)) (node (lf 17114783959) (lf 138002668978256) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 8560117987306438590472) (lf 11208302727)) (node (lf 3154485291) (lf 1080976073842098252) (lf 8560172045895129923620) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 8265096195010743402526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1130511268005314572) (lf 16443613413) (lf 16443613413))) (node (node (lf 663567) (lf 3424599) (lf 7231871351402665394188) (lf 663567)) (node (lf 62125695688749) (lf 9297942723055982067736) (lf 8560172056890246201400) (lf 62125695688749)) (node (lf 100344827939109294114897932) (lf 8265006131814288850990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 1130504671606538262) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782210711) (lf 878301993096364056) (lf 792711608333107214) (lf 118209782210711)) (node (lf 101717107859607) (lf 6420241642551826022428) (lf 8781713142954398154832) (lf 101717107859607)) (node (lf 14430134423) (lf 8265060179407863906358) (lf 14430134423) (lf 14430134423)) (node (lf 132507192107185) (lf 1130512370469748792) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6509797401) (lf 918841537910636588) (lf 6125057705276382412822) (lf 6509797401)) (node (lf 8389140541) (lf 9298122869240100470812) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 131955757547606) (lf 16980386013) (lf 16980386013)) (node (lf 135256306679992) (lf 138004548026476) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1204359) (lf 115457138711704186634616894) (lf 6051171642093026263048) (lf 1204359)) (node (lf 12148056197) (lf 1135002774548742190) (lf 8560117995003019984918) (lf 12148056197)) (node (lf 4362592303) (lf 7822203200455068467230) (lf 4362592303) (lf 4362592303)) (node (lf 1144037465621446814) (lf 1130481580922486792) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 9597722763) (lf 3359023) (lf 8707800026287440527368) (lf 9597722763)) (node (lf 97318390292621) (lf 1144046259834699888) (lf 7674728331454972461094) (lf 97318390292621)) (node (lf 44535120453701) (lf 7822230229749414133804) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 1130485979371716622) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 7305793435686459179020) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 7822284261949826400280) (lf 1062950675720011832) (lf 3691421747)) (node (lf 53331750395977) (lf 9298239972726016966702) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 1071946881670430756) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 878288799225069596) (lf 7231799298206673846292) (lf 10268893333)) (node (lf 101717107974297) (lf 7527082315773431414812) (lf 101717107974297) (lf 101717107974297)) (node (lf 14295834777) (lf 112163071557696) (lf 14295834777) (lf 14295834777)) (node (lf 9224480056519836713138) (lf 1071964473856475204) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 70926889394241) (lf 9002677715489687502856) (lf 4630618117)) (node (lf 127005875364007) (lf 1144021519950659638) (lf 9002947939163911618582) (lf 127005875364007)) (node (lf 12819226783) (lf 100066161770526) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 936833943771676680) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3359035) (lf 1107960283714732040) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 9371648634557661675544) (lf 9002839867066505691184) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 109962706092076) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145191) (lf 1130534357884059662) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525670533) (lf 3309943) (lf 936825696897597452) (lf 117108525670533)) (node (lf 93091568025198314593337364) (lf 116558433779736) (lf 9003056050843736145988) (lf 93091568025198314593337364)) (node (lf 131956429430988) (lf 7822338320538517733428) (lf 131956429430988) (lf 131956429430988)) (node (lf 1144045712696983726) (lf 1130534359494672422) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 121506572181645) (lf 1080971123422527516) (lf 8707691946493453205524) (lf 121506572181645)) (node (lf 12953526425) (lf 7822284264148849655836) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 8855446067257749012544) (lf 1827037) (lf 1827037)) (node (lf 139104664330421) (lf 1107994370387132486) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 9076536749378697986056) (lf 1006706695)) (node (lf 15637880997) (lf 1144021520621748288) (lf 7305703376888051138596) (lf 15637880997)) (node (lf 106115624272048) (lf 7822338308443889827870) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852597349) (lf 698139315498287116) (lf 7852597349) (lf 7852597349))) (node (node (lf 95667109314694) (lf 3457353) (lf 666609719254876172) (lf 95667109314694)) (node (lf 131403384971407) (lf 94568200896536) (lf 9076734929752535203888) (lf 131403384971407)) (node (lf 13758980235) (lf 7084369475098456277038) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1062934734143586324) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546408279848181778) (lf 3473791) (lf 6789140487533087719438) (lf 84023517546408279848181778)) (node (lf 1499191) (lf 6346391615862070296604) (lf 9003056051943247773766) (lf 1499191)) (node (lf 16443416773) (lf 7527136373262611120182) (lf 16443416773) (lf 16443416773)) (node (lf 70926084186161) (lf 1071953478740197424) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 2080612377) (lf 1080971123556745246) (lf 8707800032884510294036) (lf 2080612377)) (node (lf 2056383) (lf 116558702215196) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 9298113888429124780108) (lf 6510321749) (lf 6510321749)) (node (lf 16577650871) (lf 1130537662458789992) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 828737106817253384) (lf 13355835527)) (node (lf 11745452171) (lf 15033983072) (lf 8560181053094384680996) (lf 11745452171)) (node (lf 7822338331541218279556) (lf 8855401012569777553438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1130517865075179532) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435924489) (lf 3318163) (lf 8707610877302113878028) (lf 5435924489)) (node (lf 4362477613) (lf 7527082313574408159256) (lf 882806690624864312) (lf 4362477613)) (node (lf 112713566560397) (lf 109962840309806) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 1130517865746268182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026202252887867526) (lf 900827138058944536) (lf 8707745986390446866446) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 7527046286976412385308) (lf 1098992666878574672) (lf 7010591510958326464662)) (node (lf 14430036119) (lf 131953610063926) (lf 14430036119) (lf 14430036119)) (node (lf 132507057856721) (lf 1130533261190987832) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 532505) (lf 1008900885470511148) (lf 7674584207470803320854) (lf 532505)) (node (lf 4094009373) (lf 9298239962830412316700) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 138553498501216) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 1130538762775740532) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 155653) (lf 114852675792889672658288700) (lf 6051162634893771505672) (lf 155653)) (node (lf 319523) (lf 1144021519279570988) (lf 7305658333195195957270) (lf 319523)) (node (lf 12953559197) (lf 94568603549726) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 8855446079352376918102) (lf 8523620447) (lf 8523620447))) (node (node (lf 4899151881) (lf 3326245) (lf 9002893888271801679880) (lf 4899151881)) (node (lf 24741897609229) (lf 17047249022) (lf 9002947946860493013028) (lf 24741897609229)) (node (lf 47833655336967) (lf 9298239963929923944478) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274567) (lf 1130533258238197772) (lf 7047274567) (lf 7047274567))) (node (node (lf 663561) (lf 3514795) (lf 7674638245168773726220) (lf 663561)) (node (lf 106114751783085) (lf 9297969744653746339864) (lf 9076689898154307928120) (lf 106114751783085)) (node (lf 130306155323533) (lf 117659421818926) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 1130537656955863062) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13745439023113) (lf 954852741401444376) (lf 8781587005880947834894) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 9371720694350722990108) (lf 1071984263253835880) (lf 9076653868811560468630)) (node (lf 15101255893) (lf 8855446061760190873654) (lf 15101255893) (lf 15101255893)) (node (lf 8892402629997261095088) (lf 101165472677944) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1597579) (lf 1148555360443547838) (lf 639585922467348488) (lf 1597579)) (node (lf 1368103) (lf 900818892459933748) (lf 8560172038198548529174) (lf 1368103)) (node (lf 8523341879) (lf 6715425577628246376478) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 738675560167014408) (lf 15101321425) (lf 15101321425))) (node (node (lf 7453250302387237781643) (lf 3244337) (lf 8707908112678497615880) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 6641530511643681980440) (lf 8707800042780114944038) (lf 97318390243469)) (node (lf 57729259986953) (lf 7084369473998944649260) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 828747553117241358) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 3408241) (lf 882782501369053196) (lf 46732801187861)) (node (lf 16308953267) (lf 9371810764144247308312) (lf 8781541999571487998020) (lf 16308953267)) (node (lf 7583965261) (lf 9297978767246163886132) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090799) (lf 882796796832153638) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12416393353) (lf 878300893853155356) (lf 8781325800401094754324) (lf 12416393353)) (node (lf 12416639129) (lf 9297969746852769595420) (lf 12416639129) (lf 12416639129)) (node (lf 1646745) (lf 9371864829330008408128) (lf 1646745) (lf 1646745)) (node (lf 13724936101522781798452) (lf 107762542444612) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 7231799291609604079624) (lf 10000343173)) (node (lf 15637733541) (lf 12886237248) (lf 1044917585512824854) (lf 15637733541)) (node (lf 8657575999) (lf 7379562407478526738462) (lf 8657575999) (lf 8657575999)) (node (lf 1990887) (lf 1130533257969762312) (lf 1990887) (lf 1990887))) (node (node (lf 918828892453707914) (lf 3522881) (lf 7305550241306580729868) (lf 918828892453707914)) (node (lf 61026049810471) (lf 7526983234382605828120) (lf 8560172052492199690288) (lf 61026049810471)) (node (lf 14027399365) (lf 123156845821996) (lf 14027399365) (lf 14027399365)) (node (lf 1974505) (lf 747682760227078164) (lf 1974505) (lf 1974505))) (node (node (lf 7822230218758660702340) (lf 3375485) (lf 9076861010750892507148) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 139648178307096) (lf 1062957272789778500) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 139650057355316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946225) (lf 1130504673351368752) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8117414155484147122316) (lf 783715955963707422) (lf 7674728321559367811092) (lf 8117414155484147122316)) (node (lf 516139) (lf 9371810766343270563868) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 9372081002112122585152) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386258998) (lf 1130531063778312272) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 2617368583) (lf 3293463) (lf 7305703361494888349704) (lf 2617368583)) (node (lf 15637880969) (lf 1080973874818842696) (lf 7305739405685070168100) (lf 15637880969)) (node (lf 1630403) (lf 9371864810638310735902) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 747682759690207244) (lf 7852564549) (lf 7852564549))) (node (node (lf 122893) (lf 3375445) (lf 6125057699778824273932) (lf 122893)) (node (lf 8781442908838841073806) (lf 6641611576436974796824) (lf 1044931879163985968) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 7896026214343152943150) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 1130538756333289492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985504407) (lf 734173610880778264) (lf 8781388847497343172622) (lf 100615985504407)) (node (lf 65424767508503) (lf 7526983236581629083676) (lf 1071965571556163654) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 9298023804341949300790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926083956785) (lf 1130538758212337712) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 4362330137) (lf 783720904101576748) (lf 8781695095570539806740) (lf 4362330137)) (node (lf 2056363) (lf 139648446742556) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 9298167931624653324364) (lf 8389369941) (lf 8389369941)) (node (lf 2023669) (lf 1130534364192292972) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054703804) (lf 7305541231908302716936) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 918841538044854318) (lf 7305703369191469744150) (lf 1466531)) (node (lf 16980091061) (lf 8855211861385427648542) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 9372081014206750490710) (lf 8523603999) (lf 8523603999))) (node (node (lf 13490004103) (lf 3309863) (lf 8560181037701221892104) (lf 13490004103)) (node (lf 59926403915789) (lf 1144030864524427348) (lf 8781695104366632828964) (lf 59926403915789)) (node (lf 12027736550504384708614) (lf 7527055302971760164908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 1130537656284774412) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3178857) (lf 792710508821479436) (lf 1204243)) (node (lf 132504104607919) (lf 7527091320773662916632) (lf 9002947957855609290808) (lf 132504104607919)) (node (lf 8707854109071898132676) (lf 139649654702126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 828752501791981604) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759301641) (lf 1080953530968047640) (lf 9076842997451894620174) (lf 31337759301641)) (node (lf 35737953558553) (lf 95667980976156) (lf 1108015259296120940) (lf 35737953558553)) (node (lf 1843415) (lf 9372026953419035902006) (lf 1843415) (lf 1843415)) (node (lf 1990771) (lf 1130512371275055172) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1089541) (lf 70927023841377) (lf 6789068426640514777096) (lf 1089541)) (node (lf 10847144912192639614982) (lf 878307492667850806) (lf 7674737329858134196246) (lf 10847144912192639614982)) (node (lf 12953575607) (lf 8264952079822667284510) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1130500272620437512) (lf 876645) (lf 876645))) (node (node (lf 5167620109) (lf 3424567) (lf 1044909888931430408) (lf 5167620109)) (node (lf 103915460010125) (lf 7526974227183351070744) (lf 9076861025044543668262) (lf 103915460010125)) (node (lf 57729796874249) (lf 7379562415175108132908) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243913) (lf 891797947900542990) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516339626131) (lf 3277173) (lf 9076689873965052117004) (lf 99516339626131)) (node (lf 31339638579237) (lf 8855337958876459368472) (lf 8560226106682844512324) (lf 31339638579237)) (node (lf 7584096337) (lf 8265006135112823734324) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485231) (lf 936839992360697894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286299) (lf 900809546141335580) (lf 7305649324896429572116) (lf 1286299)) (node (lf 106115288703129) (lf 7822239228152575868956) (lf 106115288703129) (lf 106115288703129)) (node (lf 761883) (lf 131954281152576) (lf 761883) (lf 761883)) (node (lf 16443662517) (lf 1044943975603830854) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 8707538817509052563464) (lf 11074117765)) (node (lf 12416508041) (lf 963877535526600768) (lf 1107967980296126486) (lf 12416508041)) (node (lf 8657575985) (lf 7896071241543333707806) (lf 8657575985) (lf 8657575985)) (node (lf 1925315) (lf 1130537656016338952) (lf 1925315) (lf 1925315))) (node (node (lf 3154239499) (lf 3293509) (lf 639588121490604044) (lf 3154239499)) (node (lf 91277957943850287122169870) (lf 8264852997332330070040) (lf 8560181059691454447664) (lf 91277957943850287122169870)) (node (lf 13490495625) (lf 8855446056262632734764) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 1130504671472320532) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650343447) (lf 3473789) (lf 6124994650483552600078) (lf 30238650343447)) (node (lf 134702322458773) (lf 9371900836136794882072) (lf 8707800060372300988486) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 8855446060660679245876) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926084202577) (lf 1130512369932877872) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 105014031999119) (lf 918841536971112478) (lf 7674737328758622568468) (lf 105014031999119)) (node (lf 1548467) (lf 112160655638556) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 123158724870216) (lf 1728715) (lf 1728715)) (node (lf 16577880279) (lf 1130534362313244752) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 7231952413996934955016) (lf 4765048839)) (node (lf 1044936279761125512) (lf 13691805772) (lf 9076626836764408348708) (lf 1044936279761125512)) (node (lf 46734412161093) (lf 131951999451166) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 828747552983023628) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288457225) (lf 3539285) (lf 8560027917512914272268) (lf 3288457225)) (node (lf 1450033) (lf 95667712540696) (lf 1071953476928258096) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 9371765740242601426990) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630434348) (lf 1130494776001740822) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 118208171532435) (lf 783715955561054232) (lf 8707610878401625505806) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 8855148809891132719132) (lf 9003056057440805912656) (lf 93696104730988573316399126)) (node (lf 12618104422856248672278) (lf 8855337975369133785142) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 111225898279994892218925104) (lf 882806692436803640) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6510092319) (lf 878307491996762156) (lf 1071938083765469204) (lf 6510092319)) (node (lf 4362575925) (lf 9298113862040845713436) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 131955623329876) (lf 8389369885) (lf 8389369885)) (node (lf 2007273) (lf 1108015261108060268) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 9002641686692668473352) (lf 1335429)) (node (lf 12148121765) (lf 1008913530592428078) (lf 7231952421693516349462) (lf 12148121765)) (node (lf 9298023808193998979228) (lf 7084333437505344225310) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114587351) (lf 698134917183275016) (lf 17114587351) (lf 17114587351))) (node (node (lf 900803497552822404) (lf 3440941) (lf 9076689871766028861448) (lf 900803497552822404)) (node (lf 90673421238059478307651596) (lf 1144037463741677664) (lf 6789194543922755797030) (lf 90673421238059478307651596)) (node (lf 8486466154191170060422) (lf 7084360466799689891884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 137998105575436) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 3309929) (lf 8560117989505461846028) (lf 14161191059)) (node (lf 16174817457) (lf 9297978751853001097240) (lf 9076843020541638803512) (lf 16174817457)) (node (lf 8707854107422429315212) (lf 8855446057362144362542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 936838892849070116) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825410057) (lf 1144003925751349272) (lf 1071934785230585870) (lf 3825410057)) (node (lf 1405158271937331224) (lf 9371729701549977747484) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843413) (lf 8265042170506912530496) (lf 1843413) (lf 1843413)) (node (lf 16443662515) (lf 1130531062973005892) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630585349) (lf 70927023611969) (lf 8559955857719852957704) (lf 4630585349)) (node (lf 15503646887) (lf 1080971125167358006) (lf 891795198181949462) (lf 15503646887)) (node (lf 12819292335) (lf 7084369466302363254814) (lf 12819292335) (lf 12819292335)) (node (lf 942115) (lf 1130511267736879112) (lf 942115) (lf 942115))) (node (node (lf 112710479093899) (lf 3211577) (lf 1062924287440945160) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 8264843990133075312664) (lf 7674674293757002055728) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 9298023798844391161900) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059760200) (lf 1130531059349127182) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108525703317) (lf 3211639) (lf 8781587004781436207116) (lf 117108525703317)) (node (lf 64325255864357) (lf 8265060162915189489688) (lf 9076734940747651481668) (lf 64325255864357)) (node (lf 132506252353737) (lf 7822320306140008218676) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 1062940781927301158) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1946329101) (lf 954870333855924252) (lf 7305739396888977145876) (lf 1946329101)) (node (lf 12416622745) (lf 7379562406379015110684) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 8855401031261475225664) (lf 680011) (lf 680011)) (node (lf 16443547861) (lf 1071965573368102982) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 675614719486377992) (lf 13221798021)) (node (lf 11879620745) (lf 1135012670153392192) (lf 7674593222366639472676) (lf 11879620745)) (node (lf 869299194305118384) (lf 9371810767442782191646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 137997837139976) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 3260743) (lf 7305577262904345001996) (lf 96217938911367)) (node (lf 131403519221927) (lf 6715389545532692463640) (lf 8560226095687728234544) (lf 131403519221927)) (node (lf 15638012041) (lf 98967723868206) (lf 15638012041) (lf 15638012041)) (node (lf 16040943819) (lf 936833944576983060) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 3383707) (lf 8781325797102559870990) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 9298239960631389061144) (lf 936857582734803014) (lf 9002839869819446395028)) (node (lf 14295916693) (lf 9372026952319524274228) (lf 14295916693) (lf 14295916693)) (node (lf 62129722695761) (lf 1130531061630828592) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999903581552459926) (lf 1008895937332641822) (lf 9076689878363098628116) (lf 999903581552459926)) (node (lf 1564851) (lf 8855355975473992138780) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 139651667968076) (lf 1663131) (lf 1663131)) (node (lf 17114783927) (lf 1062977065811017832) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 8707691939896383438856) (lf 13355786375)) (node (lf 11745468587) (lf 1135019269370642508) (lf 9002893903664964468772) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 8855392005370522796062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 891797947766325260) (lf 15906676933) (lf 15906676933))) (node (node (lf 5436219407) (lf 3490135) (lf 7305658327697637818380) (lf 5436219407)) (node (lf 4362477615) (lf 9371729699350954491928) (lf 8707746009480191049784) (lf 4362477615)) (node (lf 114912724082885) (lf 8855301942174068244526) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873069) (lf 1130511268676403222) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6715326495144419672198) (lf 864780748853870616) (lf 7674674275065304383502) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 6715389547731715719196) (lf 9076861048134287851600) (lf 135802102669463)) (node (lf 14967038151) (lf 8855355989767643299894) (lf 14967038151) (lf 14967038151)) (node (lf 132507192074449) (lf 1130517868027969592) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 532509) (lf 11544059948) (lf 6789140491931134230550) (lf 532509)) (node (lf 4094074925) (lf 9371909845535072895004) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 138552827412566) (lf 15101304989) (lf 15101304989)) (node (lf 1024123) (lf 1130537662861443182) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335431) (lf 115457138711704186097745982) (lf 7674485120582419595272) (lf 1335431)) (node (lf 15369412773) (lf 1135014320159031342) (lf 8781478923887937257494) (lf 15369412773)) (node (lf 4362592287) (lf 7895990176750040891422) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 698139315229851656) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3408175) (lf 8781587002582412951560) (lf 11476770955)) (node (lf 130304007577771) (lf 1144052856904466556) (lf 8707745999584586399782) (lf 130304007577771)) (node (lf 57729259987013) (lf 8264952087519248678956) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 738675560569667598) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3309933) (lf 7674728317161321299980) (lf 1220629)) (node (lf 12282405043) (lf 7896071238244798824472) (lf 1071957874974769208) (lf 12282405043)) (node (lf 62127843418185) (lf 7527091336166825705524) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 137999716188196) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893321) (lf 774708756574732316) (lf 7305586274501646270484) (lf 10268893321)) (node (lf 12416639157) (lf 98966515908636) (lf 12416639157) (lf 12416639157)) (node (lf 1745049) (lf 7822338327135587500096) (lf 1745049) (lf 1745049)) (node (lf 2007157) (lf 1130534361507938372) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 70926084087873) (lf 9076464691784659927048) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 900825489529700416) (lf 9076734915458884042774) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 8264961087021922041886) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 1130517864806744072) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 3391803) (lf 6051171644292049518604) (lf 112711552966797)) (node (lf 1433647) (lf 6346391613663047041048) (lf 9076626843361478115376) (lf 1433647)) (node (lf 114912455614601) (lf 7822338316140471222316) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908967) (lf 1130538755930636302) (lf 1908967) (lf 1908967))) (node (node (lf 117110136348821) (lf 3342711) (lf 8707908114877520871436) (lf 117110136348821)) (node (lf 101716973740181) (lf 117657945423896) (lf 9076843027138708570180) (lf 101716973740181)) (node (lf 131956429430984) (lf 7896125296833490157620) (lf 131956429430984) (lf 131956429430984)) (node (lf 1974385) (lf 1130537658029604902) (lf 1974385) (lf 1974385))) (node (node (lf 846763051944411276) (lf 1134996726765027356) (lf 8781478922788425629716) (lf 846763051944411276)) (node (lf 1515673) (lf 7896071240443822080028) (lf 1515673) (lf 1515673)) (node (lf 1810643) (lf 9298167925027583557696) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 1130538759688732742) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1543577607) (lf 3195157) (lf 7305658325498614562824) (lf 1543577607)) (node (lf 15637717129) (lf 918844288233209928) (lf 7674638258362913259556) (lf 15637717129)) (node (lf 106115490054320) (lf 7896125284738862252062) (lf 106115490054320) (lf 106115490054320)) (node (lf 7047258181) (lf 1130484879725854732) (lf 7047258181) (lf 7047258181))) (node (node (lf 95668115988618) (lf 3391821) (lf 6493929530858903093260) (lf 95668115988618)) (node (lf 131403384938639) (lf 8264916047727113371672) (lf 936845488106897456) (lf 131403384938639)) (node (lf 15772246155) (lf 7379517380278345973806) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 1130533258775068692) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84023517546404981246148614) (lf 3506559) (lf 7231862345302922264590) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 6420178592157042720796) (lf 9076843028238220197958) (lf 31339772796967)) (node (lf 14295802005) (lf 105565330604086) (lf 14295802005) (lf 14295802005)) (node (lf 62129722499121) (lf 1130534360165761072) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 253981) (lf 1134996726899245086) (lf 9002947938064399990804) (lf 253981)) (node (lf 1466539) (lf 117658213859356) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 8265105227498765598796) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 1130538761970434152) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 7305793433487435923464) (lf 11208417415)) (node (lf 15772016811) (lf 16107462768) (lf 8781541981979301953572) (lf 15772016811)) (node (lf 8412634141899923931268) (lf 9371909846634584522782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1044920335097200652) (lf 15369543845) (lf 15369543845))) (node (node (lf 401421) (lf 3375457) (lf 747674512547692556) (lf 401421)) (node (lf 7583703085) (lf 98966247473176) (lf 7674737348549831868472) (lf 7583703085)) (node (lf 130305886871693) (lf 112161863598126) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 1130531059885998102) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7896026205551489900678) (lf 918823944382414872) (lf 9076680867865308987406) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 94568469331996) (lf 1107999866133332048) (lf 9076653869361651925158)) (node (lf 16577650839) (lf 138550679928886) (lf 16577650839) (lf 16577650839)) (node (lf 132507057660081) (lf 1130534360702631992) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 794649) (lf 1008913530458210348) (lf 8560027923010472411158) (lf 794649)) (node (lf 8389107757) (lf 6420241643651337650206) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 139653010145376) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 134150821511284) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 286725) (lf 114852675792889672121417788) (lf 6124949611188743929864) (lf 286725)) (node (lf 1351843) (lf 864786796906020910) (lf 8781397859094644441110) (lf 1351843)) (node (lf 16980123837) (lf 7822194193255813709854) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 9298167937122211463254) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205143286557491204) (lf 3162407) (lf 9076680864566774104072) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 1008922877850550356) (lf 9076734923155465437220) (lf 26941055082509)) (node (lf 12027736550504451858498) (lf 9372026940224896368670) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 1071941932861472780) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219401) (lf 3162467) (lf 8560081960708442816524) (lf 5436219401)) (node (lf 132503030849709) (lf 9371756720948718764056) (lf 891813889879621688) (lf 132503030849709)) (node (lf 130306960629957) (lf 123156980039726) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 1130538756467507222) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759301653) (lf 954870333587488792) (lf 9076734911060837531662) (lf 31337759301653)) (node (lf 1515577) (lf 6641611578635998052380) (lf 9076870070726705397868) (lf 1515577)) (node (lf 14430150857) (lf 9298167919530025418806) (lf 14430150857) (lf 14430150857)) (node (lf 1085498367919390896) (lf 101163660697656) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1335443) (lf 1148555359906676926) (lf 5534689829625983565832) (lf 1335443)) (node (lf 10846928735012479320070) (lf 900827139937992756) (lf 8707745990788493377558) (lf 10846928735012479320070)) (node (lf 4228243487) (lf 7084360459103108497438) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 747682759421771784) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3391797) (lf 8781695088973470040072) (lf 1155085)) (node (lf 130304007577765) (lf 6715317487938654404632) (lf 936839990548758566) (lf 130304007577765)) (node (lf 57729796874309) (lf 7527091331768779194412) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1130504671069667342) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840614172431630340) (lf 3457393) (lf 7674737324360576057356) (lf 83418980840614172431630340)) (node (lf 16308920467) (lf 7527172385566955733016) (lf 9002902928456405270596) (lf 16308920467)) (node (lf 62128917192777) (lf 9371765743541136310324) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 1130511269750145062) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 828746454143238280) (lf 878301993364799516) (lf 9076473705580984451092) (lf 828746454143238280)) (node (lf 1515703) (lf 7084369465202851627036) (lf 1515703) (lf 1515703)) (node (lf 778333) (lf 116561118134336) (lf 778333) (lf 778333)) (node (lf 13724904574675183108148) (lf 138001863671876) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 7305586267904576503816) (lf 11074084997)) (node (lf 12416589991) (lf 13087801408) (lf 9076861016248450646038) (lf 12416589991)) (node (lf 4362543153) (lf 7527136360068471586846) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 1071941932593037320) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980775231620) (lf 3547567) (lf 7674485122781442850828) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 86871619387416) (lf 9076680886557006659632) (lf 61026049777679)) (node (lf 128107132035269) (lf 138550008840236) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 1130494775867523092) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 1062926486464200716) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 8265096191712208519192) (lf 1071964472044535876) (lf 134702591025317)) (node (lf 1744981) (lf 9298113875234985246772) (lf 1744981) (lf 1744981)) (node (lf 70926084202601) (lf 882802294390292528) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1302559) (lf 878297595452440606) (lf 8560172037099036901396) (lf 1302559)) (node (lf 417835) (lf 7527172387765978988572) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 8855355999663247949896) (lf 1827019) (lf 1827019)) (node (lf 13798700558169410289718) (lf 1062963871671484496) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764852231) (lf 3326231) (lf 7674638242969750470664) (lf 4764852231)) (node (lf 828759099600830600) (lf 1135017070347386952) (lf 7674674287159932289060) (lf 828759099600830600)) (node (lf 1663171) (lf 116558836432926) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1130494775330652172) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288457229) (lf 3391829) (lf 7231862344203410636812) (lf 3288457229)) (node (lf 8781505959783715651726) (lf 6715398552731947221016) (lf 8781713125362212110384) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 8264961095818015064110) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 85222084313108) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171548823) (lf 878288798956634136) (lf 9002749776382260445198) (lf 118208171548823)) (node (lf 65424633258023) (lf 86871887822876) (lf 1107994368575193158) (lf 65424633258023)) (node (lf 1761367) (lf 9371810780636921724982) (lf 1761367) (lf 1761367)) (node (lf 111225898279995991999184944) (lf 96765613572123) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 6509813785) (lf 878297596391964716) (lf 9076843000750429503508) (lf 6509813785)) (node (lf 2056347) (lf 7896161312436369653788) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 9371954907919625748556) (lf 6241820701) (lf 6241820701)) (node (lf 16577896633) (lf 1099008061853302892) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1106053) (lf 1139548161054572732) (lf 7674476113383164837896) (lf 1106053)) (node (lf 1351717) (lf 11678277678) (lf 7674638250666331865110) (lf 1351717)) (node (lf 12684992669) (lf 9297933719155262193694) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 9298240000213807661152) (lf 15101321431) (lf 15101321431))) (node (node (lf 10268778629) (lf 3326247) (lf 8707754990291166740488) (lf 10268778629)) (node (lf 90671650296583557193433100) (lf 1080987066810892384) (lf 9003056033251550101540) (lf 90671650296583557193433100)) (node (lf 1035945575462789314) (lf 95669054717996) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 1107970729880502284) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 3211625) (lf 7231952416195958210572) (lf 1543675923)) (node (lf 12953460909) (lf 100065759117336) (lf 9076734934150581715000) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 8265096203806836424750) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 882795697320525860) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1677893641) (lf 1080971123154092056) (lf 1044913187466313742) (lf 1677893641)) (node (lf 35737953542169) (lf 7822203199355556839452) (lf 1108016358807748718) (lf 35737953542169)) (node (lf 15101255833) (lf 9372080996614564446262) (lf 15101255833) (lf 15101255833)) (node (lf 7986913395) (lf 936856485035114564) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 872488965) (lf 70927023841345) (lf 7231790284410349322248) (lf 872488965)) (node (lf 12282355879) (lf 900819991971561526) (lf 8560181045397803286550) (lf 12282355879)) (node (lf 12953575599) (lf 8855247890182446678046) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 828747552714588168) (lf 942181) (lf 942181))) (node (node (lf 5167751181) (lf 3473719) (lf 8781713103371979554824) (lf 5167751181)) (node (lf 130303739076749) (lf 85772107743256) (lf 1071947979370119206) (lf 130303739076749)) (node (lf 12101532526851584983048) (lf 105564659515436) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13282160193960349040712) (lf 936833944174329870) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670547) (lf 3309941) (lf 891789700623810572) (lf 117108525670547)) (node (lf 31339638579221) (lf 112160387203096) (lf 8707800059272789360708) (lf 31339638579221)) (node (lf 123709085556937) (lf 8855301945472603127860) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 1130517866820010022) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302683) (lf 900827138327379996) (lf 7674584206371291693076) (lf 1302683)) (node (lf 12953526453) (lf 7896026204447548293148) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 138551351017536) (lf 778323) (lf 778323)) (node (lf 16980549861) (lf 1130531063107223622) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 8781325793804024987656) (lf 13221601413)) (node (lf 15637880999) (lf 1008911880586788928) (lf 6494001601647080685604) (lf 15637880999)) (node (lf 96718788228421268288241712) (lf 8265006123018195828766) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925283) (lf 1107970729612066824) (lf 1925283) (lf 1925283))) (node (node (lf 3154239495) (lf 3342661) (lf 5534689831825006821388) (lf 3154239495)) (node (lf 97318524510351) (lf 8855148807692109463576) (lf 8781541988576371720240) (lf 97318524510351)) (node (lf 128106595131529) (lf 9298167914032467279916) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 882790749048438804) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836387863) (lf 3506557) (lf 6493929531958414721038) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 9298122867041077215256) (lf 8781587036667273412678) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 9298167918430513791028) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084202545) (lf 936845489918836784) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 122606218043535) (lf 10940039198) (lf 8560181044298291658772) (lf 122606218043535)) (node (lf 1548459) (lf 7822338307344378200092) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 116561923440716) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 1130537660848177232) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 7305739390291907379208) (lf 9597689991)) (node (lf 1044936280432230536) (lf 954875284275494988) (lf 7305793448880598712356) (lf 1044936280432230536)) (node (lf 97926681115943860034904130) (lf 138549069316126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 1130504670935449612) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435940873) (lf 3359063) (lf 8707601870102859120652) (lf 5435940873)) (node (lf 35737416622125) (lf 7822203197156533583896) (lf 7305793459875714990136) (lf 35737416622125)) (node (lf 100344827885064449117683724) (lf 7379562416274619760686) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623227781164) (lf 792718756635082774) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 100615985488007) (lf 810737553325326360) (lf 747675612059320334) (lf 100615985488007)) (node (lf 101717107957911) (lf 9297870667660967264284) (lf 9076843033735778336848) (lf 101717107957911)) (node (lf 14430134471) (lf 9371846809433940754486) (lf 14430134471) (lf 14430134471)) (node (lf 132507192107241) (lf 1130511270958104632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237593) (lf 900827139401121836) (lf 1098959681529741332) (lf 237593)) (node (lf 4362575917) (lf 9371900838335818137628) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 139652204838996) (lf 15101305045) (lf 15101305045)) (node (lf 2007225) (lf 1108015258960576620) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 1597573) (lf 70927023792239) (lf 9076428662987640897544) (lf 1597573)) (node (lf 11611185285) (lf 1080959579020197934) (lf 7305739397988488773654) (lf 11611185285)) (node (lf 1564735) (lf 7527055295275178770462) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1130480481410842632) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3457325) (lf 891787501600555016) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 1135039060579942512) (lf 9076590809066900946982) (lf 90673421238059478307602444)) (node (lf 1035945575395639430) (lf 7379508371979579588652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 698139315632504846) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3342697) (lf 8707691942095406694412) (lf 12013723795)) (node (lf 1080969475564880044) (lf 7379562404179991855128) (lf 1044936277210497080) (lf 1080969475564880044)) (node (lf 8707854109071898083468) (lf 9298167915131978907694) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 1130517866685792292) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84122774184073) (lf 1144021517937393688) (lf 6493929535256949604372) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 7084360458003596869660) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101239449) (lf 8855337980866691924032) (lf 15101239449) (lf 15101239449)) (node (lf 16577880275) (lf 1062957274601717828) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409392645) (lf 70926889525345) (lf 8707529810309797806088) (lf 1409392645)) (node (lf 15503515783) (lf 1135014320695902262) (lf 8560226081394077073430) (lf 15503515783)) (node (lf 12819292319) (lf 7379517371482252951582) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 891797947497889800) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049477) (lf 3277113) (lf 1071931486695702536) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 8855139800492854706200) (lf 8560118009296671146032) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 9371810775139363586092) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621357445551800392) (lf 1062934733740933134) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 99516071190661) (lf 3252619) (lf 9002947933666353479692) (lf 99516071190661)) (node (lf 64325255864341) (lf 8855355973274968883224) (lf 936856483223175236) (lf 64325255864341)) (node (lf 123159329734856) (lf 7896107282434980642868) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144046262788374702) (lf 1130533259983028262) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 85837127663780156267462668) (lf 1008895937198424092) (lf 7674674278363839266836) (lf 85837127663780156267462668)) (node (lf 12953526425) (lf 7527136358968959959068) (lf 12953526425) (lf 12953526425)) (node (lf 614427) (lf 9298122889031309770816) (lf 614427) (lf 614427)) (node (lf 16443547829) (lf 1130534361642156102) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 7674584199774221926408) (lf 7231862348606289805445)) (node (lf 15637815461) (lf 1135014321366990912) (lf 8560036937906308562980) (lf 15637815461)) (node (lf 106115624304824) (lf 109961766567966) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 698136016963354636) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 3293511) (lf 7674512144379207122956) (lf 783713206178758790)) (node (lf 105015240155279) (lf 7084324427007554584600) (lf 8707800048277673082928) (lf 105015240155279)) (node (lf 8560226109437932765320) (lf 8264952088618760306734) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 1044920335634071572) (lf 16040943787) (lf 16040943787))) (node (node (lf 84022336846697872777953286) (lf 3408255) (lf 6125057700878335901710) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 9372026936926361485336) (lf 8707908146763358076998) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 9372080995515052818484) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695729) (lf 1062946279485440048) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 999903581552459918) (lf 1008913529518686238) (lf 891794098670321684) (lf 999903581552459918)) (node (lf 1564843) (lf 9298077833243826683932) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 7896161338824648720460) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577781975) (lf 1130533264412213352) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 8781478916191355863048) (lf 10134610055)) (node (lf 11611234443) (lf 14228414548) (lf 9076680879959936892964) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 9298113863140357341214) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 1130512367516958732) (lf 15906676901) (lf 15906676901))) (node (node (lf 106505) (lf 3539287) (lf 7674593209172499939340) (lf 106505)) (node (lf 62126769446959) (lf 7084360455804573614104) (lf 8781532985775163473976) (lf 62126769446959)) (node (lf 130306155323595) (lf 9298023799943902789678) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 1130512368188047382) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7895918115861830975622) (lf 878307490654584856) (lf 8707691943194918322190) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 7084324429206577840156) (lf 1062963869859545168) (lf 135801968418967)) (node (lf 14967038103) (lf 9371864823832450269238) (lf 14967038103) (lf 14967038103)) (node (lf 132507192074417) (lf 1130531062167699512) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 794653) (lf 13087637548) (lf 7231862349700968775702) (lf 794653)) (node (lf 4094074909) (lf 8855446047466539712540) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 139652339056726) (lf 16980353237) (lf 16980353237)) (node (lf 1040507) (lf 1130538762373087342) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597575) (lf 115457101795695841518534718) (lf 8559928836122088685576) (lf 1597575)) (node (lf 15369281669) (lf 1144009973803499566) (lf 828744803398647830) (lf 15369281669)) (node (lf 8523358271) (lf 8264925058224903012382) (lf 8523358271) (lf 8523358271)) (node (lf 8657838173) (lf 1130484879457419272) (lf 8657838173) (lf 8657838173))) (node (node (lf 13624254603) (lf 3440943) (lf 9002947931467330224136) (lf 13624254603)) (node (lf 95119232770189) (lf 5829873772398985314328) (lf 7674737338654227218470) (lf 95119232770189)) (node (lf 40136939708425) (lf 8855247897879028072492) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 747682759824424974) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004497941) (lf 3162479) (lf 8560172032700990390284) (lf 29139004497941)) (node (lf 12148170899) (lf 8265006119719660945432) (lf 7674737355146901635140) (lf 12148170899)) (node (lf 5436448841) (lf 7896026217641687826484) (lf 5436448841) (lf 5436448841)) (node (lf 69826438291503) (lf 792724804284579878) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12416393367) (lf 878296495806578716) (lf 7674521155976508391444) (lf 12416393367)) (node (lf 12953526455) (lf 7822230220953321111580) (lf 12953526455) (lf 12953526455)) (node (lf 1843401) (lf 8265060184905422045248) (lf 1843401) (lf 1843401)) (node (lf 68727329415221) (lf 1130537660042870852) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 666607520231620616) (lf 4630683653)) (node (lf 11879637157) (lf 900827140743299136) (lf 936831194455736342) (lf 11879637157)) (node (lf 17114325151) (lf 8855256897381701435422) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 1044920334828765192) (lf 1876163) (lf 1876163))) (node (node (lf 774704907278172292) (lf 3473723) (lf 6124958620587021942796) (lf 774704907278172292)) (node (lf 26941189316623) (lf 6420178589958019465240) (lf 828759097049808944) (lf 26941189316623)) (node (lf 15638012103) (lf 8265060173910305767468) (lf 15638012103) (lf 15638012103)) (node (lf 16175145189) (lf 137998239793166) (lf 16175145189) (lf 16175145189))) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 9076842996352382992396) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 123155503644696) (lf 1044942874280263748) (lf 99517816152213)) (node (lf 1080987069898653896) (lf 8855355988668131672116) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 1130538757541249062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990878240020267148) (lf 1135014318951071772) (lf 9002839851673342902292) (lf 990878240020267148)) (node (lf 516157) (lf 8265006121918684200988) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 9371954901322555981888) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 108862054072390) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 8707610875103090622472) (lf 2617319431)) (node (lf 12416589961) (lf 13423108168) (lf 8560081973902582349860) (lf 12416589961)) (node (lf 565315) (lf 8265060166213724373022) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 698140415009931276) (lf 7047258149) (lf 7047258149))) (node (node (lf 95668115988614) (lf 3440973) (lf 7231799293808627335180) (lf 95668115988614)) (node (lf 131404458745999) (lf 8855211858086892765208) (lf 8707908134668730171440) (lf 131404458745999)) (node (lf 1053954476615417994) (lf 7527091332868290822190) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 1071941933398343700) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 84023517546408279848181766) (lf 3539327) (lf 7305649321597894688782) (lf 84023517546408279848181766)) (node (lf 34638441930791) (lf 6641539521041959993372) (lf 1044943973791891526) (lf 34638441930791)) (node (lf 16443416725) (lf 7822284278442500816950) (lf 16443416725) (lf 16443416725)) (node (lf 70926084153425) (lf 1098975076504469552) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 4362330141) (lf 1135014319085289502) (lf 9076734914359372414996) (lf 4362330141)) (node (lf 1466523) (lf 123155772080156) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 8855401037858544992332) (lf 8389402717) (lf 8389402717)) (node (lf 140204310192311) (lf 127553751744616) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 7674728314962298044424) (lf 13355901063)) (node (lf 15771984011) (lf 16107724912) (lf 8560226089090658467876) (lf 15771984011)) (node (lf 8412670170696942895236) (lf 8855446048566051340318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1130531059214909452) (lf 1892455) (lf 1892455))) (node (node (lf 663565) (lf 3408225) (lf 6789194529629104635916) (lf 663565)) (node (lf 7583834161) (lf 7896017195049270280216) (lf 8560181064089500958776) (lf 7583834161)) (node (lf 121510062301381) (lf 7896125293534955274286) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823949) (lf 1062934734277804054) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026205551422750854) (lf 918841536568459288) (lf 9076689875064563744782) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 8264916049926136627228) (lf 8781713156148537688168) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 139650191573046) (lf 135804116164759) (lf 135804116164759)) (node (lf 132506789224625) (lf 1130537659237564472) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6510092313) (lf 1080971124496269356) (lf 9076536757075279380502) (lf 6510092313)) (node (lf 8389107741) (lf 6641602572536254922782) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 138554572243056) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 138005084897396) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 155655) (lf 114852565098911132447113276) (lf 6493884492663606050824) (lf 155655)) (node (lf 1368227) (lf 878307492130979886) (lf 6789194535126662774806) (lf 1368227)) (node (lf 12685058221) (lf 7895981169550786134046) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 9298239994716249522262) (lf 8523604055) (lf 8523604055))) (node (node (lf 10268778631) (lf 3211559) (lf 882780302345797640) (lf 10268778631)) (node (lf 59926672416805) (lf 1080980471888609364) (lf 936838891037130788) (lf 59926672416805)) (node (lf 12027736542807803314182) (lf 9372080983420424912926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 1130534357749841932) (lf 7986864231) (lf 7986864231))) (node (node (lf 663601) (lf 3195235) (lf 8707655913298387664908) (lf 663601)) (node (lf 12953460911) (lf 7084369463003828371480) (lf 8560226100085774745656) (lf 12953460911)) (node (lf 121509793800333) (lf 131953073193006) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 137998776664086) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677910025) (lf 1008895936929988632) (lf 936826796409225230) (lf 1677910025)) (node (lf 35737953558581) (lf 6715398554930970476572) (lf 1071986462277091436) (lf 35737953558581)) (node (lf 1761493) (lf 9371954895824997842998) (lf 1761493) (lf 1761493)) (node (lf 1085498367650955440) (lf 138001058365496) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 6051198663690790535176) (lf 1597587)) (node (lf 10847144912193109418018) (lf 954870335466537012) (lf 9076680872263355498518) (lf 10847144912193109418018)) (node (lf 8523341871) (lf 7527082316872943042590) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 1130494775062216712) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5167489035) (lf 3424565) (lf 9003056017858387312648) (lf 5167489035)) (node (lf 103915728511117) (lf 7084252369413516525592) (lf 8707908129171172032550) (lf 103915728511117)) (node (lf 44535120437257) (lf 7896026213243641315372) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 882790748645785614) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657363) (lf 3482023) (lf 8560181039900245147660) (lf 86321931657363)) (node (lf 8929043885775664726162) (lf 109961363914776) (lf 9076689904751377694788) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 105565196386356) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058031) (lf 891803996086911014) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 237595) (lf 864780749122306076) (lf 675621316556144660) (lf 237595)) (node (lf 12416639129) (lf 7527091322972686172188) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 117660629778496) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 936857584546742342) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7674521149379438624776) (lf 13221568645)) (node (lf 11879637129) (lf 954868685058244672) (lf 1062931984022339606) (lf 11879637129)) (node (lf 70922862534705) (lf 105563719991326) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892515) (lf 1130534357481406472) (lf 1892515) (lf 1892515))) (node (node (lf 918828892453707908) (lf 3178821) (lf 8559928838321111941132) (lf 918828892453707908)) (node (lf 91276186993368266130636814) (lf 7822131139562495524888) (lf 882802292578353200) (lf 91276186993368266130636814)) (node (lf 114912455598217) (lf 8265096202707324796972) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908937) (lf 792718756500865044) (lf 1908937) (lf 1908937))) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 6051198666989325418510) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 8855392002071987912728) (lf 1107993269063565380) (lf 134702591025301)) (node (lf 64327135043605) (lf 9371900851529957670964) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 1130511270421233712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563215) (lf 864780749256523806) (lf 9076680871163843870740) (lf 2080563215)) (node (lf 94905178124558540946620442) (lf 109961632350236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 9298077857433082495048) (lf 2056415) (lf 2056415)) (node (lf 13798732086115580952630) (lf 1130533262801600592) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 2617434119) (lf 3375389) (lf 8560081958509419560968) (lf 2617434119)) (node (lf 1044936280432230564) (lf 1144024269602144328) (lf 8560118002699601379364) (lf 1044936280432230564)) (node (lf 1728707) (lf 117658348077086) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 792718755963994124) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435940877) (lf 3424597) (lf 7305649320498383061004) (lf 5435940877)) (node (lf 8781505959783715618958) (lf 7084333434206809341976) (lf 9076861030542101807152) (lf 8781505959783715618958)) (node (lf 59928820162573) (lf 8855256906177794457646) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 137998642446356) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100615582834823) (lf 774708756306296856) (lf 9076536752677232869390) (lf 100615582834823)) (node (lf 65424633159703) (lf 7895918118056491204636) (lf 8707908152260916215888) (lf 65424633159703)) (node (lf 65426781003847) (lf 109963377180726) (lf 65426781003847) (lf 65426781003847)) (node (lf 111225898279995991998988336) (lf 96767426166832) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 532511) (lf 810742495423397932) (lf 9076861015148939018260) (lf 532511)) (node (lf 9224227824150015983770) (lf 8265096193911231774748) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 9298239989218691383372) (lf 8389369933) (lf 8389369933)) (node (lf 2023657) (lf 1130537662727225452) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1138821) (lf 1139548160517701820) (lf 8559919828922833928200) (lf 1138821)) (node (lf 10773348923200854310916) (lf 13087653934) (lf 8781442895090918227990) (lf 10773348923200854310916)) (node (lf 16980091053) (lf 9371720695450234617886) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 9372026976508780085344) (lf 17114603743) (lf 17114603743))) (node (node (lf 13490004101) (lf 3375405) (lf 8781541966586139164680) (lf 13490004101)) (node (lf 90673421238059478307651620) (lf 1080987068958376032) (lf 9076843009546522525732) (lf 90673421238059478307651620)) (node (lf 963880284776317062) (lf 8264925065921484406828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 1130538755796418572) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 3228009) (lf 7305739392490930634764) (lf 10134659219)) (node (lf 16174686381) (lf 8264961083723387158552) (lf 936849886153408568) (lf 16174686381)) (node (lf 8707800064226900869260) (lf 9371900848231422787630) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 891802896575283236) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3825410069) (lf 1134996726496591896) (lf 9076861011850404134926) (lf 3825410069)) (node (lf 1405158271937331252) (lf 8264925057125391384604) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1761481) (lf 109964048269376) (lf 1761481) (lf 1761481)) (node (lf 16577896691) (lf 1130517868833275972) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 70927023743073) (lf 7305577260705321746440) (lf 1409359877)) (node (lf 15503581351) (lf 900827140072210486) (lf 8781541974282720559126) (lf 15503581351)) (node (lf 12953575583) (lf 9297969747952281223198) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 1130504670667014152) (lf 942183) (lf 942183))) (node (node (lf 42334217805837) (lf 3522871) (lf 9003074032256896827400) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 7822122132363240767512) (lf 7231952435987167510576) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 8265006130714777223212) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551800420) (lf 1130517865209397262) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 86321931657349) (lf 3342709) (lf 8560226075896518934540) (lf 86321931657349)) (node (lf 29140480991253) (lf 7822338305145354944536) (lf 8781587035567761784900) (lf 29140480991253)) (node (lf 132505178579145) (lf 9298023803242437673012) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374758) (lf 1044926383417786406) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269907) (lf 918841536836894748) (lf 8560027921910960783380) (lf 1269907)) (node (lf 12416622745) (lf 8264961085922410414108) (lf 12416622745) (lf 12416622745)) (node (lf 778315) (lf 139650862661696) (lf 778315) (lf 778315)) (node (lf 16980549845) (lf 1062958374113345606) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 9002686722688942260232) (lf 11074183301)) (node (lf 15637733513) (lf 1008913531800387648) (lf 7231871364596804927524) (lf 15637733513)) (node (lf 106115557171377) (lf 8855301933377975222302) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851))) (node (node (lf 3154370575) (lf 3162439) (lf 6493920523659648335884) (lf 3154370575)) (node (lf 131403519221931) (lf 9297870665461944008728) (lf 9076689893756261417008) (lf 131403519221931)) (node (lf 15638077641) (lf 9371954890327439704108) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 1130511268542185492) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 3539325) (lf 6789077437138304417806) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 8855446045267516456984) (lf 9002947965552190685254) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 9371954894725486215220) (lf 14295916741) (lf 14295916741)) (node (lf 62129856716849) (lf 1130517867491098672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 855771350710796430) (lf 13087522846) (lf 8707754996888236507156) (lf 855771350710796430)) (node (lf 1548443) (lf 7896125283639350624284) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 123158993305676) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 1130538760359821392) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 7674674271766769500168) (lf 10134560903)) (node (lf 1044936280432214152) (lf 1008918479804039244) (lf 7674728330355460833316) (lf 1044936280432214152)) (node (lf 97926090784102505085681668) (lf 139648580960286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 882790748511567884) (lf 15638241445) (lf 15638241445))) (node (node (lf 401423) (lf 3408215) (lf 6494001588452941152268) (lf 401423)) (node (lf 3288719405) (lf 8264925054926368129048) (lf 7674728341350577111096) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 105564793733166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 1130500273559961622) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118208171532423) (lf 878300893584719896) (lf 7674638246268285353998) (lf 118208171532423)) (node (lf 135802102669491) (lf 9371657643955939688476) (lf 1044949471350030416) (lf 135802102669491)) (node (lf 16577650899) (lf 7896125297933001785398) (lf 16577650899) (lf 16577650899)) (node (lf 132507192107217) (lf 891813891691561016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 4362313753) (lf 918828892922937388) (lf 1107966880784498708) (lf 4362313753)) (node (lf 4362575901) (lf 8265105201110486532124) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 123159664394326) (lf 15101305037) (lf 15101305037)) (node (lf 1908921) (lf 1130538762238869612) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 1138823) (lf 115457138711704186634747966) (lf 630578723212591112) (lf 1138823)) (node (lf 15369347237) (lf 1080971124630487086) (lf 7674674279463350894614) (lf 15369347237)) (node (lf 4362592311) (lf 95668115193886) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 698136016694919176) (lf 17114587295) (lf 17114587295))) (node (node (lf 1006739467) (lf 3506477) (lf 8560226073697495678984) (lf 1006739467)) (node (lf 97318390292645) (lf 1144046257687216240) (lf 792724802472640550) (lf 97318390292645)) (node (lf 1646665) (lf 7527082324569524437036) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 698140415144149006) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 3195245) (lf 828739305840508940) (lf 14161207443)) (node (lf 1466419) (lf 105563317338136) (lf 9076861034940148318264) (lf 1466419)) (node (lf 1712209) (lf 9371954891426951331886) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 1062939682415673380) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 101715094462613) (lf 734173611149213724) (lf 6789077440436839301140) (lf 101715094462613)) (node (lf 106115288719541) (lf 7379508363183486566428) (lf 106115288719541) (lf 106115288719541)) (node (lf 1745097) (lf 9371846814931498893376) (lf 1745097) (lf 1745097)) (node (lf 16577880243) (lf 1130533261996294212) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 70926889525313) (lf 8781316786604770230280) (lf 2483134469)) (node (lf 100617059360903) (lf 1144014371850010678) (lf 8707800033984021921814) (lf 100617059360903)) (node (lf 17114325175) (lf 7527091324072197799966) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 1130512367248523272) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3309881) (lf 9076897037348888281096) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 9297861658262689251352) (lf 8707691961886615994416) (lf 8707709974640019669132)) (node (lf 14027399367) (lf 7527172396562072010796) (lf 14027399367) (lf 14027399367)) (node (lf 1621357445551784008) (lf 1071941932995690510) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 99516339626117) (lf 3277175) (lf 9076734909961325903884) (lf 99516339626117)) (node (lf 64324987297813) (lf 9298077831044803428376) (lf 8707908145663846449220) (lf 64324987297813)) (node (lf 131955422757064) (lf 8855337974269622157364) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144046262788341934) (lf 1071947981182058534) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 103914386137229) (lf 1008913529384468508) (lf 8560117993903508357140) (lf 103914386137229)) (node (lf 1581241) (lf 105563585773596) (lf 1581241) (lf 1581241)) (node (lf 104576584825608356753915930) (lf 9371909865326282195008) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443416757) (lf 1130537660177088582) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1105927) (lf 3326217) (lf 8707601867903835865096) (lf 1105927)) (node (lf 12416491657) (lf 1144019869408149568) (lf 747687706687225892) (lf 12416491657)) (node (lf 106115624304816) (lf 7896107270340352737310) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315726437) (lf 1130481581190922252) (lf 7315726437) (lf 7315726437))) (node (node (lf 86871016292486) (lf 3342663) (lf 8559955859918876213260) (lf 86871016292486)) (node (lf 131403519221903) (lf 7527046284777389129752) (lf 8781587024572645507120) (lf 131403519221903)) (node (lf 15772262603) (lf 9371756733043346669614) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1130531059751780372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517438318590189256710) (lf 3441023) (lf 6493992582353198022670) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 9372080980121890029592) (lf 8781695123058330501190) (lf 9002857885867424645268)) (node (lf 14832803989) (lf 7379562420672666271798) (lf 14832803989) (lf 14832803989)) (node (lf 70926084186193) (lf 1130533260654116912) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 8191210140077751713934) (lf 1080953531370700830) (lf 8560226080294565445652) (lf 8191210140077751713934)) (node (lf 1564827) (lf 9371864809538799108124) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 8265096220299510841420) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 1130534363923857512) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 9002839845076273135624) (lf 11208351879)) (node (lf 15772000427) (lf 15033720928) (lf 7674737337554715590692) (lf 15772000427)) (node (lf 8412670172896167502018) (lf 9371900839435329765406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 936833944040112140) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288440841) (lf 3359067) (lf 8560036924712169029644) (lf 3288440841)) (node (lf 7583703087) (lf 7379508360984463310872) (lf 9076680890955053170744) (lf 7583703087)) (node (lf 114912724082829) (lf 9371810776238875213870) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 936833944711200790) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7896026205551489900690) (lf 900809545872900120) (lf 7674728318260832927758) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 7379472334386467536924) (lf 1071971069114302544) (lf 135801968320663)) (node (lf 16577650887) (lf 123157516910646) (lf 16577650887) (lf 16577650887)) (node (lf 132507191877809) (lf 1062950677531951160) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6510092317) (lf 954870334929666092) (lf 7305649325995941199894) (lf 6510092317)) (node (lf 8389107765) (lf 9298167905236374257692) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 131956428636256) (lf 14832803997) (lf 14832803997)) (node (lf 2072827) (lf 138004682244206) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204363) (lf 1148555360443678942) (lf 8707502788712033533960) (lf 1204363)) (node (lf 99517413499013) (lf 819754099167117364) (lf 7305793441184017317910) (lf 99517413499013)) (node (lf 4228309039) (lf 8855220868584682405918) (lf 4228309039) (lf 4228309039)) (node (lf 8657838161) (lf 698140414741495816) (lf 8657838161) (lf 8657838161))) (node (node (lf 11476787339) (lf 3457327) (lf 9076734907762302648328) (lf 11476787339)) (node (lf 130303739125901) (lf 6346382606463792283672) (lf 8781541983078813581350) (lf 130303739125901)) (node (lf 57729796874311) (lf 9297969755648862617644) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 1130494775464869902) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190542357) (lf 3285391) (lf 8707745985290935238668) (lf 46731190542357)) (node (lf 16308936883) (lf 8855301930079440338968) (lf 8560181070686570725444) (lf 16308936883)) (node (lf 62128917192781) (lf 8264961099116549947444) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995246) (lf 1130500274633703462) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10268876937) (lf 878297595318222876) (lf 8559964871516177481748) (lf 10268876937)) (node (lf 106115288719513) (lf 8264952078723155656732) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101141145) (lf 8855355995265201438784) (lf 15101141145) (lf 15101141145)) (node (lf 68727329169461) (lf 1107993270875504708) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 6124994647185017716744) (lf 4630814725)) (node (lf 12416508069) (lf 918839888039215168) (lf 8707908120375079010326) (lf 12416508069)) (node (lf 9371810785588483047582) (lf 9297978755151535980574) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876131) (lf 1130531058946473992) (lf 1876131) (lf 1876131))) (node (node (lf 918820095354028164) (lf 3350935) (lf 6493893502061884063756) (lf 918820095354028164)) (node (lf 61026184060967) (lf 6641539518842936737816) (lf 7305793455477668479024) (lf 61026184060967)) (node (lf 13490512009) (lf 9298077842039919706156) (lf 13490512009) (lf 13490512009)) (node (lf 16175145189) (lf 698140415546802196) (lf 16175145189) (lf 16175145189))) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 1044912087954685964) (lf 7822122132367603810436)) (node (lf 134702322573461) (lf 131951596797976) (lf 8781713136357328388164) (lf 134702322573461)) (node (lf 5839167571) (lf 123157382692916) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202605) (lf 137999850405926) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 990895282651873428) (lf 1144021518205829148) (lf 828743703887020052) (lf 990895282651873428)) (node (lf 499755) (lf 8855301932278463594524) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 9298239982621621616704) (lf 2056413) (lf 2056413)) (node (lf 69826975031351) (lf 138001997889606) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764803079) (lf 3162391) (lf 8781397851398063046664) (lf 4764803079)) (node (lf 15637881009) (lf 13423370312) (lf 792723702961012772) (lf 15637881009)) (node (lf 581699) (lf 8855355976573503766558) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1130485979237498892) (lf 7315693637) (lf 7315693637))) (node (node (lf 783713206178758790) (lf 3457357) (lf 7305586270103599759372) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 9297933715856727310360) (lf 8781695110963702595632) (lf 7010555477762724118670)) (node (lf 1679437) (lf 100067235512366) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1130534358286712852) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87421443301523) (lf 734172511369134104) (lf 7674584203072756809742) (lf 87421443301523)) (node (lf 31339772698647) (lf 6715326497336932417564) (lf 9076861042636729712710) (lf 31339772698647)) (node (lf 121510330671253) (lf 8265006136212335362102) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084153393) (lf 1130537658700693552) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 6509813789) (lf 1144003926154002462) (lf 936830094944108564) (lf 6509813789)) (node (lf 2056371) (lf 131951865233436) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 9371909871923351961676) (lf 6510321693) (lf 6510321693)) (node (lf 9372058511608756486326) (lf 138004279591016) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 8560172030501967134728) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 16912769148) (lf 8707800041680603316260) (lf 8633859947400709554314)) (node (lf 8412670172895966150788) (lf 9298167906335885885470) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1062926485121359884) (lf 7449944167) (lf 7449944167))) (node (node (lf 5436219405) (lf 3440993) (lf 7231916387398939181068) (lf 5436219405)) (node (lf 11216124835161333678124) (lf 8264952076524132401176) (lf 8707755016679445807160) (lf 11216124835161333678124)) (node (lf 130306155323589) (lf 8265060175009817395246) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 1130533258909286422) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 10939990040) (lf 8560226076996030562318) (lf 1253401)) (node (lf 9076626847213796245654) (lf 8855211860285916020764) (lf 9076861061328427384936) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 8265096208204882935862) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587536) (lf 1130538758749208632) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 794689) (lf 1135014320024813612) (lf 6494001593950499291158) (lf 794689)) (node (lf 12953559221) (lf 7084324430306089467934) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 139654083887216) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 138005219115126) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p38650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b12a7ec43306f153be22f94eea9f720bc56854f983d22af2a7bc1fb03d22b12a79d4f3167953d629585231b9d53ce0f08c68a86750cc1ca54f1815a2f42a61c8bf12292246a618890a9df121c35b54ed8d6652ee485893f119e529294ec6830d0a4a72107c201006e0a2c10754b1821e050a862d4b12976431407d916ea9d707e459e54e981320362a73c09901a9539604c80c0a9c75384a6ed4dd167953860ff94df83f62c5aa6ec1f91b51536e9eb83e70f2e0c9aa6ccadb03c23022a6bd2d525ae1cf496954c3928e25529e5c1ad27961752096c12d29855356a6a8b4f03d22b32a6ac1e103f631f2a69c20729a31a8c11d5461a8c207b455a81db1599533e0f98aac84eb036413a8099056d533618694cb876e1162a63ce11298d53261b48957115724f445554c7a98a2acc0ed8acaa98b07840f68b68a98717dc9c94ac1a98653140ff81e915815316a618acb03ce2c72a61c1e103f607e46264487921651fc24341c183560702a60c42d0e61203e40794bf83fe07ec0fa8aa6a97b52f40fc81e703e62a72a5ed4bd154e076c56054bd83c207b45b054bb81de038c88154b9813202faa5bc1b1035602faa5ac941125152ce04c80d6a96303c407e8107217d52be1048275005152b61b0822aa9570aec39954a98036194aa53c691294b117c24354a388be01ac244492b90fe247c49554a186360f9a80ec0f12039527e028813ea93b081c34f8652a9371cd44285499822e15c42a15497926a228aa4ac6b10452524e39a890aa92312ac24f8e36a91f2524473c93d11cd4e863f993a0a91b1184265804708f9522e32987fb0f2a1752a44cbf503b631f2a43c4190899521622e8470a907117c242548190f251fe49f88cea8fb0804107547b83e607b458f547981ea040c0809102a32f06340c38193232d3afe75f8e1f0302386a75fc18d030e3afa3c8c7fb0f2151de22e865b094a11c23c8c7910ba951d6198865d00760842a39c39128e3221449f88b0a8df1ee4406546d821e04faa35c1d3087a10e406e40c78c2e10f441240c38186003c06353ab886a4eaa3eec7f90c261f74411546988621fe43e488228b4f0fec372880483a706b40e944f18c1e518a276c4ed0b4e13c2a33c5d90c4151962f386df2741518e3fc84311049518655a81e116d538460fd8e0f83ea07a454e4dbd9c1e36f46dc88291b75383e7088e0f105a3832708c831106e3842a2fcb4f16a220dc58e480f901e2acc0f98b1c901f07b40fc8bbc88b717e440741478fee2034407878f0ce2194a0a0c1410022051a22cc45b07921162a2ec05108f1210e00588431081516e36984dca8b3027427b80c0a8a701f4a2954578ff21f2441185c30f3151569cd88faa8a7118c2bf86a1092951463368476a89f1d2433f86b4a89b1974107542588c65092a25c437104151263bb80dca88f15dc24954458cfe1d1435a54238f8a18b4359400980120004a11544386460f9aa20c31b06f550fe0288142a87b21ec459543b866a4a0aa1cc01f02e950de49f890aa86b043c0bc48278ff2209aa19c9112863247c45a542988c650a275cc461040a014c01445058ce6141423b492da85e1aca48ec93f12392116422892c9d6f3ae475b85d4a85f21ec486542d8cf6014c23d542b91f2232a43dc94110f550a62bc84b7091d12e625c94278d2e507aa12c579096e124a441c10f009e0d2c0a14847908e220a051c1b10145508e32d86b327da11caa10c463091d507e2318490a83b1a94170541388c6504aa0dd3eb1d41506610a8028a82f1b3439754158ff208ec34f86a3104d504e3528490a823081c11d540f821e05ca436c5f310d9503620681be827304e40968028837f17dc0df540b8d4250262318494a80f118ca02c6a509294fd60d593f4a807081c352823aa803101422b53f383564fca42ec91f10b9246649a8918a7ff17bc28653fd8fee203a9fdc94111914fe647d88ed92a623b29fbc947112123ce9cf88fc91e3240c4794849909223c29f4c1ab27d14fd62fd93f3880607029f8c8cb11f222029cac5fb27294fa62fe93e890431fe441053ef8012000432d84710d664fb6464894112194fae0d681b101ad4fa620881c0a7cf1b3438753e5860e4f6a492c9250ecd4f8e453893d12914f8613982e0a7bf190c324872e92a318dc31c872e909b21344a6492592a2254c490484b909624929dfc3f9277d4f769cd8942a7b70ed422853d9816e07029ebc20904160f9a9eac27305694f4e442893f118d4eb620b93ac90d3251c43453d1a77211329e7c213080e0aba9e6c0d303a94f2e08b81d2914b251c45253c988ca119c2ea53c78a7e15aa9e2c0b9043e0ada9e1c07d09214f063708292a77f17ac3708804a77b0c6c9ddc273080e0f9a9dcd39f11814ede0fc8b26a76b10249d9c13127254ec60fc81f315514ebe0e081bd0812050a9d6c31906d14eae0d6816303a5241633b847c8e6f21e439ac93f1109037639a86410e6d036e06d801701b9230e4ae844d109f213c461483f907e241431a489f924e227a9d4c2cb124222664a98898a74f043c01453a5835a07529d1c21904d54e863b3880512464e7e4a38944a73b256c43bc90310ed4e6e4a98950a7330f2c1bd5397880e0ac29cac1ab017621b620681c0909b213443641bf835604cc0df5393835606fa9c8c4d70a154e3e36b83e10ba9) (ReplayFast.packedGroup 6 0x55d4937866d117246b40c8833510b6496ca1d88b324a550ee1b094730f8d22ce124927c90b706442238395116622d44a0891f10b622243e3925301d603dc103915f287643a2ad8c2890cbe13a4ad855bb80be060c0869522ab3f007c06f552386ce15a4a919576ab37221449f88b12afd22e633688b8a8771184026809908fa00a42a28559021650ec092492f911a1e9445f892eaafb01acacd55738c1e189a45cc55b2ae5072e4a988b9078d02260e5808900e6415403c959eaa5310c422b4d35aafa52349374089a4fa072c3f780889197080ca94468d838a036a044d2770d1a01bc038808924a649948fc835f09a61f9cadd408980de47e40448d348d1b49dc82a868d00ea567a346d26508be015c8fc87e70fd64a14941868d0ad20d8ca9f878d1195571e3248732ab5b0d7cabb41cba4fa072c82a95bf2b5957160cf8043012556b60e5905524fa098cad6826124b6570c3638092ab870104ae0c0fb21d156b693b95ad033647e2ad6d26500d205fc127826124a6496c101869106be08ac444891f10c2067c8d680ef01f604348af90e92b5a0552adfc4630d2e130424855bd8f8e1e343e28939111956ee1bf8b0983122c22adcd1ad24ca4a0c1a9833515ed34d693287e70fd616440cf928525060d4c8d68569066a34d2adbc46108f956ce0c791acab3755dc3e383592b364a12ad2c5f70379567631c873290bf24fc42f41cb839649f2acbc35f0455564e284847eab0b1184026959c9197235446587c4aafb156c2ae959324dd0b3616683e6868356b4aa1433b86820cec1f354ad80be561404241cb839656523e3c2032959072eacb86c70d760924929820300ba072c93b84632b66124cabe87c7010a215447c888b04561a3c3f39284aafb0d841af957d2509072eacb959f2b560924929869100ba0264ad287e7250a56848fc81cb2b6b064c04255b3831656a48fc55b18d961ba2ad7c10d02b556b60e294b2ab5703d487455a98d2e118cad447c78d2e118c01987c6ab5312f4a9755a78c8a191c01455a58406215447c888b0452568e15d80d8a87350e406b55a188be0d9ca9f95772ac3558446a559f81d2457a259c4630cd20134259959d8a1211ea283c50709f21752acdc57b02f1511e2318695097a511aaccc6892949565e080925a85370b3414d809f04fd56563f79264ab27198c94155918f92194a49cc8bf1275241e4a089070c69232e47c8938908b2114465492992521e8aac7c18d235956362249286ab17080c02e94ad8d1e52b2ac4c6cd0e21561e22e803308e5561642b88bf11ae529aac1c6cd0e6550d60cb9434ab031db43498732aaff11141c9557388c255caabec57f23f155ee13d83e68f8f49bc25984908f871f1c31787c2aaf3080c3478367045555ce0289572aaef080c348822aaaeb00ac019802f235a49bc2ad84610cda55ce264847caa530af411455118576037aa87c8d52ac208a294ed50f253a544482a806d22be03bc92d825d24ca553c941807124a601bc8fc800d00320d7c0c4956b2a6646b4442819f0ab624fc0a188b106520e42a88c0e90946457c03c9276a53b015ca94905500e601c493b9253253a5442a94d27f01d2457c03b807900ea494c94e9529127e242c35895718ea24a1aa94c20323f22214a94954b06be4a143f49264aadf10f430b81d2aadb244c3595549aa922232ab5c35f066a51cca995569801a007433b95678ab211f2aaec55b027d543e02b926f2a1e415401984a901d2457c03b807900ea4a7493b91f92aba061ca9d4299854e0a641f35565a7f62342ab1c55d068e050aa90c20303120d7c0aa95210455543e937807324ee01c4929929d00ae543aab0c8f91115557e2e2850aaa1f126ca87955d89361acaaadc00d002e195c93f865b055249bc28480c0aab3195c359555790ae22fc46b94a48aeb1a6c3ef86490e7115c62ba85710ba93c4e35982d5a8fe242a0e5c02f235a043c019926f08c255140158f151e260404074925b22be0264014820b041255541f381cb05aa539aaaac2a7036e5422aa9c2bf0451554603f9412aa831174034849b0ad254fcaa0815aaa9f19dc2ac948c920b1184482400380b6056c0018084aa9b061c042554b86ce54caaa4c8bf122a1abaaa3c49709621acc32d926eaa8b00c401690e8aa87117c24481572a83547c469553f8d1a15a4244553daa26017ca9dc9132a730214a9bc8f910a90e06350807309250dfe1bf83d3070154d602094e4a8eb0804a3a5533840654a2a98c20306c208aca4986b4aa5f15e4249552d802200340b9552b801a05d2a4dc2030452526c04255298d0a019c115552788c61232a92c203021a06141af822b2a47056ca90c8892a3f247c430435780f212421a9c35707960d4a64fc5770919324e64f8d2f07f6324a64fc3f107d60fb464f417b8b7e16e421b882282ef05ec00c8176a8971f4ca25551d821e04f238bc01f01664eba389c7170c721c4aa8dc7f30bce02b42d386e5052654664a58895924e2252a8bc1bd021e4ebaa8acb3f0a462cb2a89c6830d655446359950f921624fc46794a6aa1b09c4165550b8cf608822aac5550ba92516138871b059625144a3889aaa13026405e41d5879e0f2430881d4aa0f02b4898423b886a10e411d5505aa0a25cc0f38962aa0b07840fc89c6aa0754040f081f9189d540658b94ff83ce)) (q (ReplayFast.packedGroup 6 0x1a340aa471781121a0c48895d30d610d068d6810d24ca022493b868308be11f41a0824724a6080cacb956b2a42221c94181c5038e2504aa7915f108249bc01e800b012a035a1a0d1ad021a499404492770d061aa492d82672b821f0c38b856506811f0e077915e8e2f11f4048810d0e2e1f0c16d928110c64a141b185691ad1218e2228089289e244448f88b5072a0cd4af147c3840e022434194d129ce4a140e285692a851c5e11694e8891b17ec38b447da0aa022424a84970952128c937927708c211f402b805d00b6494c8fc86a52a5d11f682a8089092a12a49378461094649dc24b95d124b61f0c431855b00a211f431b8677250612342b285770af24a148fc86812a8e1e343e28937123e2224a99940490c741540448495095249bc2519277092e218c2bc84612bb9218e82a91ad0f86022424a84a324ee125cae8925b23f204340c188630aca15dc942954702b6218448f88892a66554492948638112415424a84a324ee12a49378497127601e4ab4915f25061964431493b8112415424a84a324ee125c254926f08c2123a45bc6a1193d218e94e80e10ce6561487447c3a0aa022424a84a924de11842519277092e1f0c2ad805108fa18dc9e1905501121254254926f08c21f0c2ad849700a211f433b92830c6e128c93b926510c615942bb928506c656f457e925290c741540448495095249bc23087c30ab6125c028847d0ce618dc32a84a324ee4a7424947c3892a125c82a8089095249bc251927708c21f0c2bc95dc8f87499482a91ad0322125404484a324ee47e408695450aca15dc942868106c6056c430886510c6247c45f88f9122224ec45b87c30f8a0e4c31686af10624a1aaa2c495092e022482a84a324ee49948d68191095249bc8fc95db08c21aa424986a504d523964a388e4a847081c13548558f22175408b85428abf0b44a7445558abe155224ad5d124b641540449593092a15942bb8579250a47e4a1192652a8e215445f885710ca5512aa3c367280955160c38002a8470d8c0c58855117e577a42ac68128451256ae8925b20aa125442a805d280b09149294855892a564c82a80892bce47e442a9405250a1a04ae7807d011250d41ac837124a6080caf4822aa80b2154ac995e723f201f424a90550d420dccac7954490ab564caf391f900fa12540ce84630112215c42a9405117e23e492989151116080c342822b06b205e400886b32a8e195432c865b2506559c93755ed88ba11caaf3c495011257bc92986852bce4a14aa595e9911a22fc48a86b30cb257a2af3d0552bce564c35095ecabdf4154af395930d4a57b60c39544abcf1254044885511f2222ca0292532a96556e3f49284a80b1254ae8824524b51256ac9846320aa501404492652ab64a143409593092a1a9434e9253250254c4ad5c745250d556eae8925b20aa556c02e805b00b2494c8fc915f05a25792aadd5930d42125624a905503265516ac984632ba2496c82a8089010a00cc017954524de46b4258855b28ba124c284955b25391256ac984632ba2496c82a808910ae125445f805700ba016c02c891524a647e48af86a505a2124caf295aa892b564c23195d124b6022442b8855117e23e448a888b092a01f4af392850d021f1caa392530d4a124aaf3c0890d425494aa3867f0d0a4a04af39252ab97080c115449590aa23e44458857117e2454ac98463011247e4acb925300fe1a9424a84932b57572c942559784061a14acb4495892a564a14dc6d10535564e93b90552bda235447c89132b2656aaaf6d05500be0224af5c6832949564e04495d52a264a0c32d926f0ab20134ac955e98fda4a0aaf3c2d32bc9563ea1a958eaa1f080cacc82c52a1d579603d820706ee5342ac9c46101121a0ca8995590caa564c93f55e38fc64a0aaf0c685040608ac44688bf2847245449d9422abbf215c4328002892b1a842318494aaa7080caa9540580ae0174a029252abbb01f424755db811201fcab492532ad64a0a24ac07f0929576634288caabaf196c33f87490d61575632c9512aba702243af9286aba3040482a55cfa35a00bc0c68084ab9b4fb4a8955cb8d02551aa61d4c310ad49f63aa86b0811302243f7927cab93223431a88bf121156a634b9595892e507aac6c07d2b51154e2a985d4a7874f0c8fc552588c601f42bf8492a8e3019ca9248d3a8e20e4a42dc6970923118c248408990b649f434b8089092e118c469849180e61242469c8d324a6499442d90552b2a01f48fc835f03165724942805d0f8e221449f88b12b1a0e4aae4c7e724f956f602e868f2b79565642d8089092e509c93e48d3a4fa216c34b84630112125c4694afd88c6234e03f849090b749f4aca885b15fa4154038925300de47e41af92770d22015c22f927d0fce1fac94292830ad21e343e28937123e234c2454afd90b6015c006801d24ee022424b927d093a49bc3f787e70fd619b445c847d24ca4a1494191ad06a6166c2c38191066a55d457e92530ad201ec8fc557583220cd4a1d49179282245a42dd27d0fde216aa39c4491b51216e932927724fa1f9c3f5885b20aa51cc130925aa8e749f43f59283250e1f9c9428089092e55d4a399252aaeb111c03583610f8e221449f88b1071e0cd4ae291aca8e7093c93e48b38cc6151c3d2485ba5064a1c94292650112125c93e805f093a) (q (ReplayFast.packedGroup 6 0x496e34e9526a4a70194acc51f980d655da1c0c46307010d5e23183568477081c11d51ad840a542a107c661041d457e2339498a1d301aca534f1388ca516a22dc7f708b524d6230945c926701f4a14450588c21412498c46128a1245603e942490db06ac4364119835e04623ccc7fb0f3109fe104827e903f1fe440f48238ff2208a412c7f91049137623284dc837706ac0dd41bd835606f20e1c1ab03850886102822088f3118423c447f88c211fa36bc7fd0dad20363fb880c90171fdc40548098fee2022249c46309250c9e10583268a87119c2a141d1835a07420ebc1ad03ad073e0d681ce90231fdc408447b88c211ea23bc46108ed22d635095248537082414d47dd886e1f72063c7f9018d228e03f9402891f1184a16447d80ca01ac8aa41b78a0211ea044c0890b1e06da15cc171045a036a0dbc47d091e49dc0db806b24a6091c92d8915057201bcae180928113123c93b81b700d6494c23e824724b6092c93282b9122a01948af844501121a0c03789310126125c49984cb2a2649bc487891100124fbc49a891f0a8a137c45188b51e2605e400f80d905760b6c940874905fe03ec140953521d13c4e2479277036e01ac929847d048e496c1259265088a0ae448a806522be01bc1ac822d071e0e4c06c8329031e007c0a191ac9263003c00880d9045a05e2242c68308be3c4c242491588fa066c15c48cf82be00a2446c73b0e5d123e446846308fa0ae40378579091d223625f847c9083196c115c685040611cc11542b988fa210403891f9057201a493b86a5283e11f48fc82b900d212fc93b42b988fa210403881b7119e1a94aca42b385660f3415c4841a3f2494c420847d00ce06dc0448685110a4a141b3893124b654cc44688bf122a11f449980890d5e1d2494392809283118c2b2848e9263097423e4841a3f2494c03388cf092e494c932847d00ce06dc039884124fe4a02420c35f01121a144999533111a22fc48a95ab0d5d18ce486890b128224fc4208931001618cc3e2529d803e02f2467c8cf23f14a1e25f928380e649fe34e941ea0ab01cca0948cf88fa06dc4429285126602244678d358d0211ccaa548cf88fa06dc25f80732826494a442c4bf08c615dc1c0468d8d9a1c32243d565294906e634188cf286e544a0dbc47d03724a740dc87e9250a4a1c23e808924ee1a3424d926f008e125c4998487036e05fc341875f0d5e242c49f88852a96415264fc6732b091a3649980890d1a49da57ec433277906e60db92650372125cad9847d24ca05fc64f927e8373121c93281b724ee06e4ad94487836e022493b847d24a601c42438497093649bc23e817f008e024a243cafd235a022493b868308be34d4243527f831247e278ac32902852bf69298afd036e063c932493388fa022432c865b2506553c9374929917e2232467c20308be2214467822b09120d641a0c56502f106de1a0927708fa067c0db84970112126c937855b291a19cc64f91f924fe553c9418d350d063c54929940524ca1fa49439285100215a41b3878d10ca1f140858933287e25041948928a80b022434181b7092e126c937855b08fa52343398f1524a6067c64f91f924fe34d4acb888d117e2454ab886ae993f010c64f4f1588fa067c02180710125232626c8510836f06dc92981b9280a49920dccd3508fa067c04486830d66242c49f88852b2e47e4037810f2af906de23e824b08fa5484932943323f211f403882071a6a067c044868308be3c5417586b3121a242c4878911128224fc49a891f1192233c45188b52a7e4a143f195d325064a1c223839507260ca41ac94d105760bfcae284cb0b2e49bc0a0847121d206dc0dc8459101a2c643cf8b2088e300e40568470a86711f403894332a43091c92d54339a6a022434194330d6534d623e80890caa196c69a54338112043c23e819f0d06117c4858911127e247c46788b5091215940bc83592afd4a7612e925a90cb1e342b4836710c90d0604492772866126c937849706824a7492991ad2a4247e408695232ab5548623e80470346327aa4ac203057e1d24a4a54e7a9261ac2a19d27706824a749299405a80a47e4ad0955aa80b11f412e925b0346080c044868308be01bc3f692830cb2544c485893f110a233c115822909120d6415d82bd0aca457c9e1c179003e036294ec34115fb092c23e493b8142036249cc69b0d9a194a1a0d265235a022493b847d0682126c937954f25060cd457e819b23f224e4ab592529273022493292770d0611f4044954f2506196449d486582b61f1449c886495fb46b4932847d011249dc24d926f2a9e4a0c19a8047092e2bf4929956b20ab47e464fc06f01252bf6044926508fa49dc24d926f2a9e4a0c32c86831277091c92d92870ebe111ca1986ae90c7196ca7647c38f8e11cea4986b2868311f41a091f9033611cc93787c324ed218600780d88f87022438bc65b0d1b1a0ca764487890e1aca239c47d2a9e132cadc4341a4ca46b493b847d0d1a494c03891ad24ca49dc23e83410d1a494c123925b0f8611f48d692650d1a494c123925b040e0434044868308be1c5c26584728e2f499492d844508b22c52346c0892b4255acaf1928488e749bc32d803d0d1a1c5c94294d105b64a043a486b1121a250446484730a8e578a38bc3632a811a36044865b06b208b438b891f10c2) (ReplayFast.packedGroup 6 0x1cd4ad18228a4bb1c143c152598cb6573492f525585b6494634f9410a49f549492f524d886a0df22abc6832975154e2ab855282ab04340c281548197032ca128088a3f71e9c32951f78b2e050a368c39f08a10a7e14f809b8da2026a8fac895078d47ce18d834ca3e309ec32951af921a1ab238fc2c10e3d026e04d827ea3534fb43565165885e115a8b1c5fb2ae945862719476a2bb10dc1f3515ba7be1f7a8acc5f1101134d6339870c86db0db40bc486380ce565a237c69d28110e0632d8d3481970e043638381019611bc24b916124aa4974a1b8862a2af0e940bb446f81960e042378088a2ab545c3b0952288df125c25f846f22aa455c8ae876108fb234435a446f88de4934a16925088df11bc92c90e928fe242c8b186b488df545c3b0846e81970e0424b825d019611f492a92672a86218e25f927888fb032c12e8381092e11f48aa915900ce0d7c11586590cb64594aa7915a88fb032c1c0808b08fa218c33e868328124942431c4cb249e196c03084970d66242ca3f84bf294a494223ec4cb08fa0974930865b0d0a022c24b86b31a6a242c935947f21d2502c931447d80c2125cacb835f1116235487484bf108249b2065c381092e032c8aa91610d0a12fc8ae847d0996218c8ad50e58d6e231a468c90b0d6f51fc874446f8e6a1ada065c381092e032c8fd91f10d0a11bc8fb90e928fe242c265953123e911be12e808b092e12d4a0591f2819709741c0808b0122023c24b808921ca50fca9780cb24f24954933927100ca43a49d6949b11a24a2c1ac836127f605e4947810f235e00f423785470fc64a32065c0cb24a2493c032871681970224abb80cb24c64984874865b29362344a3f835927f6242c0bc950b003e043c3a991a924d200f415492748197018c065817906b254ccae540cb80c6042c087953304521f1c0655275a90a137c0605273887a46ae30b93a48197018c10180cb21d251fc48586b30cb2196c93987e324e9032e93691ab08ba196c01e86b3121a032c421553391161cd446a890b21d249b4a98c65b0d6554be2658380a98b0d64115446f88de57b426f84e30caa4a2415487712b1152662f7850aa1cb0e0424b8089287e526426580e721ce438c87290e90cb651fca53c90b2a25526607390eaa87f12fc1c04c5786b205e21c0d567287e0e04a978c56a8bb1964359525f807252628a4c7610d69315e62b91489b93198caf64c579b922c9a61acc3518ae052c6b44c35829e053461a4dc99b92053c0a68d672ae231528b3c55b2b6d458e3ae925ea28f196c9de43818112559c1c0915500e250a412794c4870354bcab3914901120e043f79567011250fca97914907025514a9888b9228e553c8b2915906a651721c0d4c522c2529c039838129a21a14aa7916722c645941b387470cb25524a99558587920e0aabfc0470cda11eaa2ec18528b955f62e28626aaef1a143489278a87f559caa3952f287e0224abb9425848e5092abbd14922aa45740d1954322b155d62019392aae310d40e7554386be526aa1fc089287e551c0789530a87f50fc020952f0112559c8a495712a865312ab8c17f00e65054a14916122aa067c0d1954f228e4564ab59164aacf03c40445565864204628fec5fb037947ce8fd91f323ea47f48f8865b00c61f0aab1c3a706fd1ade48586b58d6e18a435a55618c22074201ac10d006a025c421543fa87e0222aadc5611209551e0399420aa8b01cca0a55438cda166cadb55418c2e075a788c4d901453c3e7878f110ba954fe8f9836724d554f61af836123f954c68ae849922b554be044943b008250faa92d3ed2a15548ea49950aaa43027427c8f12aa37542c32d803d121a4fecaf6551780c65762a87c6850451542e32d86b0a9a31a7424954c5a2c2127c8ae54a7a2c212948ad549ba1d255848fc549989ca51daa1bc065286d50cea1990e8a92b196435b546f8ce611eaa16c0650d061d84a1654658d821f9c3f587990ca5517619a8afaa8b710d4a28c611274951362f981bca87f03c407e90baa87701bc0cd8092a86f43a434882bd2867235c4948228a85b5294a3f890b0d6950a63528492a84b03c40839156a82b1a5c2494855a7922152a02c0692a85500e3429530a7b30174a4d53cd894654f29e0c1ab2a2d4efe3f99464a75f06ac9d753bd8d0a525293ec65724f911c622e84708f871a143e153ad8d12543a9c7c05d28754a1e1fd951aa50b081ca0a52818ffa4e3a93bc3fb278106de23081b692a70684ab1494786c256f249fc05d2ae924f63a195b0926f01acad0492788be54fa48fc06b2b592426100944c920707eca6245a78fe6169a480c7f728dd23e62fd93d8900f1fcc4034211840208420dac1a7036911b622e846c88df1174237447588ba11d247bc387275907260d481c8844b080c112448988be1222114c2030451089e101822691c310e49e648178fea205a40ec7f5103920663fa8818918b1fcc9df48038fe6200a245c45f091520163f9880490371fd440d48af918a22ba437c8c510dd237e4818900917f240c4704857917e215a46ac8f911a9236e49388de91b3249c46c4859924e2162453c93d114d20f64a3883c917b251c46d45b792a616da45dc91f126d002e49f800a8c6b242431a45b791ee16da1e3c8bd078d20f645d83c6801720f4005526f8c921c3a932c1ab2b49)))) (q (q (ReplayFast.packedGroup 6 0x4d7aa53c471262e092c95580a725ce49a4922806704c64dfc34282572522450c01b8285121221e439a88cb231e01b411482bb034621864308092a84b1d8424f86b0a4d3450c2389317014e4b9c12b826304964a449bf92ab0cba1a14a9988790e6a545c8c7926901fe4dca934c4d1284a24cc9af51a9893250da82ad1a92909216e25280a720aa4b9a238c471255649a49bf84d3294e1a4442d54a7a9da529aa99c037050a51f2a76d5332522199433394ecaa6749a412d937ea94f49a49bf8471255654cc922926b110e21eca53926926fe55c49a0954f11724e248f383352acd55c6934937f007e084419987eb271154ce934937f014e4b9c23892ab033656349af806b2a66463c465888710f655c49a0825b252255dc01f91e70422010c08783290666050c2ae9388aaef00f41988210aae349a49bf954f11724e248f3825b066a4a44ab3c03b042154ce934937f2b1a4d7c269847125565096035806f0336029c9738093001e00ac02280412522450c142947d24c3498443c526b80ce0d7cae55269814e4b9c23892ab0d0a49a49af8073097e49aca9286af12161cd4a128067248a54be2bc9546aa4b196c32c94eda682553c9c454258d0a08a415f9424a4d311c49558685014e4b9c03594ed2682553c26593890cb249a439a890b0d5e1d7c9c554ed88e24aac92cc06b0d0a196c24d94ec88e3029c973824f26fe11c424b84bf09a2132c9af937326821a0c82ac76124b2450c38b8065231e502cab34471849e4dfca998241252211c419983312712479caa78043033e15749a08143021e491482a849b00d21c5a238c24f26fe0904948865d08e254948f3447184824a44127937f08e201c4a3a887f286254bc0494471808e01149a08471252154cea9995710fd64dfaab8d5332a9e4d0419484712acf0904948552f814e4b9c0bf8445072911c632d8071293611c4a97553386520e149c4824125220d4c3329524aa5f504c9af552580e24a44127937f08e25712a4dc03f0936526c1084471892e12fc265935f2682544c01f84711219548e20393d4a94f096c94851af90f646baa4dc87b121a544aa1fc8cd108e0842a16c26326fd4a361989475287a0e52935c7492849415682a935e96134dcc9a0866d036d210e02282b2814f4a3412e9317014e2c248f3826104a64dfc948868528ea197449640a7814e463c0318b0923ce49ac9b9825d262e210c9a0803d04a64a443338331042221e439a826126fe1a14acb849b045249149af82c5122a1a749c2415586be0552421c84304a64a42421cb0923ce125c12e93172a9e4e2419a80a7231e018c01d8665042221e439a884324d349a4acb806f2489509693f938490b7216c9af526b892e098412e937f262e127c252935f268201cc9344b0996124d7c03984bf2b89315e45c93409613067c02182472556315cae2825d00de0984129931706fe49149bf9291123e1974443887b1612127c24d93732682556c2ad938908f20ccc2808211006e450a584c35f1611315e265934109a64dfc053918f00ca125c38b447190f60842096c0732b7d029e0368261048e09749bf92ab262e50b49359341284a029c252849b26e64d7cae291e7284224cc2b294712489029ea12926b2682094c948826126fe04b48a180370cba50b412e9317048e029c62b847100864dcc39d91e728ea2204a15948509be14daa12d26b2682125c04780a6a4d7094c948826126fe1974a16825d262e091c955806d284a125c04884b526be49ac035822b12160d7c9319245003e06e2a12c25d262e09849bf806d048e4aac934c0472849217642e887e814f029c421c26126fd029e934845d025a196c8a18039033e068c0cd91e7262e491408682472556080c0339597110e4fec42180a7290950b6342928d848e4aaa934c06d01260984123937f255604b493486852286007c935890d12164fec931925f26be12ec9b95269825a450c12392ab0d0a49a49b9925f27f62434935528b8aba050a934c12d2286091c12e8253252200dc32e92ab262e01b493484bb01224d7c035928b001606e492252698cba1a14049926923ce24b4a3a5269832a4914033884186be2102238c0370cba4aac342950b121a4fec43d847128f904b60208099025a4dcc934824704ba094c95592910d0a4a349a084a528154a3698b806d251a125ca12c09302fe066c0cf954f248a479cab59388a51b1974342931700da1ac4486890b122221ec931943128ea4d7c8f384b52ab6024c9c4817f032a0ccc1c8835f248949e60988409054f17ec9c9412d813201b493693850cfe01049468093048e4aac12e825324f24c5c9489425268211840db85010c7e54d4a5c847900520a9c096542580da502c24d935f0336067ca10924523ce1594a38540b807e1974358890d27f621eca42947d09be0a04a9a528d813201b424b84bb098e4d7c9a0928b24c6157c955528b8cb6529a93cc06d013249b493ad38524e31d149c5526d85ae0362935c25325221974359526980da1d849738747270a455616b94e898af011402180412522479c8a1925f249e23343b0884725ce51d412e93168a2b00fcaf682110a8a3c52287c68522a9054628785bd0a29025639a926323f2007c62b400b8d2201ac101845f0e6a51fc93191f9091202540a8800aa4cf1a4403582bf2865498e348806b24c3) (q (ReplayFast.packedGroup 6 0x5e29d3c0a70016559c858538580ea4e9a2aac5552b6d4dfe15c918f02ae0aec16d92ab24d31a44114471f8d8e029a239c2b9001642c493480848573029c00590b100b6017c23940a7a31e055c00590b1014e015c02d805d00be4914955935f0d3e0b6c45182b92811029e053938526bd0a760888326814f4dfc00590b10d06128cacf802b006600bc016934123ce450c053829d0342568a053d37f0d06002c85884a32b3e00ac0199341005e479c01691432b8e122405392911216244c39a95930e3d568e05392910cf6002c858937f09461a0c14e855b0686568aae3c0a72522002c858937f09461a0c46a8913053a09442b0c56125cd568ead1956c8ac3002c08090b0853b029c948867b26fe463c0ab800b1fde3faca2e938906961584110956d0546568c13680770539568e11080bb02811c7eae3871e853b026433d8461040a00a4088812904420aac14e83e705ba036292ac07724a9567e9bf8683001642c425180a72522555c2af559780ea567c0be55938aca029c948800b2162564caef92452b2e08fcae85597814e4a440059597255609b48fc8359286a568aaefc00b2162062c0a7931723f208fc9555593a31e01dc03a92ab248a053c8fc455f801642c404295972b25029e9bf918f0192055c38c800b21623fa47f6820d00624e149af805f0946157c03b92ab04d20bacaef80a70109577e32e803110a6214443d873512120844a8783f304e2577a053d18f00ea029c922455f8abe002c106918f02ae02648aa82692bc70b6c06c5385a31e055c03c869d2709577e342805d2a1e572caeec319083e0f1e165889f078d576ea9b89132a2557663078822aba701e493f4dc98a8e3722ae8c193262d568ead191e6ab9f00cc9e655cd8d6e2142ae3c00b216254dc0428033005a4d04ad09142ab871a1435955c185765122adfc5652a4d56f60e5888f052556e632195c688e711cc9af45738cf615ca28ac6670a2956ce30a93a4ab630f9c3c9c793064d56b60268478a2cf12c48b355ab8cb200bc0c893ccab331974a99556d8cf6014c23f5555896e507a36ac6d504fd463ead6918ea85b00cc04254078baa044c2a15385a812163ca0f53738946544a4a9c65d0cfe1d248d79532923b043c1a1814290b715e425894288ae7014cadb415782ae157e42d9142859b15cc2b685d482af50b49bf800b2162055c24b84ab094612a49b9935f268201342809275091e11e432a86370cee4a442a2855b122a4e2401891e7248a0cdc0c1810d024b04941084157801642c4166805d2556055c122959282af002ca16815704de002c85882cd00b2463c02e92ab00ae157a166c2cd285a4dfc0ab92910cba56649c2867f001642c404295372ad90b3600590b1059a1c7e0819372859b254c9af800b2162061c499924482af566400590b1059a479c0ab918f00b21c7c042819101d64c5c12892e68e3f055c8c79385285a4dfc33f88512a6e56ac48e891325ce1d24358862b0e3d055e16691e700960814acc895326be118ca16937f001642c404c80790052042ca5981c52b46501c04288510e6a217caaa856502d6055c9225407801642c402d805d248a4aac0b59406ab47002c0c690b0859b254c9af95ad059a463aaaac07901b2502415d86a52b450b360258463040a01e404c80290222002c8588fef1fd652cc06c843902024b9caaa82ccab5b002c07490b0ab57002c8588059285a4dfc9c288510e6a08f495582c52a1d56664a9935f001642c4018803325224d0433d92752b324dca93ac4af036d254e00590b100be4e14a16937f0cfe254c02693410cb649d4a7755a58306021293ad42d24ea4dfaad1d50f2555254e9c2800b2162017ca16937f0cfe254ca5252718ab624d24a9d59926e6002c858805f270a50b49bf867f11ae235442b89132b4602140c98187031a4c5c92291e7021e254c9c4865924e21ac2ad1c00b216200c401992912682568633d84c3036d566600581032161565e1289269262d565633f874729dd50b600590b1285a564e08092e6ab1f19b426281b6aab70144aad41b7809a06daab8c5652811554e3459552aacf00cc01793411172479aa53c333294d549603e9426a85b002c858942d01ea450aa76c6672909529e3328210a87b135c36b543386360df242ed43d0721049642e8124a85b097c98b9269270a0924955868b001642c402e82552522097c98b942d045249ac15d82c5248a50948c7542d801642c4018888b2a6e021424b8471285a4d7a238c00b216211c424e804d268150b600590b10d2e0d5c074918ea84b01d4a7452698016064c8584b09857650ca42dc00b01ea42c2239d58d248911c600590b1092e128424e8b08814f002c0c390b08017002c053935f00e601042389317034612fc04940a788e24c5c05386832859029e2389317285a002c0208471262e029c973952510b6005c038806d2556463ca8b88870e6a21ec485942526e6134412b929108e6126c9a0850108f203042ad828123ce00ec4844473814e4b9ca92885b00e24aac036918f08e6545a42dc00b008211c498b81a30126549400580a725ce125c26884cb26e64d04a12885b12164aac39a806b286e08a48c782bb29d1002e2389317014e4b9c8a19269248a095c131824b25224dfc9558285006e1a14033890910f21cd4465918f00da529c24b84bf0016) (ReplayFast.packedGroup 6 0x59de07b8e40a35f06ac1429676806f17042e984610a26118cb3982870cc227c401b8e6f1ce600fcb3d8e7b0eaa1a0c24d91af121159ee2e085d308c2144c14389f1006e39bc2718e770ee627f43ac8e90806f0a1c230803709d2139c7c6967b1f221dcc4fe87591f4559ee143846308c23e2433087550d062424b3cc87b121a1abab39c46308c206acb3982892cef27c4b3ac0ab133959ce0d781ab1cde39cc730865f047e09041218e6b1c2639ec01984a900be1d5434186b1121a244c9fd95372bda02142a2817f032204fc72c566b9d023a14b3589e59d0a3a0432b83cf07c20ad473381af07ae06c473182e1057e278c1438e61040a3ae40148e6f08c639cc035849b2779278e0d781b113ca278c014566b8cfe195c39d81af0362081c014846108c639bc739849b0d62242ca3f966aace30a1c730566f808a384cb36c1b1035a03ac06b8e54acd7118c739849b24a64fac72a49018bea102c480565183fe5942b34c22d074609b2378c6f10dfa194ab1fc4110bfa58fc9fe87a72cbd599e3fe86d30ba959969f480492c5905be0b5816f0051598e1a59630acc31184232850aacbf1bec377865282e310d430a817103a5597630086031b6d596e21a8163039d596630a816503a1595e30a816503a5595621a816d039d594e3808512852b19dcaad95b7016e070a148c295077e0a42b28c1f503d22d82b27c1f5134d59369959097093a4d22ac4c76f2b11592e24c84a720d9592625384a52155591699a908709564cf2a47c5e30f3e201ca479644ac8f1b3c26e456f8ade1752b22c53f0a9958b62fe962cac8704c41a956418bfa58fe208880cabdf17f4af756318cf20882932c5fd2c610b9e3e8861310450b8e17383d505c504ce0999264ac271024b0945a78bb625342d3563d8e02142ab1dc22d06fd58e63949634ac6f183cb1ac43b104958ce2f993b4ac6304c4b16562f8be255cab16c411272558ae20893e90a06116ab14c5f127f94a1e13882ef250d58961da95fcac073154b019624ac4f0ee422a53e5885a4f92b12c1e91b951f9620285f10fca2032b11c0cf2c4357d41658899111d587e1dc95feac071684b01561d880a4ff2afcc42d2bf14e7630584290f7e4e72b0dc3ff07561152b0cc8b528520deaaf3d5e71291585e214860b103558562188454ac2704c40dd56118dbe315e28f892487f30fe462b879f10de253caf9560f8bce2012b06c1132c171e542a1560985e24d02b03c3ff08a94e760a9881d273a0722b02c3ad08a9580e62a81e1164d580642681b4abff100c22a55fd86261162afdc6790cea2042afcc30708ad57de216830b08ad57d613882f1052557ce37285e7100d57be20893fc9183179c2d348a5882206fa1e0c3ed114a230422683c307820a4c19c88a7112522969fb88a52bdd45563cf9154abe31b0c13755ef85260f1419c55e98ce25622af3c8e70a99578e11b94fc8de71bfc3798652abbf107440c46d188561b42ae8c3f70f3e200a945c9250ece16bc9458922ab9b10049d392e6ab8f0c44a945291881e4a42ad1c2130699567e38d881aab270c6c1a855578b8a1442aa6c6732b6d4ee622693b9100955162f8880ca2ab0fdc8aa8802a52317c494855218be64e4a3f2c4310c1e11543f28822a7c710c42008457274f4fa42fe82a927f94e2e09883509fdb10041818feca7130c44973537f87724d7e1868458a6831c6c4925317810e09ba38fc63b0e3d4b9e1dc8458a557148c9df48ad913e22b2948c70327f925364a688df0c412496492881aa51722f4277515b8d36456a922c6112755480e21583a108a9479e3509526a31f1fb44065155a7c60ce209dc13b2725450e3728bf8a1630eb422c505b8f6220327f7c7af10193fb621684569fd717ccaba4fe98f7e206262bc3f30bc202bc478c123036921fe478895a90bb22fc4a6485389ba175238fc6490e1915861d084588abf08b416f45558dca451228ac5f327e513062f981c088e301f4a10435d88560e7c22a42b985720d740358069207d0d7615c905b00ce411215cc05b00ba017c90141cd8cce54ca0cbc4c12a89055ea53833310b9029e087819900924a2a005c157231e029c38f95d326be002c34892ab04920934973819706b9002e43f93a702ae463c38f95d326be0ae400590b1039a4914aab954c86bb463c00590b108e249141ae92e701ee450c04c820d02ae0994239c0772bc50d760ab918f0e3e574c9af80a70492097c23992ab262e214439a891e839b315c23893a702ae463c38f95d326be0ae405380c90e323fa47f680750ac2214c428887b0e6a51f4108819707e64b9c124825f22aa4aac98b914323f208a4195828306ba0f1a0cbc157231e1c7cae9935f0ac2214439a937f10a621ec9fd855f23ce043c03a887f08e20834053800b21623fbc7f582eb01ee450c04c804901be07342aa93410a2a065c0b1925504c91556024866d2a42155262bc55f23ce11c438f86670cca4d04aad93888ac31584239c87f274e029c12f8473262d21fe2af91e702ae463c38f95d326be029c00590b1093a315a2afc471274e029c00590b10fde1fac9c5931727120cc40c894a710fe50c4224839488e3055c8c7871f2ba64d7c053800b21624a4412a92e70abe11c407b91428abf029c9488157231e1c7cae9935f04864aac9d382b92b9a157aab3c10f0332))) (q (ReplayFast.packedGroup 6 0xcd46a34055806e0f841e78053008e01441578055098a3d3434a86c31eb23b1c78483cf0b920f5c1ee87eb1eba0d543f383371ece20947b0874b102a354a34ac013002a0f742e786cd28c913161e785c10ef213fc3f5880d0e2501567638e29035a19f434c86970d2a3c747a48f6100ba56ec77680550aca09940ce952d06b247e444588d5091501560d783d707ba06b40ba817d033a0dea01bc037098a399c02a8f45008e0d1a23ac35708e9162639e86ae88eb03847504055898a399c7aa803700aa0a2c7848045068f03d471440558b82174c2348513098a399c7aa84e9006e0f3c1f082b500aa01140278e291d8e0d1c7a0819115ae11d410c8c9688eb3b1c0d58b7910b6048c65b8cbb095212742c48f51282a3d221a3c3471d8e0d1464b825910b63d442548cb6868f3b1c23485c10b9e3d742b1878a80ab17042e984690a2613147338f5509d200dc01583cf07c20ad478489e700aa280c23a834710223d7465f88011ecd280e7148f0909d2197c107888104de50aca428497093a509c7a44475834213a432f81ab0282151423a88cd108e083a4f3c1ab16f2010c0d98ec6898b131474080e513cd27ce5bb80ab196d27be0d6960293cf4fac75a499f81c23ad235fc0ff1c7113161e783e1056a00dc262899f01f600ac7098047008a010c73796711cc2279c73d87eb1cb2398473783cf0b820f742e78e8906aa158c35f49e78cbe1d54484888110f650ac48691611cee134493f8e7309361a0c35849e58d3a55524cfc0f72cd9246e9f58eb0914313a4254948490bf111c658485b83562de4091811d1976166456b483f81021f6e3f782648f17151c65d471d836206b416d80de8d8b246ca1594848d7f151c19b8c988cc321ec45044c587c20f5c26293eb05c905ce0d781ad02fe06440c18f0b1dd20dc40b944c5898a267c0d881ad01ca198406f8e168cc303dc262c99f079e0f8415a8037098a1b14b3885c10b92174c2e7928100563984709866128fa21e439a86bf1cc60174aa946bf8d961d0c7308661005651f443d890d10f2217c1008013002a0f3c1ee885b1cf61a6412694111cd61c74737845d0fb620fc3c586530cd61afc744834f066632723edc6870d123a34a238e728e3b39ac7308201002600541e783dd00a219b472c834d0ca60cc43c589e7191220fc343871d1d1a1f6c650485b8cfe1ac424b84a9094639bc739805110b650a44518e591cba15941ac89e380b6060cad7499f879e0f8415a8037098a1b14b38899f035606b4a888e5505822dc40ed8bfa933f17042e98037008e144c1e783e1056a13143629671036206b44cf820f10fa246449e80e501aa3a9a4cfc047036206b478684e919160b0406a8e9a8d8b59c478c86611d0a083c440942b0d8a011c72285d30b9217042e781b1035a03ac06f8eb68d8b3a1401585d3035617042898f9909d22de423a80f71c8a010c0468edd023e2b5a262c037079e0f8415a85d3035e06ac2e081b11d72013c28984c51f323a1476e84e9051206cc5bc44c58b82174c0d881af1d72144c01b83cf07c20ad40278045036206bc75c802b043259bc26280f71c61131614481ab09d2197c49e8c8b16f2325c48d82bf2856521423a81231d86386c12184a91da900de1e783e1056a174c0d783d70b8206c401b84c5040a083475c967d0052144c23189f3133e0a24b398e851cde39cc73189e505c21d0c15f8e7b142e096c3628e13093a28224cfc5c10ba6144c1f081ab07ae3a047f0967b05c23ccc15f8a0b015e267a262c037079e0f8415a81af0b920f5c2e081b1098a286cb3889ef13c60b8410380292cee59d4742874313fa59ac73d8e91104a4ff450189ff102a200474687e11d1159d60d59674acef59c40d5899d01563a024f1d67113c606c40d680df035e06c4b3f82072ced59c6b4096711d01286e2628037079e0f8415a85d3035e0f5c2e081b10a261184014820705c25444b3f89e32d02286c7405681850a0a2478b567facfe0b0415e8f36acff174c2e485c10b9e3a7415f8eb6aa2306c40d680de898b00dc1e783e1056a174c0d783d70b8206c40d68f551cce3d6478484c50516144c2308029040e0b8478e89e3058a139e06f8ea0806f0f3c1f082b50ba606bc2e081b1006e3d54733967d1e120a2c26295110a251316784828b035e06c44f784e709d23d347a284610052081c31f847b098e1314134567d9cce3d541e783e1056a174c0d781ab0b8206c41028eb90052144c7a284e913e202a44d751af893612747a8825b1c51286e7318e551cc20af414389e2806f46bc1e783e1056a00dc0d781b113e60a1c1448e61040a00a414481b1035e0a1c7308eb90b82174c2898e6307c20f5c9f582df1caa286c15e86e51415286e73183e1079e0f5c2e082df1caa0af49fe8a1a93e70f3c1f082b513e527be0d781b113de27c401449f3835e06c44f9967793ea00a2a88c46113e600a28d7c3cf07c20ad40d781b11d0246bc01482051e2e0a144f951af879e0f8415a80371e663a040d881ad08c2118c7ca8faf00721a4403595111e2e0a14333947d235e21e2a88d5111fa6096cb3b51af8e6a232c8d755119e66118c7d7806b0d2211847ca849b2a222354a52551180d61a440d881ad1116545c8d7c2292a223ad201bc5d3035e17040d882070052118428980371d0246bc78b967b8482) (q (ReplayFast.packedGroup 6 0x73201bc055035a580c01b95111cd500de01b806101fe131c1f083d71cde0b941708c890d0d39be01b806101fe131c1f083d727d649fc16f8687849e1a1a735c0ef1ca9398e0d581ad29791a1e7378e7b093639ca263c673008e131c3434e61a7e2521272ec49f094a3e226a3c7d906f932ee090948e81ff4fac07f46bf8d9a560207fc6bf00aa03fc65d4cbf835e06c42308047005132ee35f805501e6395264ec4991f212dde1f083d7197528ae4c489b703b2275235fce7701f60152030c05500c21afa50dd3eb05bd1ab63d3880c81bf1e9c3cc406180c2015406f8a2a850b130c5bb40df8d5a015401b83e1079e0f5c3bc8285055e037c722824304b2389417082bf1939037e02a80df143532ee1709510994300b40198e6e81bf0f3c1f08285055e1ab40d883e107ae06b406f824305c10a1602a81010509217e222844b1f050a163568e1300aa0f841eb828505c254440728e16850b1ab401b87791c8a093470980550486388c142885e993b38b41e783d71ca2114c3a6844719e5217e71683cf07ae3944229874d10bd322e39b82288d5b00dc366876f0d5a32746454695879e170434a4c9d8cd21c3c34983cf0b920f5c2e0872f101a1f844114c8b80c20154515ce7b01ee38f250bc04f2cc51ab603080550d5a285c07b8e7a942f1f9c01b876f0d9a17241eb88230d261cba356c05500c200dc36683cf07c20abc3568e3d0d8e27ba356c1b1035e3ae410283cf07ae0f742e7849724fe1ab471e8693048609643f394651c4a38b41bd84531ca2025c72646ad840a0f3c1eb83dd0b9e1ab424e8fab0d26090c12c87e728ca3c9c7b7837b08a63ef404b8fb88d5b08141e783d707ba173c7c88693048609643f394651e463dac1bd84531f463e7c04bc361088e28aa030c03707c206bc1e781b10d5a018404b8c8b1d720abc50b4c8b892e49fc59284a9094629a2592ce35093638c235fc6bf164a0152319c633095212ac7c646339c721294718406180c2025e02a8b250d7d0186356849700aa018431984a3012e39cc6448a1a812f025c3548b9c812f174c2e485c10b9e3c3c04b8fb28c67018402a8e131c8a388c04bc7490cfe1974b3c959880c31ab424b8055035e06c475c8c8b1c26391471887490cfe126c71a8c891c2e06c40d7820508c600a40278e1b012e3ae471880390cb6117445b89332842507c7268e1f0aca1a94030810d1c4a1abc1b38632991706c40d78eb900aa12a407b8e6e99130f841eb81b1035a037ca0e835697f7016402d89151d2d29a64f28f88942f19cc50b46ad94d21ab25ced41304d12dde2ac8476964b041407b8e7694d34fac02a8a1b81d603dc72a46bf8d7e384a356c6ad00aa384c35f81ad096e580a356c0551c261ab471a80e51c2e286c7188a691c892b5e03593bc94d319fc35481af036206b4aeb890b28fe5294a4180690aca387c0ba817d2cd2037a356c0370d9a384c50d8e310072196c02a83cf0b8239443af86ad1c7227943b78e350d06542c486890b27f621ec39a94852b32137c71186750e1a20343f186830b920f5c411872f01ba1a7c15d8e2500d608a250fc8230e5d1ab63af865b24be4fec48686ad0cfa1a043418e4d1c6a15dca044a1b9c2601540d781b11d72388cacc895310f6391448681b1035e3ae4711865d0d6a544c3b08e351c7212bc93f4a1789fe56224f3c05f0911216e366949c89a70814103826688eb3d147a6808f8ce61a1a02ac0551ea2134c4f38e67006e0f841e785c1011e125c42d8e29095212ac2518f451e9a3d2402984ff055e11dc2ac84750c82203438a485b808e010c7a28ec709363d240d993eb1d4202340d581ad068e3bb40c081c715390d1e0d781ad0af205d2047c0551ea2134c505802b1cce174c0d585c1068e011c022804310b63d147848ec71e9a143492f84e5119a211c10894751e82068c50b811d011e2f1250bc08f16490d1e1a38e669417196c32e8f4500a63c22501c6810d65279e2698e67006e0f841e786730cea19c415783471eba3c247a283cf035617041ee85cf00863b1c2b183550a8e0cdc5ce80a91931134e26980551ea200dc3c58f45036206bc4f380291cce118c7a4849b10b60d1a4f3c03709a61e2c7a284e700aa3d4473389e7092e126c7a4835701c63a824f3c205040e09a442dc1ad09a2580a3c5c67309861a1e27f847a89a73d3407e8e6680ab399c2e981af0b8206c402a8687005211842318f451e921e2c7a6850d09ca126452d84d301f238a23c5c1b1035e01543438029006e1de42318f4908c23d14325866907c20f3c1eb85c107ba133c3f587e70fde20347b08f410e1e0abc12191af1e3a0dec1b08a2e8d0f00dc33483e1079e1704102864d055e1a1c3bc86c98e1e1a563f5880c8d0f015401b86691cce174c2e08f4d0d0e3d1428684e514d11a1e1028f09079e06ac1ee88b909923b1cadb85591eba0d5419b81b3134118d61b08a1e89cf06bc0d895a68403190438a405580aa399c1f083d704021a4c34c82e109ce38a402184c489cf06c40d680e109cd080602a8f4508ba00ac0098015006e0f742e7878b009e3c2410086670d2a3d643f587e70fde51947ae8f611e821b243c68687294e211c31a478b806e1a5402a84c59eb23b1c7a283cf0b920f5c2e083dd0b9e1fac3f387ef1eba158c7b388251ec23d041a88547102a) (ReplayFast.packedGroup 6 0x1c7450dcbfb14364fac78c4a1b81ce0f841eb8a1a97f7039c1f083d71e9a286e50d8e128e3b05cc32d884700aa020438e8f4d1416012c1344a0b9252039a38ed3eb01d63a74505867f80ba4ef20b9c847090e118c02a807f1dd2012433f80eb02e64fac74a467f80fe4fac0748ea082e71c742318ee900961a9403f865b01d6282c77e867f0e922434489951b10f654dc0b9808527d62fea38ec07f0e3a2794799cf4d1e3303ac7564f179d8e03ac74a4f0f8502030a785c9e51e993bf69f58a0b2bae3a825fdc05917f63ab2505c5d30b9217042e793eb1d6d05ce0b981210421211e423800d020a2426076941a908f211c02a8efd01ce06ac0d88105017a24249f88a0a9dfb121c2318ee900aa020407381ab03623b5606282ad04d1211e02a80e7020a211a766cf0d1d9a19d41568221068609b2243c0550202121c7a44a0b89be140c2848f4d28ee3d12484c0e705020ab44848f08908f06ac0d88ed4890f017c07381ab03623b5407381ab0362121c05f8929017a137c2848f4d05020ab47a294771e1223344238908890f1a0c0d5804b1e123bf40268f4514161a0c26f848729093bf606182811dbb2424a4094a49db3140c2848f8c9dab00ac01980311e8a3c2428482ad01893b0e00693ea9d6b17241eb88229d1b196ca424e819d36494c78c408f895e023a72acf5109523d12345c68b2aa608a41628ea09c8312bc65f4e138d9a1a743b78732997f13fc24748b381c6384a030c05100c1211642288b2993b03a407a8e54897312e47e04c8b991607740f589b6991726a40ef8a4e939b06ac0d689cc961327244cc81f713a927364e689c903e626624e6c1db03ce26a24cfc1ab035a5942494c503296d240e4da81db13a512e664e8faa82af06bc0d8864b0c9a00a2092c69b0e65039e09280e71f8a267c4948faf00be055c7ca84b91e2e00fc0928497035606b44e680851206167409249cd89723c5c09280e71f8a133c7e989291f5e055c7ca8667092e576a494c12501ce12dc7e244b989720114720800d009624a225cc12501ce3f1425c84cf1fa512e609280e71f8a12e44cfc4d11c8112e609280e71f8a12e425b8fae89731a0c0ab8f950cb603d402f81571f2a00cc0928497035606c40d68e8109723ad405f93eb09be01dca4280db1e66231c15d899e89733a040d581b101d63c3a0abc12501ce130c7e2412581ce3f1425c800d02ae3e544f789cd1d6a01e403680751f5e390477e84a31fa6563c33688b92ad23a04adb8ed91fca2c240168545021a060c78b8665066e0492584c8b92b1e0f841e783dd04aa096415a8351235927360ab8f9501ce3f143be80e31d01267e39a822882af06b4b0184b9001a00744cf8e41095212740198fd31f5e3ba403e8f331dfa273478b87ef0fd63ddc7f2818b06be055a4e6c4b900f23ad412a80eb1ea9267e25c800d00da01cc75a8faf09363f4c12d83e1079e06ac0d880e31d0202f413082b0897312e474093eb01c63ad2494ce8127d6267a142c677050912e625c8fd301ce3f140d6877d1f2a24a40208e410952580a494c4b91fa6039c7e289291f5e49fc7f0867f08c61df47ca865b035e06ac0d884e7017a3ba4014835705023ccc1028eb51e2e018c162803f191524a625c8fd3035a24a4b01477d809a1df2494c0e71f8a128c24d8e411f2a01043bec501296d12e60738fc5079e06ac1ee84b91f5e24a472089cd0efa092412a825f1e663c5c7bb8b091d0232fc45c8ed9069a0cc40d98b9a997f039c7e285d30b82144c29b4b098062039c7e2877d2b1e14dc7ca84df093a4394a7649cd81ce3f144948e4109723ebc0d680372b1e3e5424e960292530f841e781ab0362096c13080370562010405e40e7835e06c40738e811d8611840268ed51e163ebc76e8929139a00a452e82611d19273676a8edd139a09847e949cd9daa01bc77e80711e663b747858faf093e550c12e8f7692533b547618929011632fa494c49716123ad47858faf00ca3b5476184cd1fa61a0ca5288d7125206b410389cd1e66033c1144f0b9d86039c740804d1daa12d40398e849dab2c2476a4edd9dba039c740851707c20f3c7854ee9835e06c4103807f00513b0e28b85c10ba6142c5848eb501ce3a04a5b80411d852c267748b089917322ca3e4b09a7d601dc5848f329e4f0b5c06d4b099f5e1a4403593eb00da390425081ad1612036a774c0e71d02145c7938f551dd206c40d6807906020352793cedd01ce3a0428b83e1079e0bac785c2b11dd3174c0d585c10362030c05e804d0a153b760738e810a2e174c0d785c10362012c7748eb91db93ba60738e811dd23ad478580f31ea93c2e02581ab03623c2a774c0e71d02012c0d581b11dd23c3e7aa8f0b854602f2774c06d020a390276ec50b296d3b5675a8ec381da390274bc48f0b2e55b2073c0e701f23902073c0e71d6a06c40d6806d01ad3a46252924e9d1b127c7e94e898b3e1634a934e8589ce507a73dce7b188e076458b4e7b83de07745624e7380f25442737c6570d6139ae7a68fc92aa63caa730c5eb07fa2012343ceb1093e3aaa030c1af0356557202ac03700aa399c07a80e31c5201b47504055820203ec0778e1300da395201bc061006e02441e781ab07ae06b402a8451297901560308037012206ac0d683b7297900de02a80fb006d03fe01f86671cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x55c24b80e1049a132c26884cf090e3d447d58fc109ce4fac0798eb089cf01c40368f2f286e3ac2267c00d008200da243c48701ce06ac0d884cf0d29121e34a849701ce0f840d585c907ae173c0d880bd017e0a0426f86f9090e139c02b807100da01bc2e982df024a1604065865d08ea3e2479194371d4d139e0d581b1017e137c05e82810d16196c23a93eb09cd1a2e9f5868a88eb00fc23a44879e123d1401f8486891701ac9d6424d82ae02e407381ab0362015471a8e3d09161354126804d0a123b52245c6830172015424b84c3091638c238ecdc9066e50fa245c65b01ce140c0d589290186012c1408e23125a12ca070c49702ae02e4073848b01c201547148e351c7a3894035871d0efa1dbc71891471c891c76070815700aa039c26a8673009a14242cb847e81c3038434ac08b006d038607080e68917039c2458071006e038602080e089171cec24b81570172039c0d580551c6a38f4341824d0efa140c0708e310186012ca8582811c46243443d84b2849b38f471a8683040e125c07381af035606c426a84610ce60134284802908fe031402b855b05020ab470d8e2300763b720b9c69100d61cd4a55822882af1b1c05c83cf0b920f5c1ee884702ae090c34a87eb049e09343f3834f1c5239247118e511c5a208c2298333088e34b469888291a5d055e42380e70b920f5c0ab86cd0d261f9c50f415780aa055c00681ab036205cc14080bc82e7039c0ab800d0172122c02b81731252327c03685d38ba6039c0d581b1017a0ab438e45d38ba617242e085cf1e6e3e647e48fb323523ada38ec4e70d1612cc43c87352aa639ac0798e9c8d173e340798ea689cf02240798e9a82e702e407381ab036201547228e25193e554c7188173110e140c43d80c505020ab471184b3807e199ca3e4157806e055c020871c82af039c01b8c9f108e19a405c81570d2a1c34281885e89170f841eb82e107ba173c7148f491eb23c74259848b006e2ddc0208ea102ae139c1628a0d141e5192245cf4900d63d640d6806d00de3a843458eed058a222c60b88d5010e122c0a68aea908f039c3b687790172211c01b8c9f1102217e5bb885f1e923d347ac8f1d1e8a3a8403584992759217e5bb83e107ae0b8401b81af079e06c40b9967f0082115c131885f140a281c0144881849e38a41e783d71c6a38e47288e31093209347168453088e363a423c0e7001a038402a41739c6a38e47228e311c4a126493340e1835606c405e8705017d02e6073817301c2125c05c8a69193e015205cc0e701721326494805481c3015405c80e101ce041407589291d5a01e49f54173817205cc24aca0b00a905ce0b980e1108e04147d3417382e61254016802f0992328445c8e588993039c0b98495006200cc4408f0d0992327a440c0e7017220fe0d581b1099f0ab405e44958172039c02a8929092a015407084cf107e06b4344c0772965133e1f083d7035a0b8406d883e892b015407080e702e619a4366876d099e1c343878503055a125407385030d261db4366873305761a2416d883f820a3c62344c0e70a06137c02f81051e563b6493493d329d9125604081050929133e34a8172898b0074a5444b38d121a4479b448781ce06ac0d880bf017a137c14082ad1e12199c23ad48527e251f2070c1730fce121c7a680e7017203847a4847512123d840768ea100ee01d478e89371dd9121e0b984cf01ce02e40708f4913de11d624b849d094211d2070c48700f23a8405c80e701c2399c07689291e99121e23180b91dd205cc07381af036200dc014815709663d142438f1d07ae0f74a23958d097a3d841c18eed06ce28b2243c669094e3d343bc85030d2a1c3205cc173001a00dc026804901723d14243849d094e3d2478584c4890f02e424388471e91121e0068037009202e4763804b1e1201347a2802b01ce05cc334805f11023d041268b9d1e3a3d645bb93ad1d4102e6006803700960134015817301ce121c41f80b914363b0c1268bfb00be246c72a81911c260214440885128fe3a0272ac00d006e012478b491b81d63a8a440c91b032254e44404bfb81d63aaa50dc00d006e013424b8a1b14d102e60b9883f0d32003401b80e70cd21b343b680b8907f20fc006803701ce05cc3348b9d001a2ddc0758e9c907f088c41f8172973b1b343b68693017302e43668013002a0f3c2e0872f028e3ad241fc00d006e012c41f4a6994d212742538fa694d33e242508f8c94371de4281853681731c3405c870e9237199cabb4487890e211e0b981ad097a580a38ec00d006e012c3ed4487801a56a40b9c08101ce01540b98497193e121c25184a90c663e24505800d00962e72243c17300aa039c24b8c9f1caa02040d581b11f2212742538fab1f82118c28184871dd23b52243c00d090d19fe102804b005105ce0b981011ea1121e075891a82e7015404080e7035606c42438463108e05cc0158033006200bc7748ed91d9a03145fd82ad092905ce423848700aa05cc38e867f14361c7423184811dd201345348f8c8cff0154243884702e61c74231867f1dd2013474a467f80aa121c42381730e3a039c0d781b11d2a3ae45fd80891f923d34795865d0cfd3a569f58f451c2703ac7534bfb8ce649d238ec0e71db20034a5b4173908e121c02a80e702e6003403c89291e6505ce0b98847090e) (ReplayFast.packedGroup 6 0x1152051c5c50162028a934c7bf029e414292fc49b2111494e0e98075274904de2038137016a06ea928c9432736282a927d4e9039d49361ed82aea3e3010404951af867a0f9a8d6d58304e946ae18d87d306f546a636f8d9ca2cf01bc0bc5147802205e2872c4970d653fa6137826700e2534a7f2c07124a13f8602183529fa708cc1bd4fc98fa6242277bc6071c4924ae05a82ae87173bdc1c588371b091e9649587a49e33185c21e8f189f8b0c741a74fc18f625902376c40b1f311bae381885e8c571bb431586ea9f730f4c7a04fb38dc6378a7d7c7b504360d4a34ac0c70e421a526edc5231bb53eae9e481469f4f08641a94f9f87aa0ada7ccc70108b53e5621e86171e8906760ce81d29f231eac70d4f8d8a3a3e2623584ec9f071b0c3c34f778d861e027b7c20b1db93dae2dc95569ecf04c4ad14f618ffa09dc1f34f55881249e4b0993b30b72175c401879b1c36590c1e98f5486cb0d9416448cf905a37ea0b0c161119d3b663708271051d02ee05d8ed89ebb2da40678b8e9eb31b0c187821304cd3d569d2804b29c93d460d7831d27750dae16383c506d53c2e0698f0a843f087c09a83529e9b4a9491e835f261d3d26133807104dd3d16b098f41a74a02647584f37a56e4af440092b89e67185c9d54f2fa74a3cae04f8eb09e4704ac09b80289e3b05bc0e944d989b23ac278cd28500ee46aa78bc2f305fa344a742c6372b39375e7358cbd1d0a375a787c9090fa63aaa1f0c3db079a0f847694f0d87b60f341a74f0b81a200a2784c1d3279605e2422c84500793bf6116837a9def360c1c58b4e951b2a3454786529ddb1b8465e4ee984260d4a76ec31d00513b662fd81c29dab04ac0144dd79bae23046634ecda7263b340e04ed3a7ae47c41f3441b8836105c61d4ec388323b0a766c04901813b1e0e0939300925392761c41719c93ade18f83e69cb339641aa4eb59a0a033c6344eb183a64e9403a80d89d5b013423f4eab8c2e10f448481d3274a1f4403a93c29d4f007c0bc4ea38f2a194a750c5030a713a7629c94f525b53a6e17e82f919953a564848125018d209e30b843d104d3a162f186e1100917de3968652827317dc09c4e498dca3922740c277287939de20680bb056939ce06493a49cdf1ca418287808277102409d4e6b8dbe583a72ec6531caa08e41bd4e5987b60ada72ac7cd0fae194a724c0ad0525391618d924c9c7b10249c94e398e461c9c3294e35884e582224ac49f092938c63428e6e9c5b127caca4e298cce526a38bc49b0e2d1236007848c852b19dc14a4e25884e567a496c3051259388e30093c69407196450144b98cca12e265dc3f71975387e2029626964b17e4b2944bd897a2c9270dc4092715384e20793a686db04541b648cb80c6232a6e4c1852ad528b61808a2c9417108c505485f8816217a698c06b24d10d1e03e834699f3178cae84ca1880a585201ec03d1b9132261fd95f2827717dc09d4c5580a2459a45bc463116d249e034892697f710bca2848f9835623e2470c1ad11c119fe20181be867f19d433f4111867e04425cec4052c511336266957e96ef01fca144a6980a646b249cc43128c624e44114a5d885e595a516c43b0e5a08bc9f04a1f838259940604139a726070404c8138943708b4a7e4a0b8c0e3fa2503c7cd0fae1bc24f7c60f086e208a14ac4770bf60a52496c22f0e4e4f82494c729018d0d969cd881b102e16c41b281ca92371844313455f8866157a484c617087a208a440c163086a0de242fc7b11015211e202842f2c4d20fe9d296028fb70f6c1e5821305611e3e03b94d28e171c2c22d477d88761ca4410471d8f9e564234ac43d0c2e031c41187252b211a2e21e95408d0f0d6c163467f80960ab411046338476074a2e9c0310cba4f32088c1110f25172602e950e8a1f01bc087819502f1139e0d781b10cfd133e36684c98d3a1cba25ec4a309523e2225cc337042112560359594890f09441a84475a9ce08a2126c35f0455055e27f870c81c30eec13340558cce11d201ac055006a01cc25f84cf1d0902e604981a304cd015601a84630172039c0d580551c52038424b84b7097a12c471c8e3d1c621d8432d81571dd200ac024804b1c36388c38e8e490ce2093448695d70d62391434086cd293a1e3c726424da7f621eca3b84b309be3c3a0abc4b11c6212f471e8e29096e38e43b084971c4a1a14287950b1c2e242c03c873502ae1a747399409057615e411480671c3d055e03c8b7681c327bc05c805501ce327c714803501c238f43198929001a279464480ef1c2d038602a846301c23ba441f87da81c30034a1340358172039c0d680e102ae00d402a8c9f164a580a01ac15701c2039c267824d006a00dc64f8487035e06c452e8a5f0051121e72e8fa709363e3201ac24d02ae03840368487006a3e9c0798eaa806b03840ab824d00da06b401a8ead093e580a01ac0e102ae0934243807100de015c26780e7035606c401a805501e6327c05e80bf107e3e3414084df0112196c23a403588be039c24d849f1f1a3cac77b8673291a327c10195170ab639dc44380351da5121e1eb807107c201b416f81ad1e923d34750849f19f2033c62a424d899e12520abc1570172039c71e84cf0992055c7d580b91c7a3d4407080e71f82093403684e701e61a1a126c1ad006e327c25c960281c3)) (q (ReplayFast.packedGroup 6 0x20a41968365171e3444462d25111890cb63708d870fea2ebc67280a90bd609c4196832a91031ecc217961b073e058c1ae965b08b20f2c20188812d8e01dc06c8247001e007c0d2859b02891ece3d994f29a9f30ac0f08afe96a32d440f08c7e95df30740f08aee961f30ec0f08b0e8f6710bc6fb87b31ce6326c6a68d4f12420fec17d840322ca49d4183839d19aa0d9468f4e738752581a490caff03da2e7a3d9d6a70f650d9638d87f50dc209c41b2888f124257d407e87668f671eccb6483b71bee2b6c17d96cd0dc20fdc41487f508b20c1cb65871b065609c41c483651566250c46247b3ad9a37dc56d86e1105210bc1ce931b08b25b2c175842704e20cac18b8955113639ca195c8290f660cac98c4adb95b607b45be56cd96a207b45fb56cb971e07b457756c9975e07b45874f1d8c2a3c721e2c04103490cb60d383c5065a06d205dc40d01750566211815897cf04745f356c791020b44b2d56c5880a10acb134fef880a3fbab61c2c5252d5b061f58338ad7f0374b3e92eaad7b5a3c69f4fb39dda3ecc66656bb816e06f250dc32114355726b328f0a8407080cae48226ad730aa418a56b587e24aaab36d66d1a95033613880cc8f971f2cb5a56b7ab1247c2b5ac7d50de15ace2bd87dea9171a84a4556b18a7e11ac2a444d98b8a1362b57c27107e620f28b2c40322c939de3828e76ad5b1e7c63856ab89a25712b54c3f7100d598eb3181992c59286e1d28a1aacf3104405991fb0052578635d8087046a09aaa09c3890671205e007801f0285186630c85d48ecb58b4b328142813757bcb2084110fee06ac217927527d258b422b839d02220c1c186809a819b1c6c77b881705920b2c3b38765019a14a4af043178dc20fec9cf83170b562012195d3e70d9a59e218bc27107f61fcc9fb883d06563b62163c87110ea20f444f831728260b1ab53c403085e55ee1db84549bc73bb46f18ccd0dc63832776d57b0dbe3bb2abdd57b19951c2e207870a8d5b103c356567f845a0e8c4404f179e2e59fc67856a5842e0acab51c19b03a55a8626b8124ad3f085c13355d1aba23612b4ec2af0d9a19d4386569b8042006c06a47938f265a6600f801901b15a5e45d87c0ad2b135c2ea569387120da2b48c401061a54a2b47c3871aed5a36191837aad170c04116843327c115062a08798ad130d8c91e56878c9e009c1935511803e004405f415d9b0a33e46bf41598c0e5442003c15d000e05625f3c12117cd5a161c38d84ad070fdc7355681811a09bab3fcf1705ee36e27f7c5f51fdd59f6682871b1bed59ee02080beacf318dc39853db885e4f6ab3bc30d085e59d2a64c14f299159d62008456ace71c044045671874a0deab37c46108ca560459256438bf2590ab36c3871b0556ee13395bb04d9598e1d29663143559ae06382d724e5598eb1d83cb0fae47eab29c4052bf1590e38396298f5a20228fdc5f908b6203437a870723f5589e1ce8452a3eb1a5c32947af8f5e2022196c331065a47d414643c587e60f12b07c31328012f4636c86e308b62f42739c71b1c4a0b2c2ff8e729b0f361c67284231a2d578eaf1855eac1330ac1c38c3aabe70c4ca6555e387b6286aaedcca9070e32baaebc389071a357aae8cd5f106e360a435c1ad0ff210f430b9273018e0b9c0e9925302f204541f3886785b2027a1e2c86710d6072c44a83c4ab770114b1843c5878a0cac14654c988461efca648a0aa6370c1c22c4d4f9a9620a46a747b390521c6c98d47a98f661ea42fb52b5a56e1d4495a55af8a764acaad4c30b085a114aad3c06d01b1568e0108013017d567e216830b280156762168e1e890f121c1aa45f78e5617da8a3d589228e0302accc65d042156561f68292ab23003409f558d86a2013c1a7468985ca1a241705589802e003406055818046005405e47b988161ee42fa88109bc337dc2948dca90bb13b442e88c09baf375c6f054f5a9ea37daabfce4b1002390aabdc6e51bc13c4613c80b31e2155de06081c2aad7096c1a94e9b9d3632bc17d8db8aabb1b84a23416d82da578aaabc53b25a95506338870ea5731ae495c55398cea1c3aa96c22f05c554463df881c9cbb0c6c3da87ab1cb9543e3fe957aa9e31904387416982da05a40144eb78ff63adaa76c04900960d4aa73c40b20b5534eb3c8210a95710f47a054a9801a036236ad4a916fa02ac65e409f813e1b527d5c5fd035657bc7d586cd018d52a605494f09dab02b437185e12515123609d8409035617ec93c88f9091a3b5471e549b8dc21c6c7f1548f83564f242fd8a6ea90310d41bd547d80fa05e2a23c3fb05265464403543f823658b2a1bc79b100e178c3db8d0ca85702b43728290a853386c1e9961aa83b099c1378071282122fe177889784e2322204dc09b07cd16d6021813e89df0a4cade88970b6a22fc277541b8bd202ac945541384460dea9f8c6c104d50d96213889906c93e9e09a8fa6a7a709c414653c3884e1c6c1654c8987f63224a8c8e489b0f107c2138d86a7770d6c0e5456b82a615aa9d9c6c30f111a1e4388875107a227c34353ad8ce219ac3bf53a7999a02a45fb538b834a16440be4f4981620aa47a48028a5731a8c3f8528b8a460bdc213871b25154a96036807105bd059e0b395e29f571fdc48480c70c2e1a6c7d552858c8a192c3975281802a009c09f5275885e) (q (ReplayFast.packedGroup 6 0xb1c678432d9b7207cc5fa432b8826536a165c797064d0a3619c80cd0862586c1468d4b193635341958b9f05f61b841fd80c70c2e49cc0548719275603241da8d1f08b20c1c66a82c784e2107cb10428d819a10c419c82c71c1a2fdc66693a705f6076c63f8909018e185c93987bd0e324eac0e980c91b0a05241468d152cd64b9a146c31907ea069c138841f05960f1c44d889d0b5221a49fb88ab036a0a341988368858f330c19c836f076a1164183888104e22c3c066843108aa0f2c17583f70fe60b9c1e08f5d17de2da43048425058e0cb418c81532d5e21c40e442c7884a1f4c163837d029207221e0c1db18d10dbe19c836f0dc20ed422c830705d60334218961b1212031c30b92730f7a1c649d581d3019205241e0869b08510f0637083f70fe62e3c5d78271083e0c641e082cb0b56226c44e93f7273e22ac76c880706660da2214c61707ee17ac0548eb10e66560c7a0800f0c72445411090ed06660cc4b0096a88783107c599436f876a116418382eb07ee1fcc0668bf52912344c0d380c70c2e49cc138871927560324aee8d828673203ca6396cd15b60ce406684310c2e074c0a49273019239cc490836f2d9659aca65436f85f60fec3f980c70e3224243de82711f925b2418c841f078e0b2c0d3889d156622acb49433997ea07b45a742918ff20dbc1b983e705b21a2a04fc7f906de0dcc1f3809f0d1503366fd80cd0672223c148870b1c2637dc17e88311d390a46066888f27d2029440e962d023657bc36c96410f364994b32833903ce0a4474d8df71062224c2148c0913a6275461583c10daa5822214d265082206ac3fb843927ae595c53c8cc30b620fb42144893862a20c4b5f488f928a0ce240ed4eb06710d761fa835c8dab10ccaf796410ce2598c11694e50e2209ec36682e88b6358b409395c92cb50d762f288f0867336a4148c8f926fe0a42164c0d9039d0a4606688f92b3a23e41dc8291019a101447c835d0daa4994af786d927d2029404d8d8708b20bac462962d023659043cd85b106720b2469f43398e3658b4093966524ca5904b1895ef0ce24fa44fd89f9181259e406794e50e2232f43668523067116c606686d52c820a4447c92652bde4fa404d962d024e5994b18867114262844b3c8cff29ca1c4429186cd2cfa3ad419cc53923050b261f983190fea1c6c13895f51666223c44985b127362264453881d05920d8419c48c59952339468f8c3b0e3609c41f996228dab033447c829112465674587840515962bbc1ae832d08461fd4440871b05ee09c4599832b0756586c1e98acb15de23143d8880d069e168c2fc821b2c0614f436a80c30e2214a43669132966709c418c83f3078e038cade4b0f834e06a45b448c59596116c42f86d501860cac73f88c495df1b645e886e308b6076c62e4acb96fa076c6044923819a211c47cc0cd05220edc20287f508b211541758415085e10ac2168aef298e2c3cb2095ef1c2658b49f4879b0db2536408d80a511f21ec46a748f984e20c641f995bd2bea06a44498acb114e504a148c0cd080a1fd4148835d1b06108c1dc840506ba360c22c845505d610bc216948918fa344caf78e1327d249940d486d9199602946a58271118b0fcc18c95bc852353545a781ed01362fd2066c0cd07760a42066c0cd1bf105762d19602819b05746fb80cd11f2248c462494583e62f72491c2fd03e636f41808e9d272a2f7247cc15d019a36f406e967d118a07cc5ee939529ea14e49bb48c5819a36a20aec0cd02ba230e6d487b383ce31a2305c5fb025e5aea1b2c36503e6079c5b44365977a076c626415d819a3a6c1488dbd06ca10e4b2b815d1b5207cc1f88bdd1aee37bc2148a0b27ba3d52214c41d1aee37bcb5e83e99186282a0aec365019a0a44b2d93ab01a216e46d481f317ba29e4b3f83cb1d9a082c0ae4365819a3a6c6de83152d7d0c5e3708eed2bb649e464d4291819a53720aec3cb064223e478540cd819a0574148967707722d42148c15d019a3fb46fb8291073a361c1b29395077220a457783170e360bdc29185e70dbe4a2c955876701c60efc9d443658772531a18bcc5d03c22cca148d677019905769af80cd8f660ee41f487b31bee033463f81db17ee100c1ae84551b0a10b468a871b019e4e742c88e04819b116417583e90f6637dc41480cd1812076c214860b16fa100c33f8455198e10b4647871b019e38944aa8959273e227c67c82cb19360efc93c92ab1bad03361f487b31bee03340ae8291085a586c22a8c2b08060c5a148c6e107f620a422c82eb118a100c33f845507a6248c1b28cd50262584ca14834d014a50dc10682909247347c6728d7f24f23b546b848c587f620a44408365065b2ebc0ed8c3a82bb03346fb83fb1052116417583e90f660c1c6c3832d0cfe05741b28d0d19f2250c9cd8a0b0b2234420aecc3b19ca05740678944865b0fec414832d06ca2202066c3e90f6610ac1ae961b08060334195cc2b062f076c5cf4291aa320a42066c7b306ba100c1ac8df70dc220a422c82eb07d20c1c440842706560c5c4aa889b12460332440cc1d03b62e3a1f4c7b3077237e42178455080622043d9961b14ba37dc41483e91a3e352464d88c5173d0fa66fb882908b20bac217845508060fa444087b314ba0c1ca798c8f19923bdc4aa939f19f2581e2cd8cc6a9e7) (ReplayFast.packedGroup 6 0x1ea62d1853a8eaf17ec180843b1e4e0b443ab85c510491e5e7d994f50a721c4c9ba44378f9e1f2421d87f91f8210da16cc08d06ea36a40f382d88eaf168c30593b5077614ec3cb875704d51e5e53482210cea142a3abc0872b8a52cc0de45b1887606ac3fc84112c821eb43d393d707ce5a1c2fb43178a76378418b4437835610442fe96410f5a4f5c8fd8ed30596044400f80112aed0ce60bd82c7011a3ad421b808d15820eec18a809f272a16c40468375158216442d183392c0614f4294930f230e4decacb96888b6310dc046837515820eec18a809f272a384cae885b10d8e0924b01853d0a52036c18bd185062e45ca2d8c315013e384cae88437011a0dd456083bb281a4e5420687f10b460a54b01853d0a5216c48c2917722e645fc1b084a922d2091c80d45b1811a036a21bc08d1d6a03343e8808d06ea2b041dd8315013e4e543f385a3086e580c29e83390a52461c3c795971e9910de18a809f1c2602341ba8ac1077650349ca85a32c0614f4294843701b645cc8bf84490ea236c46ce918108d61b34386867322ed10de06d96030a7a14a48c1874522fd0dd66dc81e718f90a4614883e686b737848c343399abe079c61d431786c245a216cc83718fd05ee046809f019a1f7421b87d328960e940bd82d905a658ecb3891ab022a082c1e58323062e06649c9432d93aa079c52743178e5a1cac0ba9393003a003426281430d821ea43f842d9811a0334a258f270fa605ec1d282c7013e0c5475a840d1c2607049ca82a906b653d429c9187230211246dc91a91b750b1e04f80cd0533100c218957a851b58c4092c7eb04d50236066843d0c2e074c939809f06e602348b280c7121206ac3fc828d1e2e3a6c39582d9081a4e549eb83e70522045409b87db024a18f4386428d819a1fe404f8617018e1c641b9808d22ca16c4939828d24aa10f40e981ab06ea0cb414c808d06ea0eec95e80cd013e185c063837322ca49cc1469255087a074c48481ab05220b1c20683390d8e1b049f3879725d259b418b96851a990dd60468299019a1fe404f8617018e1c641b991650b620a343ab83751d5521a61d88fae86eb10f430b81d305ce494c0bc810f004a24243e480c70ff217dc74e86c10bf64b8c0de83751e111d5e6dc81f9169d0a6606687f9013e185c063871906e602348b285b124e60a3492a843d03a606ac14c8757065b584c204832d01324f5c0b0475785320eec04f808d22ca03341b9828d2ba2185c063927324aa10f40e9890903560a44163840d06721b1c36087e127ce1d5c3cb966d106e0e1c6a64797819a031c04f837327ce02348b28db91b76364c18b85292aad1d5e066809f06e6023479b92b71c1a1d5cad742c7a4e610f430b80c70ff20f9c16c8f2e8533033421e82e70ff2027c30b828d03a6494c0d58179022a0a6420683e704e63cba14cc0cd087a185c0e982e7051a494c0bc8025013e02348b2837328be24243e487f9018e1c642d8927324aa21ac20482990f2e1cac2fb86c103f236e43f482c68f2f3aac066438b842a24aa1bac4fb09ee4ba43a992da86e710f40d587f908224f5c7d542c784ce54e495a42998716517a046c37305d603340638719087a185c04f87f906ea4eac16381d32cd6384c78c840d053216c40464709816a04bc0dd45b1a91e2a445478a4f0b625ad2046d66b087a185c0e99273018e24240468797052116c65488a8f106e293a1bac0cd087a185c04f87f906ea494c0e982990b5710f47e482e702f10a6620681ab022a043c14c81ba86eb0dcc16380cc85230dd4148438babae0e2c6954373819a027c201927507520cae484840324ea10f430b81d306e6494c93980c703561fe414883e710ce0a640dd82e72869027e19585ab0bd616c41b2880f019a185c9d580c724e6495421e8909013e0eec3e4870904ca09b410b86c70bee14ec6f08f41103b51e480680fb20c90cae2d58365019a59ac04f832b0f2f2424063869b0c2e10f49299273080e084c8d6432b8b560d94066880f077616c421e861703a6057c9d580c724e6495448481ad013e1fe4195829105320234150870904d61b1c3f0853b1bc202243cb8333226a03d484e4797a22203d48374709819a16ac1b2880f0dab185c21e96a28d174c243a893068bd726d40f98a4c811b0eec21e81ad0ff24f5c7b083e7024a1c7414b808d27e116c64db81f3149d16ae04f9691019916a600794a8885310c4b3a43c7801e003406b40d5803e006406a43c1a7923a8c2ea436f898a008c06a43698e121eb4405435b9d6a14e4a7a9172824b3c2c092409f819a027c1b282c724e6031c40786172756495421e81d31212203c3f38339877609b42d1808d28750cae5cf81f31a550b1eb358314851b3f24066409f851a0334218809f1c3e531a04fc0cd08620a3420287f9035a24240638617194249cc0e9809f10ce0f9c7398291822a0b2a04fc291013d0a361468339019a1fe41b281ad1212031c30b843d24e64eac0e9815f10ce0cac1d7835b06d20b1c5fb81f31b750da665781f316f90d6e1b2843d0c2e074c0af93ab018e49cc92a966b065a0d6c0f989b7136a3c2a1adca4f149a3c2a196c3af0432023413242c7865a1b841fd87f3019a0d94063927324aa032438c8e9b062a0b1c5de8b8f175e3b0c41b82711eca4af494b835b078d0b1e0f980a91abe)))) (q (q (ReplayFast.packedGroup 6 0x371465c90f3093643c26e2d12d0936448a65cccb92232112c6e28661221e218c86f8dd9a876375e02282668cc301b40d1809304ae003c87380d9050e0aec259866105fd371634286572a9132e6342865709365524342806d1a620aec06c800f012650ec0d190dd24d64432430d129093618cc88f447585ba14cc941853101860dc4111876f08ea03bc861849b2182011c2c9847888eb14c406185330e7611d432e8d93197221848644d9390c243e223ac5310a661cec23a90f9219243b465c848f0cb6447a23ac73b0cae11d487990c31973018c65c44758cae14cc39d80ef217a432c03584750896580c5fd82ef195532e615e847485bb14cc941853101860dc4111876f0e760b6c12082dd1b2632e407790ba99731a0c061865d0d62242ca3f8cb9050e432403295ea9b27090489490e710c30a1c65c42dd90c2126c16e486181de430a16ec861008e0b72430c0710126165423c82dd81de4302111c7730ede1ddc2988533200e441c32b92832202088c877807105ba126c87f8633808e024c2ca847885bb1ddc29985310ee61dbc8838657044643bc16d869f00e2188cb01823b107d0b6e038925505b6036c922886084474a0c88082230d0a364c6e286232b8a433cb0181c51bae436c3198d830302043416e8435087a50142b285690aea44226ebd43b033600440dc4dc580de01b43194d93a50644047338e69093643fc24780470c46189405c8479002e153c78985d486e314c406187730ede1ddc299873b06e2040488290ef220e364c25184a9220243fc34e927f2a4e160c00684789b27399c7348dc522021a7493f9527002e3c4c6c94dc591a238c26c9c62505990dc629880c30eee14ccaa88371020244021b8c5330a621ddc3b980c31b26128c0808dc50d3e188cb0180e906e242fa6e2d10b094643f422c84490326168458a4d9382024412319c62303a2580a1dac7770a62030c80387730a661cec30880ef20020ed46c9826f04d20dc692a807706e218ca1dac0c3201e401c07790012ba6402c34190170896123c804849b2a16242c39a947f076a401492a82db047e491422c8b1503da24821dac611044634c48fc86c504da0aec17783590aca32ac2178d4d076a36f61ce8eb09b7704fcb0d81449b7320ccaef4db1875a56a26cec65b0936544a6cdc4030375364e349869f04d1211619a884488eb1a1423a4d878626115a6c2c4010622115a6c1c1d32c0535fe20585f120b5357e21e961a9a9f10c44114d4d8c2210bc0e94d4b8066197caf6493d80da024a362c691294500e627480390d8a24f26a4c8291b5d34ae044930b1a3f0cdc8da4d1383ea2daa688c5270a423712686d2752c053336044937906664c3a664c0192b21331e1ff8a1108a932de202880a995f10bc78e4c9b8632532263fc30d08021b42626c4390c2e49cc0e9815f1e1530ae2028f9897ef10ec4104bf58d2e549a5f7c6f528792f4667c879f2bcd2a3e54784a909464afa210c3b11eb10da62078368839310840e44bbd875e3e9a2a0c40324e912e601d84b8864b0c942a04baf806202220dcc06b0371025603a8094973f1aeca32486580d621925c7c07d2c312e262118cd896fb2df44cc81f112c92df60ef81e512c12bbe2bc8aee96e30f241be4b699866282c6294b518b4616442494b4f8c0618143008c7a966715641a84b0f887e0f9a577c07d09252b6e00b800d01792b2e35286528fbb14243ee427d84fa1b5a547d2c3093a4b2a083c10708f1284e83390610936418a508c3d307920d3a4fcc01f002203024eac113027d26d62fe8810928b14842938bc49257176c2ec8d9a924753b4a72492192422dd41798b7092430be41778b8891f3123c23b89350cee0d4a478c5fd27d2026450f48c58cd619bc1a748a78cb62b5a451c66d2b6d22765e180ab1b452076215842d11451d5e2ef85db0bb22f32083c0530ead03f640e947901fa041c803489b88123dbc1a8834f040a3c8a44cc5fb0a15224e102942291231a8caf286329103081444042018c6e0802447c5dd0bbe176c5ea4881840e0992435c67308ed1f763398eac8fb713a465b43ef87de0fb41f88b808f5f1fe418d915c8f2f07d45d24757880e01340288e5887b70f6c1e683548d17190c2a1431d863a04a408c46098a422ed22d8c40903564f5c76e83e689df17742ed85d91bb110de30d8ac0873b005c753437584e213ba0e4c60902a607221b7d5f5112238921adc5f50f5d0ce60d6829103ad0cb6b2095e92bdd0cae1959164862f38949ee8e6a858f4f74402408d811a0b1c6d482fd1bed0b66201962685a710c4739428d880658520bdc39d07520c9a066d69b06de194a04fc653002a0882046c0cd013e05ec146808d15820eec2d182d30a7637846d4844925650b4e29d8de125b50b3e33a8220851b100ca94417b811a027c06682c702f60ce421d830115820dd41dd82d91042208c16782d305ae1cac2dc85c5276a16c41968d770f2e182c14686c704c214ec6f0831701d24282146c3bb0fe2168caa0828d0a76553c285432d811a2b041dd95d1065a1b1c130853b1bc20c5c0748da9089241ba196c08d06ea2b043f885a32a8214ec6f094730d150b66046832d15820eec1ba80cd0602027c21b82d90fce1e5c93c875706b6038c66180f11b52079c63f96090dc24c3c88b850326310d6e2d1853b06b5) (q (ReplayFast.packedGroup 6 0x1941bc808f2a2e1a140b28ef11d321174782836123f2089c77a82bf097e574c780445d8ff2221477a806b1a621b14aa982bb0aca15d478041658d0a1ff43fc806724d6552c11495531ef63dfc15d845c811f0904032820328fe3bac04784b31e5201a4a52408f80ca171c1ec84bf1b050196120825304ae080c430808f121a4fec032867d0d0a059425940658482094c12b820310c21cd43fd87f900ca1614a8b82292b960aec1ac850f111a243e350857f0fbd2236a3f87352aa6572c1ac822905761fec3fc888d0fbe1a6c8748fb4911b1ff43fc856509122232287c359040651fc12b850f1d4a22c47b886c50aca066c04a450f84061cd4a3f825704a60f442e383d90b7e1f1c75d88b108a23eec22286c50aca143cacb8ee32726163c0488bb31e8206cc747458fa8fe1b142b280948b0b0194120820328fe22c4a528f2888e315e4238416587be0f641208257110a0dec23187fd0ff608141da86531e4a19e479d803d1d8a15e4287406582ca514c0b2824104a6095c10188610e6a1ff43fc806500d6163c2c282bf111b11747da458580d62c1c1e883d9044e0d6422884450b0a063c768857b0a1d163e1f187fb07b21fe415d82e1044e1a6c17fc3592d6501961208257160e0594000825304062184047890f292e24349fd87fd07c60f643fc8f2900ca3a7c2c782bb05c21a6c1da8f251d1a137c222888d05fe03ec14095351cc9163e79480651d3e036c2e383d91e8203ec732458599da024457341658482094c12b820310c2023c48894310e6a01144588b070b0a0aec0b2806b044e0d847dd41659e7a2c1c1ef83d906f60f442288445195605940c78ec50a1e163ca1d41658ff205922c2cb0707be0f641bd83d10ff211442228cb91e7a32ac2c2816582ca024459187bf0b1e2c6a0b2d6031b2e2c543df81651b211616037817f031e3b14287940f0126171c1ec85bf0b0a3d049e0946c9957355c1c9818f19563b1265cc06b1f760d846ab8393031e3b44655c58f0a1d2c1e7b8806b1e41231e34e873890c31cd478f8f4310c63bbc4308f6306c247e47a588b1897e54ba430d47f110a43a47a5420384a6090412d890b04063d4c78f868528ba3d7c359865b2a9e3d1a319c7471e961a747ad42039216095c129824104b60f641ef808f1eea3cc41018fad00d618cc3de893706c21f1c1bd8efb1116066c46a86c50aca143c76b8f7507a20f642288445031e2c1a319c25b0482094c12b890b011e3cc41018fad0d2201ac02282051fb618cc114888b11aa1b142b288c70d360ed47c988611161231e79892671fad22c63fe87fb07b21fe41ef87df0ca60d641bc80271eea231c45883d107b21f8c0cd84531fbe3f64223803d147a0e3c76b85971e29218612d824104ae242c0478f931e62231c1018fad0d2201ac31982291116235436285651fb601143fd83d90ff20f7c31b867904361f7c7ec8379007a01bc76b8195021e050c2cb80928c67096c7ed82411e621ff43fc82bb057e3f5c22ec69b0e710ed63fe87fb040a118433d86528407096c10188851fb5080e12d824104a6095c1da8f9308ba118c7988f750ffa1fec1ec87f907be08143de868f06c20dec25a86530caa19d433c8fd51fb21e341018fd70c661cde15d87388c673cc41b0868f00e6089c44488bb2ae21f12101c2bf0d96080a25acf3106c20f8c1ec869d05c23f5c15f84bf19b50ed62318f311eea1ff41f185d10ff60f942e383d90b7e0f7c102867b096a522c3298fdb06f61a741b082e11fae0afc66d408f808a1ff43fd8205076a118c319867b0ca619f434e927d0d6a513c3b08fe3011e3f2a319c4630ffa1fec10286330ca619f434e9531289e3e6a319c6750cf211d43428f351e761d54a4a4475a4fa51747f343b5876a11d425986331f16542c330c75f1f7d18ce6ce86b50ebe3e92259c6830d0a3ca223ac0450ffa1fec10284610cf6194c33e869b08ea49f479a86b5098e1d84796447588ea01ac2598f7f2a9e280c7be44b3a4fa5174265954f08f63f9c7fc84ff28061d847e64475a8ba553c7db43b5876a513c7da43b58d06513c93e8fe31b3a3e6c26391491f950dc67d68f93093a38fa16ec65b0cb23e7216dc5730a5a55b2111c69111961cdc2594155880a203205cc5310eee1dcc06182230172431c06180ef220902e63b982230a62030c2998371201e4a0c89387770ede0b6c87b806b0d2214cc298806d0c664474882913b227e112c16e9603038a055465580b904ae11620aac06d2b8a435c14382ef21d608a40228257111250ec889951f02aa438216ed105227e112c03682dd050e43ac0228257012611642ca8da508d6366216ed105227e112c87b806b0d2202e412b8459195902e687b806d21d602e400792610965088e1b8853101861dcc3b787770a66088c16e901720220ed407790012ba6402c24d9009091e1894142900320262024143844b100232cc1db826e876b14ccb0182dd06e20ed216ec53101860dc411187730ede1ddc299873b25060b7423a806d0c662184330912921f2447c32d8cb88cc3030c43086570cc244b465c90fa8cc3195c061886100da18ccae28d9319721a14358911921a62444225951b2862198422c910f1766063c0918394997301b434186b11216498c0078cb89b2701b40618d9321c6011465cc5a101252186036863310c2) (ReplayFast.packedGroup 6 0x1f1c4459537044a125c25184b509923e6c2b9850f0ab23b7c6e48ff289931ff43fc84c8896b1ef42e385cd0b023e2c2b985450ab6156439b420384aa019471f8e271c421a14101862b08ba391c34e8e37126e15a425a462baa961cd448580670d0a0194a0186af092e196c32c8e331c9615642b9445d8ffa1fdc39d873d1c860ae615295388407552c39a890b0d0a01943fe87fb0ff208141da8e330cb636743578e370e76118c32986751c861cf43978e468007023c12a83df07b20de403287fb0ff2000c10181651c9d080e3fd87f904063cf40b2c6a102c9080e02e82030cfa1a847ed8f0510c6062c44587352a6e242c1128fa108ba125c2b9855b0ab21f12112c4a92859080e02e84630ffa1fec3fc8205076a194c32a8203044a05941268f04844b1fec3fc822484071fec3fc8203044b05947ed42038ff61fe42548fa102cb15dc3ef4003811e09541ef83d906f201943fd87f9044a0ed4001820302ca0dc43ef84b30aca0ae416ac4a309523e2a15cc065096a38da001c2b905aa000c71f8e27108238ca001c2d5000618aa16ac7fb0ff23bec7828ef51de612cc3ef856509120b546ce400386be062c001891f10c63eb2001c7fb0ff22224445951f2a6e000c042856500661f7c7d0462b9e623bac7948f250316196cae7422580ca0ae404782550cfa08947988e271dd63ca479e84a30d363ce43159537122651743f18f3a8c57062c25180f5010a3994019802f05463c947628a171e76196471695a11e59089633e80650572023c12a82250d363f6c7278f051f76128c431818b11161cd4a9b890b08bb03d4042945d1d1e00bc7fc82a3142e3b8a112c0650572023c12a83df07b20de4353822506be388477d8ef50946155c22e45858322156c76044b5892e019471f8e21093651c47198e1d0ab615ca112c67d2b961cd448588892862221c48b863704aa01943fe87f70b0a117411282bb06020c2438784b50cc238fc7238e430b13195c2c444b58cfa019425a8e3f2ab2390a25ac6370cfa062c9ec84b50721161631b80651f5a3bd471b8fb503160e441948585288a3efa2c2ce37092e52442548fa91f16014c534878b08f61f8c1408fb109be3efc7db873d100218aa112c67d2b961cd4485888b2a6e2224a18863704aa019422e82250e760c3c2c286611c7e367424f86af1c6638ec32b80530f16390a330c0650316128c1c88371065229a22c2c0650d6a38fc0c58391010a12d6194802b044111767108efb1e02128ca228f06844b089424b9542844b171c1ec845d044a391c7eb84a31b0508963fc87f7096a36346c58d6d044a1d1441b8e3f03160e4a25ac3d107b21fdc38d8d891ad6089441684551ac111763fc87f719b6339c6748ceb105208967ef84a31ca5023e032826d0d76023a04bcfa5093a394a047c20507be0f641bc806504da19bc3f387fd0ff60f442e385cd076a194c23185810fd61b1c229808f02ca080c1128f711e96025c7df4225844a12747798f6d1f3a15a44a342259c5e38841b085691461080e7278fbb093a3e820b2ce271e521274792410d9e423bc47b889371efd023e2e385cd08c616041ef83d906f21fe45178a6114ce1efc7bf8f3d06be3c12032c24104a6095c032808f02ca043424b8885096a0ed42b9954f0ab6080c7b88f290f3a3bd2101c885096a156caa7849f044a0f441ef83510d3612cc1ec83790faa166c229820312161cd422e8f431e423dec583955288bb117478f8eeb1d8a3cec79f8185066a111c57a445d80d6247c77795531e01080e101845d0d5d12d625984b509363bcc7928f6d1e8e218c39a890b0fc63e9416e875f0d5d12d6259866084071fec3fc87df0d36080c357410d82ca023c032849704ae094c12084b5096604342c286619ee23d2c7948ef51f16218c32d873512161984357458589361612086c5c70b9a160402283d107be19ec2b9847b2a9e15142ad8351044202ec0868f7f1e7a3c143e2cee31b923fe2086c3d107be0d4425983d906f21cdc7908ef11ee23b2c7be83670ad204344328d1d023a2eb239bc4b30e6e3bac7948ec51e760d8c2b483351a391cde1b087371e063b0477a8659066a1e3449791f88e6f218c44488bb0e6e15a43cecfb71b923b4239bc3610fee51c46c08d1d0f8a1e7477045859de63c947b68f4710c60d7c0c4959a8a1f19ec62a44b580e60594032849704ae094c02285c707b2024c0e983d900e60f4422885bf092e57149c983650b1a551a1b2d65106c911767ad87451ed105960b28064844b195c32c82dd1f9a131c7f342038ebe1d247fb408f80ca023c0b2c497008a50ea047c25b04823cc40478fad04a6095c7ba8efb123e0d7c44494311ea63dd422281890725023e129825b1ea609047988065092e095c458808f057e0af47eb95d31d65023e7988f751df60d7c1ef83d906f2125c1f181652ba60b8404741659e623dd477d835f07be0f641bc83e305be023e7a98f7507a20f64228844519b1019612b82530482096c1ec83df04061cd40328f751e623d4c0478efb02ca3eb444284bf1fb60dec25a8aee82cb019412d82030e6a095c7ba82411e62094c7a9808f1df651fc3fc806b0d2234c48fc86c52aa6232c15d83590a1e15942ba8fd6811f1ff43fc806724d60d7caa9867d044a1cdc7eb4065840651fc39a825704a609041ec83df10c2))) (q (ReplayFast.packedGroup 6 0x12d63f18fba895f3cf4771805d0322089223ec7fd0ba20f942e385bf1f423e2c231948a87230e4423e84a300be19ec04787fb0fee12bc2878f3b0ab215cc3dd84c306963cb479f84b51d89143e1da867d099352eca2e44af88fa0e441da80650d5209b40478003095e1a6c2bd87e3076a19f41e883df0992121c534830f054a0a8c2ab85850c5605fc0c8850f01f2396a315c4a329591616016802f1cb5155e7f995ab1dbd143e251848b0a1e5174485809501ea395a287cfcd1dc23f9c26181910e7a2caa264c4a3076a19f433d8053021e06642ad847f0ae6130c2648fcb1f9a122c32c8eaf00ea06e2264c4a30d6e242ca2e8ff30e8e03e47188e8b0a123f9a257c39108fa128c02f8481076a19f403286a904da023c35384af09923fe4468945c899319ec3fd87f70ab215cc3dd84c306963f3c7ff8ee3096b1d7401781912a761ad2257c4a300be1fe43e194030cae196439d82b901ba3f9c1808a69142e0ca476d8191271d11f61c880650d5209b40478e2700d611f42ac8573092e130c3f18e3b1c9e394c3ae940288fb01ac1da867b00a601941e883df1c96196423e857308f615142ad8e1d090e0cd4534830f054602ec70a84af1c9e1f1c3c6892e895f1a6c723845d03662e8223ec06b092e130c3e18e3b1c9e125434d8e4687230ed433d846100ca1aa4136808f0ffa17441f285c707b216fc1ef82050722389c71b948b0d3a0dec7278e4706c2117403283d107be143c2588e1d0ae615647258487066a29a41878d2087230ed403286a904da1fdc1c8847d1f620a9415c82010ef614247d480f91ce911f61c8808f00ca1aa413685c70cf6081423085bf0ffa17441f2948b07a20f7c28784b10ae615642438a69054a3cd423e800a8723000c25a8657011e0194354826d07220ed433e8f29095e3eec264890d122e0ed434d8fb50d961f8c7db8fbf10021b9c26f8e9689930ed433e8657095e3eec34d85891f6912beaa4958a87230ed439d82b907223ca47d8805d0cae1cf47da869b1f761f0c24b85730ab61564768893f1f6d0e461da867b08c21ff42e883e50b8e16fc102948b0d3a0e447fa873d00150e461da869d07223f8c79c865700ba1f0c24b85730a1e156476f893f1fe50e46234873d0e8e0e447e384af0ae6143c2ac847d9db624fc7f3408f8006023c7b6847d1ee212d603e85790962508223ec08f1eda0ed423e86bb1ee911f60478f6d076a01947178f2100ba1aa4251826d08fa19f43fc873b05723de439e87531ef63dccaac890b0e6a5704114408f9e4201940478f71096a09b47ba865b00ca38bc24e869100ba53bc39d82b91ef21d447c344b580ca38bc0478f71093a3c8410282550cde3d0c25a8693099112d67a18f210ffa1fec32984b50993499c7bd44b58d8604363fc9284811f000c0328e2f020624cc7b9400380ca1fec1ec87f907be0de40478255000638bc7908f751de21a140868f7f096a13247b695310aae05947b845578d0a017448589130e6a51fca9b91f90912053c11244c980ca38bc12a8f75096a01743fe85d107ca171c2df820508c219eca458f710aae0ed434d8f7b0b8e081423085bf0ffa17441f2867b29163dc402980651c5e09547ba84b509921f8c7be44c98d0a196424a86b11ee61cf43c58f78896b12a42518f6d1ee21a841da410d80ca000c7178f2100ba3bc404782551eea0f441ef954b11161cd4a9b890b021a12d424b84a909463db47b8850f14d22ccc2b944b594063df450b8ecb005e5692101c4a90d650436047825500063dd47908ef12a961cd4485868500ca38bc18782a51ef204342518f71099216247bd410d8cae3c84778954b0e6a242c3de8685021a1ac4264873d1ef500ae01686571141000e047825500ca000c101802b1e623bec02e868f2b16062c44595370b0a3e4c0198085092e0dc49c783290c5612d4b1882211fb218dcadf89468c5700340278ed7128251c22c2c2551e62062c25a8a6906524e3a25ac2550546027e07a8e7c8057023c001820307be0f641bc802b013e0ae425a8eeb1e6a0d8c0c586570e7a1984588849709523c942cd8572896b027c15c868104060174ac5888b0e6a54dc48585891dfe062c9c78329096a08947cb44b5857229a415180f51d05027e34082030e760c3c04f86b50d5e125c25584a9094618b432b839106c2562c44488bb0f8220547d2857314d20ca49c7818b0b090e467968f251e52390479a409f921624444898735286254dcac58eeb00b60d8c0c58391044a0ca45348f248057000c340808f04061ef412a83df07b20de4315802b061e027c7758f3900b6062c3bb87711e5a3cd425586570d621fc44898a172a6e3b140178084813f00ac315868100ba562ca018735092e12ac25484a312161abc32a809f06524e3c0c58f010eee3be204fc7fd0ff6081425a8a69013e1a747cd402b8c560ae439b86571dfe00ac79a47378d021abc48587350cc2562c39b8f388cc3198402e87c28cc33bac1b1818b1ad6168c588462b8d021cec15c862b1e6a3bac79c86570e6e1acc485947f124e198239bc4a30cc31324794462b8e760ae4340805d0f8e1cd4485802b1e023bfcaac84a309923bd215cc7fd0fee0ae2015c05d0f8e1cd4485888b2a6e1a040c5938f065218ac3e1808501ea556432a802b04420a941518e828c57062c9c7832900ba) (q (ReplayFast.packedGroup 6 0x18e02e80590002094404f8497095612a425183b100c63d1c0298f4e80c7545caa9806300a63e2c0478f9a80a7014c53440639f963ea4ae98eae80a7014c1f183d100c5027e000825100b2027c080810c84531ff43fc88c6821b1a1402e8f470066196c0868f5f0d66196c486891327f654dcac3803d044a1514764817f009e0d0c0a1810f030e3bba086c65b0ff61fdc1a286790f761514af693ed2b85027e0008251013e04340818f4e821b568407a8e68813f0174aa9809f021a04147e5410d813e01641da80010d3603dc114810d012a280c15182a5067e452473c42a5a2923f1a151c67b0ffa1fdc1a282131fce3a2c2848714821b0164000868500ba572ca8b809f076a1a6c08685c9057608a4aa580f706b21fe4485947f0d8a159406e83b10002096412882b9054a0a8c72b42b98546397a152c25100ca171c1ec95971e8203f2151c33f0f1108a60828fce821b0ed434e81051f51027e02c805d2aa603dc04f85c90576000412883e307a21fe406e876f2b420ad41d88a68813f568474340958eaa38c2047c7fd07c60f643fc869d2ba60b7c39c4063ab421e2c15a405980ca000412882591c7e000e0808f52800301941ec83df0006023c000805900c609b4798809506f6027c7d6810d096215cc2ac87f0821b118c04a8fdb06c21ff42e887fb0b7e1fe41028f93021a0c3c10b82a505460c043298fd50a2639f434e84e919ba3f5c6ba871b1ae5043603e8fdb0ff61fdc1148ed7127e04347ec8011043208743dd859b0b0e05e2114c10f0af20664a3e410d832224fc9c78fd9065258c204fc08f0002018c79880590006019413680951fb6562c445953700ba120404f8f9306e200ccada409f80c6000402c8003011e01941368f31012a12043fc83b50d4e027c086830101b904367ed8a690652064c9c7409f9fb60c3c53487f10652285c9c781911dad02563fe87f7021a08a47c980951faa0a9415c87150a121dec73e80f91f8502561148f9307a21fdc1ef8095092e15cc2cd85590ab63f6476b84871fbe064419a8801160502561148f93076a1a6c7eb85c7021a08142df87fd0ba20f94230948b1f5a1f5402e83d107be122c75987e31fb2027c76b8487005e064419a8a69010a0c3c7ef8851012a1cfc2d18d36813f122c7598075021e3ae404c809e84531f8c032846905c204343fe85d10b7e1fdc1148fd5054a0ae438a83090ef63f0c28680ed284a3aca170c497116a0dc2114cfd90cc604341e883d90fee0f7c11482e106a206647ef8e73032611244008b2085c31b647ec84690ba216fc2e68221009e012c76b85631cfa144c19a854709d234e2114c03300ba0a8c73e84e9290a233442b95b4821b017403287fb0ff218dc33a8679043a19ec10d8fd51fb23e4c1148fad06e21a4408682ff2b9508a67c98fd900ba1fec3fc88b50afe125c3ef8359021a572c31788451dae043c2d191f6821b00cc443888b27f654dc01e8d4b010a3b5c2a2817f2961018e35d82050cde00ac12a8059011e1ff43fd83d90fee1fe41ef83b50ca6018c79487e706f63eec1b08a3514721b0c51988291f7d018e1ec87f70ff20f7c031849d0fce0dec08686c30d8e298c5328a67145e20a41b08f3e821b3cf47b183e307b21b0c363810d05c23fd415f8a0880c7018c3f38fa080c73c941ec87f70ff20f7c3de836106f628d451c86c3146620a47d240598002023c03282051c7e19bc35d87fd0ff6194c02c87e71c9d016671383d907be1ef41b0837b0ff228e43fb8a350d8628cc4148e5280571ff43fd846323e90006047800300ca1aa413683910056389c71986850cb6496471b80590002018c70c82292b861abc24b845d2ba6391a114c685121a4fec2bc807d00ca502434e8e4708ba08a44998e3a8453019474894771c2a137c02582a329c9016603292591c6e1a143fd87f900b2242c39a87c72b96393c1ac890e80b3019492c8e3700fa196c342857900b2393c3e186af092e1174a688e4680b3439445a402b87220194354826d011e000c015805f0e2e128c02f86831e4a01647d0822908fa1ad2114c4a300be1a0c3fc890b0e6a51fc11495cb09120aec1ac85650aea3e6c2458ea900ea53a407a8e7080b3562ca4984ae80570e4403286a904da023c001820500563c947c5805d00b2562c39a890b095e12ac4998f8e895f1a14a01847daab21cec15c8f9680b33e2c3fd87f91f4211f42bf86a1116a19543ef8497298900ae04780030cb612a40158059095e4fec48686b32b8612cca298f3c895f000c047802b00b212a432d95870a8a12bca9b89130d66570c3178f3b096a211476244af8006023c01580590952143c25785571e7600f476245578952196c3fd87f900ba08ac11283590322243c768450f8cb612a4ac385450006023c0158059096a01740c98224896b043c02787fd0ba20f942e385bf040a3ca479e8463116a522c2d1821b02850166254865b07b20f7c3de868106f61acc486890b27f61cd4ac58f291e7601f401e8ec50af2559a015c4a90cb600cc3fe87fb0fee19e425a86810d662434485891327f61cd4a9b9587290a562c2a284df0f760864109834b0e2a3b1479a819100560214732805929ca3a7a25ac6790952196c3fe85d10ff60f942e385bf0fee081425a84630ca6522c33e86b3121a244c9fd95372b0e12bc2a2834b0f75) (ReplayFast.packedGroup 6 0x1fec102867d076a00f402f8fad1faa118c031c6750ca5017e0008243047a002433e83b5007a1a040828005000208f43fe85d107ca171c2df82051e963d8c7ab84630cea522a01ec03d0eb61d4c7a9403d807a01760828f46807b18a401984e3290a4fec48686b5005f04147a94009800a000411f823d048601943fe85d10ff616fc1028e3f1c5e38ac71b84630d4a01fc1da86531c66195433a8679042e086c7218e4b0eaa1ad4486891727f652d40048e4713ca38ec28584e308da00bc373957f1ca500be1e883d90fee18c401787a316a2115c59b838d1b4100be3cf86dd192d00267158e3f1c861d5471985d10b7e1fdc38c95551c761e0c28584e31a7a379c3cf846c800b0174000824300ca00bc71f8683047a38ac02f8e330cb6001446a89130d621d7c7294005800208fc11e83d107b2114410287fb0ffa00140328001047a08fc01782431c7e017402f8e33007a38840318e4f0cb601a400486531b3a2444a188e2b1c5e1fdc3fc844514aa292c51e8a590b3a165c2d185670f7e293c5248975071e17744158094801338cc6ce891128621a0c7158e2f07a20f643fb87f904661a7c7238451088a57aca41800927de159c2f08daf102a1efc6b18393071e02560c78bd080d3159424240638af6018a01ec05d0002090c032802f1c7e01a4af540058002090c032802f1c7e017c719865b00ba1a0c11e8e2b047e38bc22f87fb07a20f643fb87f90c6e19d433c821d0436390c72584750eaa24349fd803d1c3a02542448565000a38844938e4f0fbe114c729822d088e55fc15287811b7d00169fd803d1c3a52d40318199021e393c0a1878d0a8a1e8423695ed0db6001448340958d0601a40048e210a8a0664a58405f80ba00041218065005e38fc341823d1c5608fc71783d107b21fe433d83b5012a08cc3518e4f0d6a242ca3f948308a211146ad87bf1b5d014e000823f047a0f441ef84c300a50176000824300ca00bc71f8481047e08f41e883df092e126ca488e331c76014e2b985590ab60d44029402f805e000411e8243000500be000823d0ffa1fec34184a3005e118433d949d00b21ff43fb95590d6a1cec02e805f289e3f2c0ab8fe280bf1ff43fb8f5702ae3d3a02ec7610e8e3d6a02cc4a30d06017ca5d402f8946000411f823d00b200bc7a18f6d1efa017410c82131b3a00cc48693fb1d1a137c07b80eb1cda5394752402f80be1c5c017405d8cf21fec3fb87bb0a8a36749f6809e805f01647ce802f02fe06440c58ecf1de61574441402f80b23e74000823d1e8e128c341805f00ba235c46a88571226021407a927d005e39c47cb8ecf06960cfa02ec0591f3a000411e8f4709461a0c02f805d1de603dc738810d122654dc042802f1d9e0d2c053410d8ffa1fdc93e86b51f2e1cec08640638ff61fe435183770fbd017649387e31f410166251868300be1322000c0650002094402c805d1e3e389c0318f25036e3ca411387e91e79089e3f68f3b0952196c0198a03279a2434485817f27f651fc04f803d124e15147628eeb009e24720dbc4a90fda3cec3f48f3d140624349fd809f0a8a06dc25b81051e5906de2e383d9007a3b1402783430342050c0878d8280c7019402e8e270002094478f867b020a3cb426181b701ee399202ec05900020944032805d0762089c1518e3300c652440298e3a80c70174032805900c6242c39a800104a238ac1138e3700d6554c7238d3105760a9434d8e4f2a9638841dd95170b1e3862151c05d00ca00041288e2b00b2018c48587352a2e38641138e3700d6554c7238d3105760a9434d8e4f2a96388403a83bb121a4fec32d849b0372043c3f68e1d0546392a152c7fd0ff21ce2113c2a500ba019400082511c560164031890b0e6a545c70c807907620edc342822706b224349fd82590fda1fa47258e531c9e1d7caa58e210af250d470e803d1c66112c1da84b1091e29a40298d950d3a4972152c05d00ca00041288e2b00b2018c48587352a2e386403c84972ba6391caa980671c4215e4a1042a3893600f2113c22723f20aec15f8e370452391a04ac7fd0fee1cec3b087551c76055c721406380ba01940318e330cf600041288e2b00b21a143fe87f7012a556435a8e430e761d8438684ff1c75025602e806500c638cc00082511c5601643428497012a1abc32c87ed1c9502563b087551c7632fc721406380ca0004128805d1c560164342865b1b3a1acc3578e37092e1d240478e4680bb00043f68059012a0b7402c80630e6a242c9b9805c821b0ab4a9c409580b2017425180630e6a242c00082510fda0254aea8f5e812b000402c80630e6a242c02e84a30fda03dc04a805900020944a8986b50cb21d8415180531f99027e32d84a92b0d0176031873512160164342800104a21fb402e83b5021a027c1d88052821b195c32c8f5f1f6e3f9c07b84b1193e3a2a04fc09f09561ac43b08632813f3d3c7d4869d013e3f2a02ec0010fda018c39a890b110e4fec02c825105ba043402e84ab09523e3a02ec6850d6201747a387611f1d017634286b10e7601743fc80331d1a148c7a78fa9277a02547e584cf1f8d043600087ed00c61cd4485888727f6016434282510ffa1fdc0868497096e3d2c7c580f7012a00cc7468e751f62137c33a8203855a1c52086c2dd04060b747a38f8b011e3e6c04fc7490d5d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16662cc831314891666a658a448a13008c284458f8bba176c53945878bbe176c4d745859f82009c7f787648a13185c284457f8e0657ba2bac7012bdd05162fe84112bde3e640a24567881e1c0c4054563845a15661d28266891317e424441458e06287a09ec027002a05142cd813c8aaf1c0cb0e45558fd61fb483845458822070a1c7c3ff071d143e21e965689db236c27645099252133e21e8eb083bb0fdc9e88cf8836f018c0ee81b688cf4cd42749138871f0c6c1cb835083bb17b40ee422586360e5c215837883bb133c2338960836f018c2318027002a118409f81b723aa47240ee8225099e18948ef8499071e13962ce9602871f0e3c0118fed085e3ac2267c50903da2622112c961044a17c4233c1fb136d08964b084cf004e005409f89bd0f3e268c2038467044a26dc1d484e488cf11848e4846323aa18942ce91df093226b21d4c42f2c0907760db89b1004e005409f802307520774112850f131225a40fb8975085e15144c885f908ce25f22a2c79f1ce625ba287c1f103de293c217850f0bf22a443cf8e731451143e4fd8015004629bc233c0c5015e43620eec4612392118c8ea8015004618942f791df018a126486c859d03b90ea623091c90c9618f44c281f1150a18942f885ef23be1c5453684e323d106de325863d002a008c23383a9036606dc2a3898513ee07c454285f10bde1c545448a6d018a15520dbc3a9036600542308023224603142f781b70a1307c44c043a98c9618f423089b312c226742a3818f02424be44d183a9135207f44db85f10bde26f438a89af0dca4d0a233c01508c2008c267854708ce06cc08f9123017e07d42f7898889cb07f44d444cf936607b44c24467804e005409f89b312c204844d183b11dd107764d68a5b015e27b20dbca85023e2622031c1b72792018c0d581ad044a164c2308fa3035606b40138015027e3b942a389d1136607644c2406388c206dc9e48fa308c63ef41e781ab07ae06b426781dd033e06847288455093a018c2cf960283bb11847d183cf03560f740d6846706a23b942b183ab0a8e26cc52481dd13a1133e0db93c908c23e8c0d581ad08ce133c77285630a8e26cc4e881df0b422a12267c4611f46118c7de81ab07ae009c00a819f033205147288599093a360a0dbc46308c20f7c1ec83d100023efc26784e5036e067c0cc80970b46360a0dbc0011e3611847d284671dce158c0db44e586aa06841a744cf88c23e9400083d107be009c00a84cf0a8a151c77384e50285133e0008f1b0ff2133c2cb85870a12142c4bc8a6714c228941998f8719360e94517450b88c63efc230801d002a024c04b450980020f441ef84e4899f00041e883df099e289c272c3b1069d133e0008f1b004e0054194833702863b9a264c46508ce3fec7fe85d4896b192c31e846508c2142c28682a90e1d12ce3de84af8c0636e2245d4550c41122623284612c79121e0f989be84a317c43fb846508ce0942242c1e103f22722240c96503ce25d223ed2e7148911d600e8015296e00da236c9bd03e6295222fc0e301d2404222ed01f01ea43221f2d3eb193a22cc70b43b5835617cc0534393a72a1c3a1c8c9b1071f29140f78980869720b45324345868a26a40f6809112e90d1641b81f3137909460d68250868729642328467139a079c2ea861113c10cd62998a5e85ff007401180d71502005401180bf05d21b7c4e581db135d0ba68a280e323210b861708a710dca27f2170c6df0dc227c216ec01d002a024a16ac42f2b650ae61af88d2854b31fca0842a38892112c9574223850e088a128c6110ba908fe21c9656847b29042358a48845316e49c942279cf626c2112cb7d1455087620095c684375a5c44442178c96191431e864f042e2a3454888291525085e10b882f10562a5210bca99106a2a6a101c5f9101906de2a38337144d05962f989b082af17bcb3041558952497a086c3ff1b61040621c81d2814f1fe430793c8813f18dc3208710810b016c018818b0109025620195f6811f2a3c509406987f61b842ee880480cb139407f406399162c2202fc5f102a9017616b822880131ff43fc869d001100beaa8802e80a71fb422a403d85aa38dc24d8e3280671b2c39e86e8805f1ff43fc869d011e00263bb872e800b0ba41628cde80071fec3fc81648003000400184972aa2000c00280010486019471b8fad095612a47d480531f15000e0018005000208f47a581010011000e019802f0012000411f823d0486081435280630cea017c001803d02023d0c777805b03161ad4a618224807b00f402e8f56807b1cec3fe87f90079017e08089151e9d01763fe87f90e761cf43978f5a807b1d543a4872f1fc500ce0198009000208f40808f46806700bc0028001040a19ec03180531f5100be0048005000208f4102802f0cf20252017c009000208f41218205007a017c03486a500c60ed432a802f0ea61ac448693fb00660172034c009000a000411e8068806700cc8b0405f80120014000823d040a017c33d809580c601a60828f4a80bf0024000823d00be19d40828f5680bf017c01e8009000a000411e87fd0fee08140318f4b1f6e3e2c3b0945d00663a444868e7527f651dc26f82031f61018e3fe87fb08c62b2a02fc0050002090c3fe87fb040a3eb47ea84630d4a018a01ec009000a000411e82430ffa) (ReplayFast.packedGroup 6 0x17c3f684590552285c00e805f0fda57fc2158645282204940cf85848913192c31e842d1fda57fc38787ed00bd10a620195f9173a04f453e80d709e22a0c00e802301b22fec2148023003a036406b8a81141e273c41480cf23250cd619a84298e36283a19ac0d7270e20a4540413d835604f49e4862301ae0c4c2c7878682af118436e413d8a2a005401183d90b8e361431385310181035e325864501ae04f453c8157076a1d7409e8a7902ae17cc0d584c92792122406b86270a6610a419a44c98912260409e8a790c22121223ac6112c0510a606b8463003a00542308773012600f211ec43503a5018e03184c882af035c11e813d14f214c40ab870508c211942f795810a1908f611e842901ae04f453c86250c461ddc23a93c907b20f4422b442981ae08f432586450b0e0c447f684290e71161e2c380d7047a192c31e87150626035c3c487750b1f1fbc22c458781ae04f453c823d0c9619145ce84050ee257dca948738847b08f452244458b0e112422292da8b0f4c3c22592b2891304f42d08a78868b167453c423d827a29e40fc81f30b42258209ec1ff068a04f424485870e6e52fc0118015017e118452089a90156446c2d1859b0479161e06b85c906164b9c2b0c1fb130114267e08764847b08f451e44e594d6146452f4489868a11f62908a6a88474c1c977849b25f50e2623184610a324b4c960849b259104f606b85091506180c09e834501ae1dbc21184890a2e188438c88fb2736139209ec13d07fe0e22211c58f2bde161a1c4c0d70a12192c32295f70e7104f606b8777027a11f406b86e9068a108c2c784890a2e1c641c444238912035c3b785170e3257bc1ad84230c06107440d81f712b626cc46f9466884714240fb89be827b122406b8517068a142438c813d03fa25f44ca85db0713180c20e848b103504f624480d70eee145c1a285090e3204f42c7838912ea2654301848b1036108c2b08970871307c41c489a30cea28821c4c3450c360e242cb85348ceb035c2848782871304f424480d70eee18f401380150c9e1eec0a18389136629248b281e513a10e2609091ed0f3e29544de91650ce904f624480d70eee1dbcaf7835b027a1b2c4b089b3134626a409096c5196e26943f68389237d1b2e06b85090c96191439c81f12ca625d2244c0d70a12122452288331505172606b85090c96191439c448981ae1ddca65434581ae14241a284890ede1ddc2e494cb0d951726af785c88913035c2848489068a57cc36547838c9619143aec0950e710d161a2873781ae142432586450e7202540ff8a44868b035c2e4834482f7421c0bd9094868b07d44de85dd01ae14244df8603068a1d7439b86d90e0a26741fd894d10091d7606b877703f625840ff92e713511cde06b846102a2560435881fb12c207fc3ae89a8868b11942308517068a226439b475d862210049ed473783ea26c21a2c34501ae145c244873710562a0239bc0d70dd314245414345868a035c38286d90a2e12242848a8315021ba44aa939f0bba20141fd89f48dd31c64b0b89ce868b07d406b87710a2e122428489b122ca0d14365c6cb153620e452c46cb906620ac52a43458a2e035c24486d90e0a07d44d8877122ca1b2c54085dd068a2012365c0d703ea26c43b891650a12250c9cd8a830e32180c272c81b083a29121a2c3f107f627aa06bc0d7250a009c00e86cb0c1e0d1421e873703a50d1628b962f068a055c1da85a10c521ba427289ae8dd3145c0ab86e909ca272a374c51702ae07644be84e58a361392314c9b913b207644c643458c9618f436c870d0bde12d401a80a681af4a1406b86e90c520ed41a246e9a50a10f430b8027003a074c39b862882f7126c85540d78dd205ec94280d70fca1b2a06bc64b0c7a1c3cac087f908ca11842cc8a790c1e1d7406b93c90a260b8407340d78c9618f43879581003a008c2f7862505c244c406b80e323011d76013801d1a9a1cde2d085aa85c30b8454a89ff0dc629ca374c6e925091c5e0f489dc82f74a140bd86e9876a18a2337d6410aba58b21a2c5a1044d06de0f6897482f726c494286290e2e1ba4325863d0cde1c3494286450e66008c00a80bf02f610ec53e801d0c9e183c05386250bda1cdca9180fd218a1eec06b81d32876066c1a281b726f11cdeb3581db03e6272238bc6e90c961914399830108e91b2e314928482f709cc21d87f90c9618f4013864f08020c0c23a82b507ce1c340bd86ca8cdf4a1433785f10c5119be942871714f2183c33747178b324a12374c64b0c8a1ccc94281f514f217bc05383cf139a0c0ca9446e7950e26e44c69281023e435236ec62b06e35924b22403d807a0dc236dc6030c0a2782365c40508a51b160f489e08d6f192c31e846508c2560428681510bf21c3a35ac52b0a4229c2358c1f503d2266233cc40308a118a653c8599804e00742cc86790c2e10f431446a1874a58ea33cc5990ceb07a40fd89648cdf1fe49e483d7079e208c3f1880c8cc710c4b0f466193b2077c4dc46338a56149c53146318a563442315c46308c218aa2ccc5990c5a10f430b85a30a12186c29d846308c2074c0cd8a7d14be14ac315c62b2c9a126c317c4a320f918b63f389088b3307a44e745098a121662315c46308c24c740aa93488c5316ac0e945998b3207ac4e745c98e1659ba2cfc43d05cd)) (q (ReplayFast.packedGroup 6 0x3c1c0cac04300de0654049424d848e3cfa115c0011e3619743fd87f9110a3efc03584951fee1a6c115824d06b25acc78342278fce3ffa0dbcfa51fe2000478d83e30ba20f442df8e93056e144c14587da824b044c9e580d787924e4a057c015056a0ac404c9418814f465c8158181208100de00a84e7006d00f6008952a804f10d40b183992865005600a8a7903fe0bfa00ec8e711b900562d080af01ae00742318027002a11844e68251044e18943118125014e4f241ef83d1000216742c98345007a1fac3f7834f02864e4c0db8487105a11b20dbc01d139a089c312862327920f4400a802704a2035c053859308c60494230859d068a00f43f583df00021fbc1a78143272606dc4d44227803a0d2c113897503c22722113c01d0696089c2f980d705920ed41a18251105a0e4a1a5c2c9003a273430893c90be60e22128c01d004e005412882272c5a19bc6bf8142868b0074533834b1479035e2b08a79071217cc0d5801d01ae25d424286112792167400e850b1479035e2b08a79071217cc0d5801d03f2120430893c901ae142c4bc40d78ac20d12053c0d7014e0f5c412439393ba078c4c843918c1e207a1c4c01d07210bfe00e8a44859316fc2e38626833b067493a40c58c2e518a00ec01d0189008e17b8427268100760118401003a014e18693da803b007402986b114f100760298a790b32008c9ca80d7003a0bfc1c4805314f21b6c16486b503d21b144e589c513b220bc17b84270e36249436c86df0e2e17f4b0e4389804610049ed830d00450a26215828886db0e5ca2042a58c06389200ec02308024f940118645003a0a9219ad1712d864baa17fc42d06064f82170c40127c90b762178d848593008c18894ca85130e5ca194165860e19e20abc313076e57c209ec36d07cd008e01180c4824b007400a84d10125008e011805325ce0c4c3d440f78bba25340344023818a168c01140c580a602be2b08a788047297c05795f30046014c53c864b0c7a119423086b70c6617ec20188990d9218aa057c0232be6007435b95c522c500e620186d08047014c53c803909ca0edc23080af02ae4cb4231934b024a00e400a8023027a093c124909925aa127407b9131018a100c228842f2c0504f6057815708c24cb40b280890cce035c9b8846326960494951806b027a098496a82bf2aa6221c43d9533226254d41718a0e827b11840578157265a118c9a5803902790596057815708c64d2c230932d024a00e412d813da132127409e4157824a192c31e86c30e210496325863d02ae04943884157815e00e4231846126964cb49b3849b027b296c4f6801500460304a8340af8072014c53c80d7003a005401186d9027a05943bf81570c5602bc18380c128764fa4358842f059102be09e80af0db2035c144875529ad0a2609e803901ae1b640b2877f02ae02bc0298a790c7a0054230802314e227f41c482dd0512022411087b9150e11ac060911a82cb04f409282e0827b1b6406b81650f0a1b6409e41658db20c4c09ec2e10fd632da057c039015e0496189813c815f035c9b48461265602bc96981250c56055e4f68a5b0dc6298a092c46126560054011825301120e4c4f884e9066902be17086d90c7a00543a18a7114c627f42358287150e02243dc82208073192c31e8463002a1184011849702ae57cc38886c709aa02bc044824104a6030409282ff02ca4cac897803925a50bfe06b913325ae0a2417f41658cae005401180c108c61cf453889fd015a44948818ad721e9049606b846308c24d2c9b8932d26ce4a8c45392d4815f1b1c325863d2be61c440ab80d7002a008c0b295ef024a03141f2937126ce44c43a28a7113fa02bc4dc43e582ca192c31e95f30e2258742fa8015004657bc0628157024a1b1c0298a7907ca1d444fe828b0cc2211c37343e581ae4da41c9873f13f90e4e00a802305160cd6060912e85ff035c230932f002a008c4f884e9018244ca16ec2870eaa27f20b2d5f302ae014c0b24125802a118401195ef26ea0314233812522710596325863d0e22059453c42178dc638d20b2c2e126ea166410b40398cbe00e20abc05308fa29e209ec0d70f0d049614589f080a7014c00e80230b4205941db8459060e03645fd813c80c7127c255907a80a7018c02f87ed00a6018c5ce812508b2192c31e95fd061a1adc388405380c6017c20287f70c464f241eb805280c7018c0ab8623024a008c00a8531017e14cc00e85a105ba0cd44d682ff07ca4f2219ac13d03da06b44bc82ff2791055e092891b1362273c2d081d9130104f60f681db12c9018e013801d0b42162c0ab862300c606b46a693c902f20f44901406382ae188c03185a10b3a0b742c5813d024a035c2788027003a05d4b01862905fe4f2475f89951052264217fc46308c20f641e8803d0fde11520abc0630b42167416e812501ae13c4325863d0c4e1844b0181570fde116418684b5060e1c3c1708629066a2a0a0abc46308c218ac31487630a36023c25a8a6a80c716842ce82dd00c60bfc313815708e90bfe2d0812500c6189c30886290c9618f43f78459061a12d438782fe80c7164c2ce863d0c9e188c16e80630fd61fb43dd839307fe34321c9c46308c200f49e484bd1fb904f60928027002a16842c9813e824b192c31e8403272604f4214812507261c32092c4890a2a) (q (ReplayFast.packedGroup 6 0x14fc01fc5e317a100ce02384788063014412840098126010c0e140059bea340c38d8df08007015400187e9000a3efc0048e530946000478d865d00b2544a004cfff00060024019824b006100ce12e8002806300147df8f3f00d601bc00181a30d06000478d865d0ffa0f8c1e88f6900624ef47fb80331f4a01947e891f11d260abc0db80ff039a1dbc26f8879013e05ca019c06f0346000478d865d2a9e3ff450181b9121a043c43d805d1dcd00c60028fbf09363e94017c047287500267ff80051f7e000c0008f1b07c60f442e383d907be173478385810ad2002479f8383126e0d9c24d849f1f4a3f4412e84c71ed20ac47f88287194d00261258002800b000c00287ef1fbd00160028fff0006000478d865d0d02015c0048ee700ba21ec486802f1fa212ac729825d0d5e1d847b4402f800600fc0048ee700ba21ec486887d123200147ff802f1fee00cc28080311d2500ce34080011e3619743fe87f70d5e162439d8d351fe100c60008f1b0cba137c27f8ff1051600ca004c0011e36197401f85d10b7e31542ad86370ce624d47f884df00623a4c288828b041e0d5c43e8ebd123200cc0728ff700123da2018c03f0ab624d462a863700ae14047e884ab0061015e2e383d900ae360a02ec0011e3612e43f68ffc80af00fc0028fff0006000478d8aef0c6e1fb462a8ffd1dce280ca1784b8807f01fc01f805712663c1a02bc5c707b205246c1405580fa3f7a01fc0571ca63f4401f81051ed100fe7e880571ca6021474980571ca601fc0008f1b1f4a199c01f80051ffe000c122825f1e7e3f7c347805509be03b482a8ebd0e8e01747fb4055800a3ffc00182451e7e1a3c12f8fdf00fe3e943fb805509c63fc4154820115de0e04783405580023c6c333803f0fee01546e3905505021cec37087131fe1021607c8fd080af01fc00181a300ae02147ef406580023c6c2e383d90ec20194749940b107d0216039800300023c6c94191f104ba3fdc74989531ed101fe7d2800300fa3f7c2548e5300e6068c8f88e9304ba03ec7b4407d8fde000a02bc263000500c62488e52800b1fa4001cf87010e394c02b807d1fbe001400180011e36197401884a32a26243443d807e800b000478d807d1fbe197402b80051f0e021c7298fff0d020214aa88fbf0946174ca89817f031606444858f071dce51fc087834113cd021603e8001010e09aa03ec227002a3e1c0008f1b010e394c01887fd07be17343f58ffd294e21e439a958b1e7e081c5cf405780ae01f47df8b770d4a0f641ef8aef1a8d01f600a8057040e021c7c380011e361ff41f187fb07a20f7c03e8fdf0d32194c335866d0cd223141248ffd012e3fc47b482b106660a1c64a407f868a084203ec0011e36021c7298f870326174a02bc3591f0e000478d80871ca600c41ec83df1e7e0dec1bc88b5010900167c380011e36021c729803107b20f7c002835900ae01fc79f837900fa02167df91f9110e21eca538ffd0fc20d14acc8fde80ff08c4002405787b20f7c1bd807b06f900167c380871ca61ff43fd85c70b9a001403f807b1f7e3c1c0c580571ffe16041b185691ad208d404b84a3098a19b47ef405780fe3efc72980011e361ff43fd86a3098a1b042e98fde800b00147ff80570007000c7df40579e7e1a440028fff1f0e000478d80871ca600c43fd87f90fc63ff4a5388790e6a34c49358f0700ea15ec75e87df058a1a6c7fb40059e7e015c7c380011e36021c72980310f8e221c445887b11aa529c7fe800500fa3efc11590e8800b3e1c0008f1b010e394c0188f3f00ae1f1c443887b294e3ff4445953706c20f8c1ec8f07010a08ac7df80791d7a03ac0768f691fa200240028ff6845755a404b40879f0e0f8c2e383d907be17340438f69045601b4038807300de3af416f8f3f1f7e3c1c1bc82bd06be09347ff85810ad2338a115cf8707b20f7c11582ff056a1f9c127837a85ff000478d83330fd63ff215ac22b00023e1c1e883df0fd60d3c00a87e71ffe1ff41ef85cd049e2e7c31a8f3e845700540008f1b1f0e021c7b487fb07a21fe41ef8fdf05fe22147df8683068a0d0c3f182b51c520d3c7e88fa50ec2127c11580471a6e288c79f92b90f121f7c3e5946e868b000478d83330fc63ff21a1c0151fbe0bfc4428fbf0d06000478d8f87010e3da41e883df0fc60ad4714834f1fa23e943b0849f008e34dc5118789140e51ba17fcfdf00023c6c7c3808707a20f6422983df1ffe1fc4aa78fa505fe0d0c1be83451c523efc3528aee868b066c0008f1b06520cc477380430aba52c21a1d54f1f4a000478d8f6907c61fec1e887f7068a3b9c021819f0aba0d0c19487bb028619c40878ff105623c1c143836319460e34569434380020d0c78d434580023c6c19883439c5255447df42ff8002021c13342b580023c6c32e82b510f624343578d9d0eaa3e942638ff0856b000478d94752b8a3b9a126c0010fce3fa2043c08704c23f7c1238f3f049a3e1c0008f1b07b20f7cae28ee728ea21e439a88631e0e066ca1d8011008e3e9424d8fbf110a15e41bd8178810f09847ef82471e7e09347c380011e360f441ef8019001a021c039806f1f7e3c1c24d891f1f4a221cab4887b069e51d477382518ab6050a126c24d04a209847ef42519f0e000478d865d0d0a1acc486890b10f61cd4a3a88631dce) (ReplayFast.packedGroup 6 0xba40fa845e819b055c103840108060ffc183863f0c9a1c3c0098021017a191c32880cd041620d4012808c84171204174420782ae1934323863f040e11f4183820b09d24f5c398830d0e1e12d44e189df2936270225ac5c70969082e0ab864d0c7e082c073830d0e1d082e0d6820b08fb081c22a81e90c8a0232105c30d08f9081e328863f0c9a10bc323842d019a10c4267820702ae0c34387820b13be270c4e0871b0dc24e1a105ca0d019e464c8c8871b0dc22802103c1570c9a191c31f8651041608144148835011a191422a8415085610c4217842d146e277c27380cd0352033c012834f0f361edc54585e3061a1fcc326863f040e1c3c50083fb0dc209c4403917522d64eec4a14645875a0092153c40902620a9cb09463d8c2218d629886268c671014115462b8bf22042314c7870d9a1e222fbc0d301a200a40b48a1a8beb375c13642298452074a1c0c19b070117ae31b847a8bcb1f34191837c8ba71794091854c8ba30034a1045c98dca21722e0c09d09ee3c4a2d9c30527a916c620889b48b3311ecadb84fd89fa13cc2a785d48b2f004400681788b1f20cc4158b208b13048c02a42278736089a0b2c42d02c90ea61ff83a882ab12940aa42a5905e0a92122c01104890db6215836c836f0f540db425f89f6097a2c3c6f91d0112ee25d928280d320d40344585883e1a1a0e6c0b5039916069298f0886d7107c1b5457b873a451a113c433044d041e43581068ac30fec72442d988560b620dbc3e3036d1516191879880cb0194a3142e788620b9a285c2731ced1136175844d23260af495644e98412082c3fc843107cd139e50c8a1510522872267c64d0c8e10c4a6044c989ce13220abc4cf02ad139e528852b087210f427344cf899e07fc53b4467870e0c64b60415782ae290a1a5c5eb03fe593a0abd5f3099e055c2748467011a10b421884150bfa07a44ef89c313ae180c38d882f0a560bdc1a5892489d3055c267890302ae07d40f4899689cf295c5028a5109cb180c01144e3888207e4244899312d6260c2f0928b1315134e2a1885289a3153c8af44cf9afe00920abc1ad0fee055a264c4c9138e07fc4e944c983d2079c52644c59056282a25ec2b70ef60aba1aac3550fda0d3225cc7e90fc60d4a25ac0211d6111b6307963888cb532c24884650776134c36181ff01191196a65849103f207fc4c34283835a0a0a231c5f92ce50a0e3fc843d27ad072e14181ca868717f42a2434188c60d0c1a0920686870d9c1a1929288c74aec1a19210889b1c6419a82c1057e45b20abc42f080a4f5a012c2050b42124422681570b4212442368593089a00944b6898f13061e7c2f183b711020bac183830d12d6259c13884651912118ca23444d8026006c2ce8092804b004c2d0801b0b3a024c2d08593002600940a1858b096a1fbc3f3844d014f465c0538189031e409225ac491076e224a226c207003600941058175290205e21e1c94b129e225442795950786113224ac3d1272512462d0897f03f2290a246c5a12a09122651f81f912f5121e2d08485090e1844a8244878be6162c0d585a10026009432885930c4e050c9d7854327260f4420694590ba912162d08487090a25ca243c1f903da269a242c1f312bd11d6242847514fd12165298a511052295a240c45f03b6276c23ec6e11381117e4dd86e11335117622f845c88eb20b441b8a9688db164c2ce80250b421d94236897703da26aa236c5a1004a164c3b2846d0b3a004c00d809308ea191c2c584930c7e56dc0a1820508fa25b44af81230902121424e80f521a1121607a90d288fb081423e812101061206817902d204e126c81987ef0fd640ac199903888fb07b44d044758b2629d2236c013004202f438595a288cf06ac3fb841127ad0a9e0098021017a0a9c060446593161b844c7437987920de2231c0a508c64fd44bd446392be02a44b344618dde118441285b90b8a4ff41e686d688c30f241ea93fd0b7a1b5a229c1c324e5114605680ab170510a62958b3e87cb0f948239217032246721f2c3e52062062c8da43e5830a060c83743e1802e003405f429b885e18449298d4d17f606b43fb8405173a500422a829b02790d4618d839906a10ed62c987ba872f13ac2d9854a872710e4a28427b84f62fba1c6c617099d0e263e7872d17ed0e0e176948680cb01944114363880617cc2608363272504e69d29253027105961db8164848b007c00c82448703459c008943a86c7353400a8bfa86bf183c6a743578c2223821a5c6d92c390d1630780dc86870d8c1af9294868348441b091fe85ff20342dc85c110464f5c0b940158132012400a42b5881e1ab41b493fd0dee0172032c69b27fa1b3403242878fa627ba131c0792841097e367809d09b9005600a938484a30054626424d802a32ba122c015113508d600a8f6e846300542d84169802a05a20b0c01502c108ae00a91fa844f005472e420f802a17da100c0150919073600a8f488387005478541b9802a3b4a0dbc01507c1068e00a86948273005409c4173802a1c720b7c01510b5051e00a86f281ff005471c40f9802a3952075c0151271039600a816e812f0054b1f4087802a597a042c0150de101fe00a8b9e80fb0054a57406b802a5272032c015028d017600a86528053005401440598c261f4440f4057a7622c540f68bb280ab)))) (q (q (ReplayFast.packedGroup 6 0x1a8e5a78c79183631ec41780228cbf1a8c32f8e028d8f0dbc04d86918d8e1a446d346c78d8e1ba42d086f103e607e455846f1977607b458d46e986de04943634567a27244cc40a913688eb1c0c2b383690f4e11d2070c309045e0382230c72908c258e42dc877d0f9e1f2436e80872c511b9e1b481568dbb055c5fb44cf8cde133a356c0b500510c9e1b480c70db624220dcc231087610440d587f71f821ab4b2095ef0f4e1eb404f82010372512c088832713f20d0a356c4112c82590c10387a70db908c61b482310d5a1b7610087cf17ed1b6e3e482008d971e5408b85428cc328b4394843b0d8639bc41087c9028d0dbe36586c70cc20dbc17592e68da307a40fa8b66814710e4139840d0d6608a42d981a302c2028c9d2422982be049c114436f86de37ca367c63b24dd014e20080528d130c14344436f86de1b2e2d0866086df37bc0fa8bdb0cc21b1c22086b706dd1b262d985c3024e5592363cdef03fe369a359c40d0e110dbe6d3836f1bdd1946a8c927686df07d45ed81e90ca2198433186c718f620ac35993f5014a58941b746c78cc21a661dc85408ca319843288c1b272a316c3318c7b0cae4e2463c46579056148436f84e48ca319849ca86990cfe198c2fb86570ca233f46ee8dd51bbe34ec362c2a527ba33e234cc6992c2604c406cc0b101b119460028d031be237d4213865086170c2c97346b788064f9235ac5fb27ea182caba80b3024e05842d94675861e5a7a150c67518cd0a5e14b82a107cd1ace60d8c5b250e301a358c733104d1a9641a808c8d4714ac6ed4699825e02d46cd46618cc22cea2bdc1790af6043ca2646958ff6510a348c1e718cd1a1e41688371c1119860fc85a5967616943304679a53a05d2330c1ed17b50efe2f1879f2d510ef638d86df0a460bdc9df8767077e0ef49d4456185de09c42b045a58cc20784633436f98f631e460d8c0710520fec37095f506de22542d2894b100919d60678d028cc319841138da68a170c14285466b83463c42330c6611bdd199e29085a68cc307ec59d465f8a5614846ee4657905620d4704465383d207ec564458587f609c42c246518c0620d4b0844eb9fd614542f981ab0ff2183c278835f2ae61704275960d0ba9193e2f984c127260124326c43507820264a28464bac5a00549f44321828e0c82323c5fd0aad0a6eaf780970ee21f3c1c8419d8c2210bc202819d05350b9607f82e4881f103c385847710d619dc40540df8646037a31fc7f729ce217c20587b10b7616e437d86ef05fe055c1e98799103e1c94043439f873e57f2319c42f0c2a18cc16a463d8f7a353a14ac4110c7e0a5431e83428c8b02cc05b80288c7f0144aad954d0b6118f63ee85b08c6b185416a842f27d258b4319c01503a517de18891648ba31ef448440d982c203622d9c4390346073a032c61700c904e6201842f02711236246895481b310bc06c95748abf0ea419544eb8c4617ccaba851503561fe427885c10aa50076275801d0a9513fe306863489d3135c02e44e78f4e03fa271c0030ba911eea9394210c6e003423d425faade16041ce8f12824b17cc30885930b421fdc9f4962d2cca35fc0a195ef04be0492267d3e913f21422264c39b2b2501661c8805923cd12d62e88478892317cc206886d002a4e4a246c8e50a9512262f7863c890f18442f98626890b1844240c5f10c4d11fe68380cf18d50c8613983cb06420ac42d9804b005111f623e933d093a4d7223ec4a909464ca223ac30501fe3dda232c6f500b9117e5df8bc110522f0a229c3010abd0f06308816982d2074a1b8c4ff10d504960d581250ba90d8e20888f086971b64af74065886210142fc8064856b10340e042a786324552141c283054e2aa40918b28854f04740908bc885072e5c57b811f1a65094619b87a50421004e0098632849b004c2fb40658026019200ac013002908c600982b48457004c2294139802604e2113c01306c502be00980ae841f004c128420b80260932015c0130055082600983c082d3004c0b4416180260582103c0130455081600982268403004c10741cd802608020e1c0130399068e00981c282e7004c0d14157802605ca0a3c013028d03fe00980fe81f3004c07c40eb802603aa072c01301c9025e0098096810f004c04340858026021203fc01300fd0176009805c8053004c014406780ce55e206cc5b903a5004e06c801308c9036652180132995033613893c2804359141b8936f09524282009c01306260d2c01040258bba253467c4021892229da009ca7b0026055c53f401ba2be1752009c0cd01b2055c066801b0042193431f8209040a06ac20693950e1a0adc009808d03fe023451f86df1fe213249eb4013814a18fc326870d0356004c012813b2c66081c36f8488840f3fc49eb950508720a0c2714013947e1b7c51f863f0026009409d8a4708fe4d0c235859d1475008641b8a42803703340ab8315040e117c10589e90dc2006c23a966b0919006e31f864d0e1e3fc424380130412006c01082a7046210e4a82420b906e11f4370820b090d11f631f864d0e1e3fc40f381f9090e004c104801b00420a9c118843912c5117e066808d069707fc52142e98c021882105c2a703f2259a103c0cd01b312141a540cd82ae081c06683070802100c31f864d0e1e004c01080bd003603640ea808d106a) (q (ReplayFast.packedGroup 6 0x53461946f7829e1efc9e3436981f21fc219ec617087a3cac939413d92523c3a062c617087a494cab79273035a1fe420280c51942219c09e42ff880e1fe43d8885f06d21bdc17f424d867a09341e147cb880a480a3e2c7712bdd1e0e5058ba88c6b18046fa433b819a0cea0efc8f300d1033631a81df019a07ec3c1859f0f8a20ec4178b228f8b2d544198b1e8f0718d406681fb05ce2cfc4178b428c270c247bb40cd819a184c0fd8b4303f61e0c31a8833162d1e0e0fd8635019a567c3098783168518d629081fb03be18d40ff81f5162e157c556463583be07ec3e28b4303fe07d43018b17155a18d42d38b408f8b039456c41e583ea2ab20efc1df03ca2b120efc1eb03ca2c5c06681e502ca077a3e1c6730cee32da393c3090e4e54b23e0cc0b0dca320a3ddc22d04d51e8e21994a083fb02b45b941e583fa07943d14037800200da3dcc833107637fa3d4cbc110562f0a3d1cc47019a05943d147a596d620bc5b747a383e207945b240cda9c20b9c066833b83f62cb216ac1e903f62b0a066c0cd042f07ec57540cd8f5253843d181fb042e18d416a833b01922d0c31a80e50f4a0a944ac889f019a0ef456f47a596a64a1c56e421783f62d0c0fd87a9042e20bc59f42178c0607ec3d480e50f4a085c3dbc61b29a91e8e0fd8b430f5207ec3d1882f0f6d1e8e30180e50f46085c3dbc1f51569085e28f82168f5357cca7047a583d22aea3d1c1f5153d1e860fa8ab683bf077c556479d8dc6450a3ccc51f17bd0a2614481408f0720ac5a047378e6e223a3adc27105e2557239bcfef0ead1a961be83cb08a919be36f86e31819197e05580ad16f50c5e4148316877b20a41de45f7aa7a54fa226c44d0f0511863ad873686930d242fb41b988c206e21d7c3af0cbd033617880cc878310d41e044e5905e1392229c73b0d49037e3e680de878709cc22942ad87da0f0a0e1c2ad0385142633785088f2b358c4608ca28f17047c694438387da0e0a3c1ccad05de0bec67946f18e3636aa26dcdad1b324a1c656427d89b609f223fccb5250e368a226c2fd05e60be464843f58442013c025834287df0fbc1fa8c928717099c1368045012500de139803685970e2c3f84275859609d219ac6f124390c8e2268334864311fc4178766846f0ccc68f4037846e0c8401b83e686430c8c11c83208eeb16e4aaf476798de033c685420b8b52082a30ac07700da09b2105c42f0c2a06b40e9820b014215c23aed4d70e6e4d9c3a493708e6f1d0c3aa93688e6b0f848f8473195d6033c56243f587ee0fd45e046758d860eec33a46a38d4636ba392c8391066380238fc8391bf91c766d5882f1b5d1c5e6ae8d5908d6355a38ac52b1b551bce3798c468c27184cb1c470f880e4f12386c30f2765041e23b8677020d1c26334826889cb14ac27247058a422f2a381c5df0bb22f6237cc0251b591bce0678cee8d8f15cc15946c5a6de1cf49ba46ad881a4e4a33fc0cf1a01192e109830f272d191e29585211b3d18be29585211ba117de00091ae8aaf59340aa862f263911f620e842717110f563bd853c82f711f40bd438b8c6e1eea19ec27306020cf2132c3a504c90cf6206838a865702c435643118a42374a15bc093287601b40e8407d87aa494c03e41398a423662072c0e5027208760fa817183d22d9209cc0e5027205c40b28436827305c4170813882e3039409c8171056e087430d81fb03d25354417883515a24f8c567421d8c8e08740fd81e915a220ac56742b781ca04e40b8938903d20b9cae682af855e321441a8c86855f20ac4178c8282e304e407281fb03d205c42c88abd272a07a40fd8ac30c360b9c7e08ad1159e195ca6a8311216109d603e83e682e307a40fd80e5158a04e4ae68139271219fc17381e9272a03940b88c61182a317c6318c270d8a31620b8c0e502720b9c9c481e918da07a460b8c6b0cae31ba09cc1e903fe311c072c1ad0c2a05c42ab840d272a04e421c8273274a074c068864b01ca02d409b81bb056a013c2df82af056e0f9c182871f053904e6363842f14ba155c31a840d03f604e422a8d8504ea0cac19dc33b16aa20d45ab433b905620bc5a9413983f61b1c09c8a5d05ce2d0a09cc1fb0d8e04e42ab42758c2a10bc0e9816b24a606b409b807d1e824fcc6cd85bf067504e63018615085e074c0b5925305aa297431a9395081a06b42fb8b41027204dc03e8f4127e6366c2df83e7067a09d436c8aeb2a2a008c59f413994ba4e5409c8af91602195c571413994ba2bac30a813914ba4e543798b2f0cae2d1a379ca5d19f2250c9cd86e9854a2cfa363c59129c11a8e4158dac8cbf10347b3465383ea18660fd8aac8aaf59dc2c894be89f7180c152852528aa519a150c1f5176d02761b785fd0d220a849f996412c5a049c33f86c703561fdc33187a70a8613ec0a2809d0b42186227dc2a10b420dbc34882a10bfa4fcc9da961d067e0d1470f842d0cc61b64363808d0cbe07a43514345877258b409385fd27e6004caf0864485430dbc2fe8691054230ac2ab84ce854306ac1b7962d0d223f047f78765022617f43fb961d27e61bcc4fc84fb0baa140c0a186c702ca0edc06a8ca10ca602341a2859d05420014ae286e902064082379c69106de0aa62fe93f32c3a0aa4a654143803200340a146f1830646fa0dcc5fd03711ba600280dd2305) (ReplayFast.packedGroup 6 0x17d60fa8b94839b17d43b581cd0d3207d45cd4799815602a464b476b839a1d960ff8d268ddb354c4158d508dd737641364335866a06440c591a68dcf16a449e45f5839a1bda133c2670bea0b3a03bc0772ca90f568299079030a40f20e6c3d5039a357c37340f796f603dc5f046e7839a0f540ff8617087a3d1415041cd839a0b4c1ea45c983ea172219ec1f517b107361ea8617087a06b4939956f24a60cf4b4c81cd02f21ebc20494be839b0cec0e694be88ff0bc437343d58eca07fc0fa83d5081710bcb0d43d588fe186c1d986ed17861ea4417840b1202217c5df85a3176a2ee43758bb311f225145ba80c3124211ac05690ff07aa446a376d2650d4518ae3ca862088171ec420586ed0c561dac5df447f976e0ecc9329279016a1e6423f8dc28f331644b2e92790766499405a859106de04c471e85b927561e5420481bf24f224ac09c86208f2b23ec47e939b273e282c3ca8d588ecb07fc3b2476b8db213923b2c3a929bd1cb637084e48c6718cc19d472b854a2f7a319c5fb2aea18cc0e0471180d22c4237bc1fb15f51b9e301871b0dc6315a36ec59106751b363cc8bca8d6320ec41c8b5285db0fb417693d28b9314ac5ef45ab8b5253921c6d56f02be49cc28786170ff206b42fd859b071a02842ea85430c76190c32487c902e61ac205ac1312c2638f405a80b10b7205840e895a7034916960fa8be08ad749e44919612852306b43fc843d018e242493982912add148e39487868a37560c31b93e682d310d40b444cf87965612248c3cb023105f6008800d02f9119e233818f032640d2233d073031a46e21fcc7e912110a46433829087eb043ca4f43e987d221fc0ac43e98c0e1bda1bcc6d300d50d2e45688f6862f0f2c1bc42f585ea064c0c4904c85eb41d40c3921a85bb1b4c289429f90ba017213dc5f929cd081e21d9643053e081c1e582a7040209ec02e42a78f4e515a14fc6410e5a1b72149c4110bfa57ec1fa4227844e119a118c29f2b61089e13882ed115222541a58292838b23dc456950c833b10741f441358e360bd497541298bce4ee2092c1252c05027e21d809e824b146c7c44109825204d4014409f846216e4b1a88230e561b9a011cb3d0212162c2c98b2d0046027c092819d16720b741d481c4833b027c06a8125888216942f38feb0806089c08d88610b3a480cb018b390c0e14fc235854b11c623b4562886d0ad62c3204fc09f1682067406acaad03b62b1204fc02309222d02011cb2d0b262cfc04f836f024a181c0118227085e0ea45a085e70dbe20a41fc84cf062e10047f68aa12406115406a8ae315ca0e1409182a68047027c1b781250c0e16ac06786df1052133c7f6852310b6008c0ed8aa08b57027c1b781250c0e100c901817716821b7c414852300462bac5628b0d1fda054c3899246824b027c092822707522d042f386df0b562d2c55c86cd160916ae308842f24a6353411384f128d216aca88876b1fda59ac1008713104a441c36091450ebe44ea092c8610b92049406782d30dbe2ab42f081db157e1b36055879f2d520d76426835c8acf2a740a98aa4899f1c4c0618825228903561de8aec819f2b3c0ed8ab6813f067404f8ac303b62aac7f78feb2cca06745618b31166a017c20287b1099e480c3b294b11c263fb458580d515d2054c06782f72299027ea66809e824b2b1c0ed8aae813f067420292030552017c3d394610fca17245ce8671013e1c4406188250fbe1b3409285230c46159a2e4cab903b62b42154c2a9099d07160e28aac891b181c59d43f987ee0ff455141c595b20fe457d4109962e042459e8b2d299e16742f9858b0d221244a7f81c5027a121c2c985171682179c5a1882d0b9210349c98b2702362ce4429853f08d6123450545c996722c9c56c846b015a1722248d291099d04260848b2c824b17c44454109962e2cf40848b3f2a020494248843915d5049615d876b0fa620c4408812511011f4e291883f0576037444193768ed71844ab7843d050e167c6de44918c2251440e98491299d042659e950102122cfa12fc43d2bb21f4c12f4109962e2cb44468ad9106e0fc4735894b1096225442c86df05fa223c57583930a4603243b586a9015a50ac1568109041a0e14040826b05a209ba447c837250d22365a085f10c22222e31388838b3a14da440c1f3157121f64188b16877b179c36f83bd01c64a2a43ccb4310db2c343df8b3a90cb2c4c3df8b4c8417082c0ce486189d62d0a42ec433045a0e9407c968c878f0f1c49e48419082549a42dca9d28362af242bc58b0339214e562864f16192106131884090a3137442a4845954e2c640918af490831a74aa882e2907f1c6c5a14825815a02ac54f456f8e362baa275c35f0c1e13c43fc81ab0be6145427595730b8215ba410cb41162e20dc59f425f818e167c2f9825e9023202c5918b55106e2d5a405c80b105220c4590480b963e20b45a9425f8c2e10f43fc825e900f1af402e4665976a20ec5e942518cca09423c9c14f029a30da34dc69b173204845e6469b823a047c69c4349885e583a19cc0a919490c9e1a4827900510bfe5df8835178109de06389090d36185c20287f7085e06b47e482ff0dce0c9cac182771ec232dc3c983388fc3100cabd47dd989e20d462847db87fe480a3eac7d5105e20d470047d59bfa20ac6ff47d1829e))) (q (ReplayFast.packedGroup 6 0x211c18586cd043106760138b9a81ef0e1c0ce40cd94ba00944238bf080cb1c0c0fa8bd9019a55bc0a4850f0c2e019407b836f2c7206ec48487bd1c4607dc47740f7887a55bc30b87f9035a17e4494846309b22152032d56f0292143c799861700ca0dbc07b85c9021b180410040f78a1e0dbc3008027041e07342e4802480cb55bc0a4802700ca083c3488601040a174471188f5109222bc47f88f70c4214ac5df40cd97b2033407b839f021908660128be0821b2974615836f17c60c2c0dd878312aa4e7c67c85a481ef033452e80f7108e0dba07bc0cd0c02211c07b40cd819a034e2c88690819b009c107816d0c0614fc06980cd2756596c0b185b90b8a04340e6802519f21e7c01f85171292046c473854908d2143404c80bd00820e9c0d2410d819a4eac2e285b9086a058cb2d8701021a08742d4852f2a122c944828808841f07fc5ca41cd83fe2f02086c0cd086a058c3018701043a145c31088fb2736083c3de8218819b0734102851714161efc4aa8957273e2124711814904f206ec67c810d172203345e0410d8e02043410e42798a2e009c21c821d0db21c041f788050b49034e0b686030b9218840e688fb02c64e6c10787bd01a608661d3963a841f12bc5db420d9c4a37f2100c62111f623b431e8e2283ef4e7c67c8be083bf36b402a8da6819b25544ae939f109e33e40668bb1070e0e0a086c3c91f3104263008bda81a71cac5c5402781a6009c2ef85dd0bae042409d81fb29ce2ada084c0d3004e17642ee81091f8207ec5a441098bb2177c0fd8aae81a7009c2eb93b50b361c0a013c10d004e5382066cb8103ee32ca013c10d03d20ca44cf802724ca49e408482af01a6077c29280cd0c02080447e82450c4108069fb81ff18a215845ff41dfa4f2584cac489f9276a16e40988409076610ec0b3938b0082030413c88691d6e0804b1a4109a4f2584c4fc93b50b720ecc19481bb08724e9449181a32a6a1fac10c82d12745034e0f4810d004e49e415783290212033429281df0c06584c05281310276499420483b301a60d448f985a30f360834b0185270c4223f49fb88e52d62083a157c1ff1889083e60282ed1891034e0ef860301a50426013816703d204340ef860324f249942c8869101a7168cb0185270c4207fc3ca4027821a0ca4b2881bb0b36009c08c8bbd041d009e08683292ca206ec21c9657004e0abc0b6869107660734102851714161efc4ab88490d460cf47118149039e074c10e80d10b8616e42e286fd063a034c08485b3034a5234020850c855f05b434885c9039b18040e68204848b07fc09c421d83a61dd4412420583fe1e5a0efc1ff18a505b60fa81ff178504361698329043a0abc0868329043a0abc1a683ff075618cc04e8fc102da07ec0ef416d875a06b421683ff0636543c102824502d9077e21481df064e188447d88fd27364e7c3588a0b0e222c4a0efcb5516ae2b840ef82e887570874329434da9ee08761ff8329043a4f940dd42e583ea2f7a10ec2e503d20ca410e813124f2366c05282d32c4a0d34292872d18be01a4600434d82ca0872172c3ab05ca1504172927903d24994630832905a658946438c830cde13940b2852485cb0b9442385a485cb07a41d5861b0e364b9c2cd87b104f6331cafe82530b460954ab696030a7a0082120c603084d086610c9680836f0c244348727036e03fc17282e307a609041a64167826210240d5831b08660f541a840f78b9203dc5ef41198f56209a013c31b02c6009c1cc81672756596c2e180d10212069408c85b3008a12e2172c30905c91a8e0fa8704867302ac19c46358dba1c7a2c7d3910e5d0e3e39286a2869f163c5a143278c0618d20b6c3ff087206b418d816d071e0d3cac68326904f1ed410080c6904b073c0e995091ed51dd67b5804d0ee90f56a87820486a71fac1a94335866a0f523d7cdeb023e2f7a358cad314162b8226fc2191fc111fe91e930f030a477a157c0cd0a4a06ec21b81e905a607ec56882af1c223f0409d87af05e22b3418990b085e31804295848b1ded0abe56895f3105e2b32146c63b0c6e1f7a0f5c6b1163e20d459040cd819a06ec0f48c66819b07ac29281bb05e20abc0f480cc824b22f42d18124819b039406682e71a260a34417842783ea2dba146c1f5084d033607284df019a176c9329613051a0294173872d1906321c337928a855f137cb1280cc851b0eac932828d055d109e5ac8b6f16d6109c23f472da50e302c32b8c0e85e307a4178465185de5432178c1eb0a4a06ec32882f089f70abc6418c8709f631d2328c0e505ce19446008c6303ea2d8c7e0962518c21cb462f4651a4f21942411d43d00b91c6e0fa8b6c8ca307d45b2433b8e3631ba178c1eb0a4a06ecaf9833b04f6186c07294c71046535417893f5014a01a2178c1fb157501a613882f10ca201a2411c1fb159d1c6e38d8c6a8fa707ec568471f8e3e36aa36ec835107636b20f5c6dd0376319c0f58da68ed7029417646dd83761dac36e47af8bba176463a47a983d2311a3b5c43724f25942292c1bb03d2305a1f3c5dd00d214944a64297a76a16fc09881ab07560ffc215831b00720a5c8f9421783d207d45ad41cd8916282a0ddc1ff039a06ec669840b19dd06ee0e6821680fb06b4359840d04524eac92994ab00fa09d40dd83e7104e0a7431d81732b71) (q (ReplayFast.packedGroup 6 0x9d604295f3071d05ee56d91f0818b007c28440858c360214062817b04ea027c0dc82072ca252fc29c80c32cd61b5407e427583d207fc30f817b018a021430d827506e617f420895ef03820c7406d8c4f0de65ae475082f722dd09d60fa81ff018a2eda114c1ad081a494c359822904e905ee06280850c69031604282e702f60b2c13b80c4859705ec2af808504f30b9441a85a482f710c43f08431010a186c0bd84530407384470f8202844f14ac2908c5e810b57cc04281ff038a0dcc15041c583fe1ea20bed6410f36089a09ec33902f90216042813d010a10da0b9c30527c1021630d8329010a09e40b98fc90c2e2424063843d1e323d04ab792730f7a1c6433a814901920a44209810d026607146778da51b5a32b46cc879f117d0336a9391e70c860b2a042c77d0e520e2430983090f92021412280cc84f307a413c431d83d207fc60942458b4614d20f8c1f1107609120f8cd2d107235420f5c1f103d50c6e3768835105e3552188cc2f106a30b2185cba1106a2e8a17fc3cb16e10946128883b10723342176c2ff107620e45fc42e9810a1e143c48721100d0a96422878b051f04740908bb884f3311c41c8c6c84bf07eca7d825e844f0fac9f4962d014a046c113425f83f62b3212ac1fb03d5094665888351965071641c84430896342466281c51af5091669788351a5909062a6960311d211ac276423f89ba160210ec6f11b5d086623e8cf7083e3592102c6f119dd07f636f8387277104d64188134839b168412f419f90520ef2062c847018905ee0e5948882c3100c319412f8c76217207bc52519a901962618598807f00ec12840218b3607a407b81e9039a168c0979625004205ec09786630bb201940139603033e07a429381610f3e33e401289490b5a180c473803f0a92046c23595750bf6318a0b0c17b025e198c0328160833f07a46168c2f1862180c1f3416182ca05820bdc12f2c8258b4013829300ca067c3f5817a80430084b12812e82fb07f45d34021825e0194010817d05ce580c0e5820307ce1814120420383d21c6a0e5c1e91a2505f6010821d00ca580c0f4836f0c02081438d4021825e4b9c2c8812f043a019401083b904060bac2c884050bb2186cb0186d12406180429f817b033e091c0cd85270c4223f4472823f0f361f8c2a485d308d605f422d853d1e9a2e9a0bec5d90c4223f4472861b0772101411f879b0ba64fdc70f841524060fcc220817f0db205f410c81cb0a7908fe4068ccd0bf214f210cd36f23be4a3498741cb8db20fcc2ec85170a06188447d88fd27ee23942a685d302fa0cc41978f811f0a072c88b417da4ae0a3c2fb8271043105ee20292031c3e580c1dc817b0f8605f422d84768407186c35d87eb002614f43188ccc82f709ac40e817a82fb5534008800d00a24e2a010c12f00ca009c30d825504a629a420283b92c06480c010817d040614f210ec065004e07a40d2c1f516b905f61298a172c6205f40d24219a7ca2e1a102c20507ce31e42c48c72840b2dac1f38b6c840307a462241f783d231220efc1e918a100766248c430bb6146423581df11fa18842d785ad0039077e45e88e5072d073ea1f854c825f07a40ff812e839b0194632419d8676305a0b0c4fb1841057e6168c31054a1492097c065188d03de0328c02819b1b0c29140658b360192059c3eb01ed019603280b3025e157c066412f825e0194059810d0a1e0dcc2af809d02be07fc26d415f8c0233ec64686671a1104be03280b30a1e0274300810d06e6157c494862f025e00940b0412f816601942af80270ec90436093838c816701940598699019b07fc6d240b380ca0334059810d025e057c0d0416183fe36b20afc15f03fe1a6409c415f8376180c2ec8621004a23ec9cd8a0b1af64eac0b184352cb60e9c2dc85ab1d8e4fcc1e5816109660df2097c06501660d8cb2c809d2c5a046c0668847048a14fc30185d90c4223f4472819c821b02cc066810d00ca08fc04e84390bb204240ff961f0c0604e43154109a756058c1d381090b7204bc1e281bc821b0194b16966503320432059c59102be01940ff8699024e06ec05981de82c3180c37c40b38236049c30585fb23fa4e4c05983c902c2073c927806d077606920afc065019a057c0d0c5910139057e301853f03fe58b408d802705264fa409381bb0bb2211c2ba844d062a1c5431088fd11ca15343cd85b10a06022419981a12565049e305810d02be19ac0b0410d887216cc0e981270452170c24840cd80ca04340ff80cd14ba596411f8da3196a33dc1b192871b8503360868065013a14fc30085d90622188447e88e5039a03340128e00839b58b408d819d8a9a1e6cb20410d80ca16442fd809d0a7e07fc08681bb033a36bc7009575023600fa0cec8471b5d043635a8dae82134eac0b186c8819b009c6a1406583ea2f640fa81090376033428780650eae0434423836f0c0206742908218833b2f543828024821b55bc0a4850f1e661a4410285d10c02388c47a8849115e23fc47b86090c4104260fa80cd2ade0524287861700ca1d5c084884712520dbc366810c8213143c08486912ade052449485d10d9a388c9fc8620819b0cf40fa806503fe06740dd81cd176e29745e78bf30a42180c06641cd83fe01943008bb71796211c5bd8be10d46169a0cec23f064e07fc0328bb7033a) (ReplayFast.packedGroup 6 0x740b28024803b009400e80212be607ec01c816100a64e549fa80a5004e2bac21487ff06de18042ee808509161ba2013c02715e62d540348ae080a704945758b3f033e2cb201cc1fb0f6e1ffca7c81a5272a0b540cf802703d22b42012c1fb162e008601c802100a605c2010c039010a00743ff802101ca0dbca0686b3272a00940b681bb00fa046c02a809b1b9a02143ff802101ca0dbc9c4808501b225549cf96831bd503660d18deb098a067c670409b810a31fc010407d81b2366a012c039038a02140109395007200740f480252712089a012c1e9010a00849ca87ff01ca0dbc2ee8027004a318c60a82f12712317a012c1e9010a0084a068027004a31dc60c8657271231ca012c08500424e2404285dd0ffe0084072836f0c02188447d939b004a07a4013815f052e01f464284c51af101f60f480850bba1ffc01080e506de180431088fb2736009c012815f2c26029447e88bd0dbe3e340ae4039803a2edc04287ff004203941b786010bba009ca06939500fa028c0fb820103d2148401c407d810a00849ca940d0ffe03941b787a9037604e403e4039804a188401c88fb27362da203ec0251b49007604281fb003a01f404d87a1037e2f0204dc01d00fa186c04d880f0692384204dc01d010a00849c4801d176e01f603e81cb00fa021401093891b5901f603e80c4803b046400e8be10136072e0fd8b408137180c0428021281a4e5407284ef013a026c0e2862f0c4223ec0e5939b041a34620e5c08505e2342204dc0850042039404e9395281a13bc6df81df02da0bc467a401d83f6046400e809b155a211c0e581eb042e10b410141eb83d2021401080e516ce1c2c39b82f0813700740f5809b29ed007608c8bb703f62c5cb16811b27d202940f48085004250349ca80e5013a00740b6892b010a36ac1788cee803b021462285a3003907c61e481d282db021405180208233009c70081e903f6009c08c816d1572211c5b74119823207a40fd802703d6026c56841eb810a5734010417380fe1baa01cc0a304e610340d58039184a04c41cc91f300021e8a01bc27308661a5407f830504e610cc34a8173047200dc0a382b0838b0214170802080730c0c01c41bfa71200820dcc1632ac5058652e81608347009c6f64053810a014c0104125804e2d0a08cc0271b5d027e1528bb680fb02142bf8020804f021430d809f023207c4013807d125206e41b29613086d01f603e809f0376071208cc07d0ff202140f88027024a06b430b843d037655bc93988e11ea22bf40d180e502f20ecc08c821e824b07c404f81ff0c360d940428027086e584c05280e50d2218049329395080e06fc27781eb03be07dc10086df0a3e188409288fc83e307fc042807d013e083c0f88219004207ec57a421980fa06ec05186f683e301f404f81f0841f07d410741f183fe07a4612407d83fe07d403e40258c020214012407d813e01f45db41cf85f20bf460541bf837e10da03ec1ff013e01f407280850042537a03ec09f039e01f4a6f41cf813e1a443008085086e00849ca940d125604e40fb853f004a18840ef81cf11f901f621e861706521fe40428021014601f20f5c1e9189d079617e82f915b906e6139843b0e521a2204fc1fb2d22027c2af8085004207920d2c085004206940f48abb159a01a494380a527ea0b520d2c1e9159d027e21887e1010a00847074085837202143dc81a503721c74042c1ff03d20694042809f03d60dcc7e08c2483d7027c0dc81e9034a02140f887dd0376046412a83b3014615ac939409f834a08640f5822b013e32b2115c1a5010a06ecb2841eb84321fe40dc81e9034a02140f887dd05da09440dd8119087207ac7a883b3043e08aa10cc1b903d20694042861b0502086412f824104f6030c0fa8bbf0cca2d8417d80ad0376031c93982d70a72440a120c1a5010a17d210cc279037306e40ff8218837309047e081b88433069415041b9843206e2120c241043309d431f808503d20864614427584ea20e40f4821918d909d610c81e9034a311a12fc52b034a0214323827b1a5909060d2838e837306940428d431066349a0d2d5f3034a06e40f482410752097a120c1a504823f040f481b92be6211c0fa87a4848357cc3ea81b985a60696af981a504ea07a40dc8085080a57e40dd41b9810a30b44178c30834b09d40f48085055e06e40fd81a5108e0902157c1e9010a06ec614427583d257cc042831b0622157c0fa830a848307d45514219810a24a40dd41cfac8223943cd81ce828b0e941b44085828a20bc41d8219010a36ba0a2c2411066051404282190e3909060a280851bfd086613a821904820514042861b013607a4a6a882f0fa509d60fd824103ea05140428ab5105e2ae2120c145010a0ca430d8219080a09042fe95ef27d20cfc4238e1f25ce10b470985a3068a18c429e832d1d8e09d48c181e9033909d60a280850641090610c81e903ea211c0a280850f4908660a280850fa9051604282cb2be6051406281fb069d051616582750aea025c2bf83630e4e07a40ff82cb04ea4fa4052962d2bde1b64b20857f0aea0d8c45295f30c3e187404281452cb608646ad83191b5e1fd46cc8cef195a0fcc1778374828b046c3cd861f0c3a07dc15785910d22168c29f8240818b03140a242cb810a57cc0b68833054109deaf186150715))))) (q (q (q (ReplayFast.packedGroup 6 0x445487c912921da4504698833311122e14a1881ed072902c6b5387ff1726335c2c981650162343a0cdc593060e059c0be88290ffe067c68586e105a605940cd8c1916b602c4608419f89d6342a0bec1670dc21ffc1868313060e0bac2c9817d01b6067c201851509d6480c06e81a12322464c3898503230e1d1c8c682610206408a0d0c0dd07f61b843ff87670342067433f8cdf0bc620144a1939b1416162c1b741a187f61b84955938719f6140c0789376833f05f460b819b83b62e2a0bec7ff035a35343088bfb2d4e10bc7a08eb12d3216a40508dbb03361c4c36785ef02fa14b48af84e283371b848a291e903662e2a0bec5ef1a9a18447a08eb109b2143446486cf02e219cc8af80e10ba905c631b94f082db082c5fd4167860e0c4c683416581522e4c2c585930b420b4c1b78b8d154232ec5c24161a46a4c1c0c291d682bf505c2c7415d88a202a45eb414796f21b845ea41398cde30043708c60826f1f0462f413396fe1e745e94131829a053c61e41298cda19cc3c4412788c21d743a7876126f902be1e5924c803b00745f34023803a008a04cc01d1689024600e8b1c8117007457f404b803a2aca01bc01d1679008601b968b0602012c09383cb045a10cc010810d056609643f3837a80430c04116855901160f0cb45804b006e0c040938401081a0f2c04c809100ae14e410a80208133125c29b408b806e5a2c180804b024e103420083cb04e64f3c1e1822d015e085404584970132574c247855704ae53f4211819b003a008ca8e818f01a3470c05fd1d70936472a045c3cb0122203c02b8021804203441e04021879608b401083a504d900860458257045a53f4219802128710246b3f96690122580a04cc01d006e5a2c180804b024e10341e5822d092e026401183a30dd653f204cc497013102be1808562813307b403a404b860200dcb458433125a1c8c025829e80eb2f2c28e8bc680971bfcb524037806e09341d28301078652cc03a86150fce1a8201bc3c3060208b401b82ab04ca0264b3d4037878602641808273015e00dc158804b017d00de36c86ff006a00da057c3012d160f0c116827301320f84a8894b92cf602bc10a87090d19049e139969d27a90436334868c821311e4ad68047201903fe6288829189d03de6da88291b6503863fd87fd00b9032606480cd88765762064c6db2c6d02ce07c81b881630d741df40ad803a37da051c01d17b9025e03c846e811b1404ad64055803a372a01cc1a1004b007402a963300720ecc012809724f24ed42dc80a308724e942b587b50fd6168c04680ff0a6a0c243c340a3803a009402a96332c2649e44fc9589012e0ecc01c8167026210249c5808d2a6a06da04bc3b3063e3e42012c01d00aa58ccb0981370162009404640558b42007469f80390d6e007401c8097004e015441681e71bf60074046892918d1015600e80c9004e025c01c80cd0146049c285841b00aa30ec604838705f203da051c01d0146079c07080ad1ae2379465e82f9016502b600e83f70bce02b46548ccf028e1e7cb0340e192520462051c01d07ee028c33081e7190230ec62e85e7028e5034b5640cd803a00e40668127083603840f381cf18760e1c07bc1dd0b3631c2070d395019b007401c80cd014603846e780ad803a5a3c05640e1803a1ffc6f183f7199632a465e82fd070e105c09440cd803a0fdc20d81e718fa30ec62e82fd02bd032601c8109019102b617c86e5015a0ab446040b5aa4e1a5c0664097803a37e401c80b50526014c04b86b901c102d600e803908ea023202ac1e7004d00e62d0801d0072015407b83b324ca49e49da8d1519fe16e42eb810d183a4eac20580b51f2a33946788c8f1a2e1efc76183f10dca181c41682c71031043600e81e719e25894046405580aa58940294055821a032409983b324f2584c05a93b50b72175c7ca8139004e01543cd8fb91c3501561f882f300aa20b40b68147a4a2200a09cc01d24ca37e2099c03900ed043608681258806480a086c03901924eac2dc93b500ed032600e88c280ef007469f40398b420074682801d00720584179813900ee20b40ae4077803a03246fd4055803a379444b8cce80730074064816105e6014c09c8039275616e42ff80770b3604343de88cf003a37a400e841903ba33e44a1894b27362254aef8ccf024a0152086d3ab0b720e9cb2d8163086a059203bd3ab0b72596cb4c83a702c610d42f29395056a0cac03b81b90fae168c0a385350e19032600e8161027200e419487f9021a3cccab792730c2e10f4063814901923d0438c890902661ef41148de9003a0bcc20c879f02e209c46448651069635c20b8c01d198505b600e8d71250e32a20b0c01d02c200e20b2c1b906fa01dc1e594e90381058634c8da882bf179c0fe41398b42007468285a1003a00e409c8df9007217f420880530aea15fc763965b003a15fc661817d1aed05760598d76827300746fc8847004d049608d83310ed606f208cc01d18d1039641b882d1909036621281a907ee1fcc0a983190f7e07249ce887110ea21cc41e889f11560b0c1b540398b4200e204dc01d1bf100e601c801d0f65021600e8d0480fb0a745874039807201a6b1285a100a7007404640398b42009e6d4801d83fe0072012c3b304260ebc18786c3262e08d2010c7d91df900760fa80210c32) (q (ReplayFast.packedGroup 6 0x9c0628035014252f2025d421002e00642694035818a015c03e87ff0e7601ac0138531004614cc9488d7f0be21fdc0a0808f00ea1b0c2c5862300961b6437d86ef0ef600d404c80a704ce08bc038808701261e9c00787f109ba082204cc177073a10e411f404b80fa023c03a804b0c25023e02b87ff0e76009c5ce877b08b101f63ff873b0b26009a03ad4bd0ffe1cec0138d7f02821ffc39d806b004e18440d680570a62008c29985f10fee162c03a80a7073a3ac41e493fd101a1bbc428407587021b9c0e8405780961b0c3bf87ff0e7601ac0138f83061257cc02b858b252235fc2ce8593013202b405f807d0282023c03a8b772a8e50840eb826a80fb1bbc3ff873b00d6009c9488d7f0fee06ac208964105361e9c21f80b30686205c13f807c817f02b43ff873b00d6009c02586c30efe3e0c18495f300ae4a446bf87f7023652f40d584112c820a6c1a1843f016727e411840ad8ffe1cec242802680af012c38080570efd02663ff873b004e164c2ce804b08ee21ac9d69158811f0504061802302ee30d414181fd2199022e1a092b325624abc24c8d6680eb0414068406b80d61bec3778075011603e402583a5028a1e9c2ce808704661a9c238837e811701d42f8806b0ef21ae404380df0b86189a03ac7cb00ea034c062407586ca01ac40783a70dde1bec21a816301661794119808680d701d4025806b2c863e641e583c9079a50f404c406b8f9657bc03593fd0be2012c361808b0efd01ae0358075011e1eb41e583c901330e9402e80f91fa5023e02586c30efe57bc8ac8cb701170914407406b80d657bc2f885b90f960852035c04b2bde4ff4b0e83cd0dae171410a804b27fa0f3436b85c50792587403595ef061209f42d08eb1297901d63d380df0b762022035c04b1eed015e35c86bd0096118c7cc87a7079a208a025c7ff0e76015c013401d803a012c04581230131015e02b876d0fd6456202bc06b0b261674231915910d61dc437786fb0b4235fcb2081410046017c047858b25220514056884100ae018c1c080fd0d22030c0a78075017e1fa40ee8569027a449203ac1c500ea0474082c105239a12648e24105893e085a07ec1b701f9015e2ce806b0b42590402f8056815b01ac8ac86fb0dde05142f8880d07920f2c2c9859d08c621ac3b885a11afe59040a0802300be023c2c59291015a08640318283043e041434f816f054e1ce2082c06304d2099c16787e90b2e08748ca81052339087e6b3814f0d2108768179025205224dc81d421996ee534413481d7801a0b3a056c06b22b21bec37781450b3a1684373808f0b1617c4035880d0792118c8ac87712c824a441c080ad0c22075a0eacc4b03b22eea07ed2352442126c915406b8b2616842ce808f0b164a446bf85f10f5a1e9c3f187ed24b601ac3e2877102822e749fe83cb079203f434881d5048e52341bd81dd070208640bd81508433008c05f8075036e15a40a781c5023a473410bc4a5238107560318a69120a11dc135804d06f2144207ec7710f8a2e7402b406b811e1e9c3d687ed252235fc314878900d6099a047c7ff0e761ddc3b7877310be0d6caf781d50f5a03f410b80270a624a4429980b908ee07f42c587ed24b6086407d808e84333f94add421783aa1e9c3d6876f06b61fdc10b85f127fa0f2c1e483cf0b1608620fec1fd13e5086631187e30fda0dec1be806b0da6215210bc7772d8a1dbcaf781fe83ab1dbc3ff873b22b2009a07ec7ad09cd02b606190c5078e03f2051c58308f1026eaa4886281231fcc2c240778be651349c991f100da0752013c0ad00ee026c0138023012215d40254091804630ac0f98090804f02b401380392c4a0d92013c09b015a085c01381f30072028a10bc40506264f6a03bc0ad02fe01dc04d880f02fe031203bd5f30159007600e8076842b203c9d583648427203c2878364817f02fc211420f96f604740ec8bfc841b061c0c6919a836f06dc252849f243d082e0a6814f1871052e0a587931add08160c390348407154c0a04201a5ba1d0496f41ff804e07cc05140d3804a034a0aec28102b907f6140865f01522f120fdc18d030e469a0fbd03d0302414a0fac2a5051e2e520b6cd41023a05b20f5c1eb215a1d1485941eb8e7a1d4485a41e983f207b422f41a183421b143a087472701077e8f8884283bb07740ef936d09324cea0efc49f09364cca0eed351264e12949ad4161a5de4bec24e906e817f058405f81cfa386061491040bf8936129405f81852455072e35c86bd01c1071628e8d1a837f1c1c23241bd897e551a0ddc55b07e9068e5908af50f3e2c620aac3c91f3d018e0d1855702aa018a0dcc3471d7d06de91a922d0932488a0a5c7930296316a0d2c0e51905068e2ab81a3094e126484541a3a0fe128498f41a1a70e4e0c3a99376833f081410e8cf6833716f4abe417daa4e479c34e839082db35040908be882cf35246d64165a14a06348f140b190d61b1a050c6110be2189c3fb858b0fda0e948c79159079207542c080a109ea591a042c307010a0c1c058816502ce305a058c0b1060e34220b3c30703c2168457541658be21fdc0b640b1860e0c34646816702fa20a437087ff061a0c4c183819b1a9a18445fd96a7085e494c7a085a91ce602c427895d91d2a0a44adc851b1122514c31c844f04420ed43ff844102ca) (ReplayFast.packedGroup 6 0x352141d30500460a060c9818f031242548ea8195246509fe66495c484cf41b4838819f04fd097e98a92f9033e4c12103d2d1033e4b1a0ffd305040e4be2004d1f1001107960f281fe844b4ac422492d082d72ddc11240d784be099a05bd06b031a46c200ac5f30c2202dc32284f70c9a043c0b580d7002909fe83592ed038a4bc213ec1ed03f22ed213dc5ef119107760eb81dd1ba109e69a29363035242d213ad02b236606a48d842738046064c0c790892396010c49e424d849a426a134c2692581035606a933484e34bfc0d492f284371f1c1b0868f0f1a086a133c26726590936126932e84db456429d4269a0ca06a49644267a69606a484c4265a46e061c84c425f84be06640dd908084bf4c840e6908c83c748f40c390a0812f1e1c04b806283ab07540f181ef16cd096681981b7205d095612c8255039a07248384259a5de41bc0fa930684ab41ac0b792f084a348d40e69222849b06a40e6934c824f167409341518b3a549a093c15127fe05c436784d72a4e049c02e42458fde0d4a120c831190d08fe0d4922a806b00d45a04239a44648b40d49048846b08d40cc81bb210d08d684a81cd2651051e0a3934f213a06a49984233839207d484e4231a6ce0734851422f839207d484c4205a12607d499341fba1664d840d49342828f051c99281bb2105051e0e681fa8267064c84d411d82662dec3718146821304240c681812095042610291a0817312c4051849281672fac08e80b19a8a047c5d140ab81662dea00ec01d08ee19dc019886b0cf61a6c04181dd2142427484c810901122004055865f066e103c5d1401d82fe007434d81f9013e14dc189886b126202c405c422b87925102112c225116a0db2103c1a920f105ce98392ef033e4bea09bc19f20d9035685081a926a502a601180a9006e122406a40a9806e02a46a680d4815300dc06a80a915b210049018fed026d02a642b8b4101222ab459f86e10152398441480f08153024455680a9167e215c5a086e107fa252c44a95f515d60c1ca6540d58122035209bc177073a10bc3088eb0824f19a403140cf80461c2c9ca8127168608a47f680dd026e518441480ce826f1cc406d91930ade5182093c81301e32d0c0b98037024e04dc27580f12c6e1c64011846d040e17bcab985930a2e034ca818b1703ce2aec6328acf0dc2178c41b83ed274104de07880cd05761fa4a5e808508b103c6078812781aa13ac11440f1824e04dc1438177004654043f2809109e208ac56c80db0e62146c56280f122a22cfc3708b4084570d7c3e7860f28d214c418982e882e72d0c01b843d0c2e494c0e99273024e1fe401185ef050e167406381790b020e74aec926d08e6045c08a84d702e508a60119395297905ce3f48172844f1bd48ac41e58072538a069c0d303ca0bec56a42218662476a05cc7810cbe02e210fc0630b2656da10ed0850332424a10cd33326a206a484f41fba122066484e40af8082011405741f783f607da10bcda500d2366210ac5910969084e2248dac84130034adb4201988220a461f41398272080416082bd240908068a582bf22a504e68ff920f058a453207bc20101ee20c409c42019c161a1c6db41db8b261674aa641298ade2cfa081c12912a103c60ed8566819700f456d8678813b0224065810301e24062012c0250b1a02720fec1b7033e4cc20fdc1e703b62eda0fbcc4703e62d9202ac4ad00a907d6254805483bb147402a41d78a5201520e6c4a700a907262528054838b128c02a41bb894201520dbc49f00a906a624e8054833f126c02a4199893201520bec48300a905be255805482c71aac02a40d188a2034208cd6a70231026e342809a82c307ec0fb4059896e0162058d5ad01610576093817c82b305fc7314153833206ea086c76d021904be324812e828b15f436540279afe009a09ec5f3289a010c9d741398d0e381a09bc6910fca0dba093c58b0b3e0b9c56082e70072084a091c12322fe03a484b412382064072082c6912c3a0dba07ec5930c4a188ca0340d983f2067a04ad6a70b1604940bb408381060152048c023012214c459f858b10c2145401180910a062e745a08829272a2b6437096a7158a04141ac809d02ee054c92340918b160244082886106b214547f580492d4e13ac04e81770b3a164c562805506b2054c04a828d116e1f9cadb80fc812b054c3df923b249602543a58158812b256c43b80f103910246b53840301221cc4afb8b3e81235a9c5628861020a0d6401193952d4e17cc0d48b3f15b2025427f8c2b01b62bac04e817716820bbc06c81530392024457d83ad229d04160928b0c81f304e409b40df824e1d74100875d0e8e1d4c97240d383ca2c7a068c15d1981015e3cc8056818b063c0c4919e818701bc8b3945b02e9026604c8054800b06740a68004817f19cca4640bd82fe07d2059c11d023e3262056d1bd031a41da00ad3a503a616040568015092902b61ce8597017902660b0964b20d612849764075825256da031c4d500c60152013c7ff004e1cec029406988d6015602a8d8f00d22c9c03a81ed178d023eaf98052810f58ac240407580ea5a9cb01407d82e21b3c3ef407580aa363a035c5a1050e17cc30787f9087a167c0e684d90b01015602a85a1276d015e32f8b988097549c3218641009500d63ff873b004e1684af987ff0e76))) (q (ReplayFast.packedGroup 6 0x47c48f2913d031e4c4c12e80fb25c103ce0c0818923ca4c4cb55825d00da4b84077918a81c7011caa6943b0ab649040c091e4805f4d6c0bf80e326da066499d8047005e490449e918b03124c4c079825d25c100be071936d033200bc99d40e3801605fc071933b044649040ca806f287647948f88045031e44f4149928f262606cc145825d03be2dea111c1810312479498996ab0496097412b806d25524b8494782232315038e0bf8047287624f4920918b030206248f293130ab6097407180ef011a44121a1d231032a474a1a0d227032a471a19fc3d7079e11540ac433d80ba0cee066872e843b4d1c9b281a92171086610c821d039a06ec99343398d2619a4ac180c9282d0cce4008dfc866307140db9030865f4d740b7909486430c8419793630e924b42197c75f0e8a4b32190d35725961d349ae431f86420c7418f420b841609dc2a78300865b4d540d490a2865703349ef43278892085a190c321063a4b72190c31d27021d349be431f863e4e1c3a492e8863f1d7c3a292e4863b0c7418f873d0eaa4baa18fc31d27061d0c971431d8e7e1d643a892de8637457c1804319827600ca188c00300450c3e17d935d265207d484a423b84760a6a182c5cf0b9a0c12066c2bf019a56e217dc2fb033e0714843430b827604442e785cd01fa457c05343058aa22152181c3d707ba06b408887e72ce205da180c5d500030f4400042fba15606a499e42f997ca1efc5d541d980d230da0dcd229033248f205cc5eb017104760dc802281f303e40ec811c85ef063c81842f3a3ae063c98341fd83fa0bcc0e4819926b10bce99281b726710b9e17391d685e3487c177c1b724450bb6823904303924122119d0a70466420a0fed36b03fa4d3a175d35126da067c99942e5835a0a5c0e9807904c610e449d82cc84e7008c0c782e504e50ba61d2859685cf472c172c19f238509ee901842b273108de18a941c844308dc110404984f6012205cc0b90091005600a804885c315ec0244127824e01220a8c15100910b6e240804883b7076c0244227844e0122035c06b0091025604a8048827b04f402440c38186012207ec0fd00910b569ff80488597526402442c9aa8a0122051c0a3009101de03b804880b30164024415d82ba0122163c4850091066e0cd80488143028402440c981920122066c0cd00910b163268048858755cc02442c1890e012215fc39100910af61e080488577456402442b589120122158d5d900910a1e1438048855f0d7c02442ad86ae0122155c39300910aa67f58048854f3534024405f80be0122152c2db00910a8e5fd804885433a24024429f8982012214ec51500910a6ea288048852f55840244293a89a0122148c4f1009109f6306804884ef188c02442418b060122116c595009108962c68048841717b402442078c220122100c5310091079631380488397189402441c38be601220e0c5ef0091057e1038225033e0a8a09dc593009104ae02485ef0d261afc9c88732817b01242f7869302bd024604880bd213e072485440bd83ea07349b64091a67642140b79332804b06dc0e2909e800716840244001809204ec04880250b42164c0a0819d000600041f183d92af604ac29880230e6a12f405e8e5b0cbe09f2095c7f70ff204ac408413b809200942d0819d07b20704abd80030fee1fe409d41c18092024401285a10b2605040ce83d90a62361c01180831c3a02f60fc80bc833b16740244091804a00041ec83df2c0a0d5402485a10b2633242ce80030fee1fe4048813b9022000c095c7f70ff207a2048c0492d5616742c585a10a62072c938819d0045009602483e307b216fc0e09393004a58cc09d812b0b161674001808d012258140f285310396070cac496b7033b50840ce41c38762070c32541e5809258cc2df93930256162c100859d03c9080602485c707b2193c0e9925302f1079600187f70ff206960f08084812301243fb87f901220792012c0490b2601242ce80490b7e4e4c01281430b16508402485bf038202341ec9393004a050cb5581a5006e115a0d2c04900061fdc3fc81a5033a07960118b430a62202a0cec083033906963fe83df0b9a01fa0cece371c7e067c719411985920122088c58b009103fea90804881cb023c34840a58d8614da047c1f90fa1021e910922b033e48d2042c08501fe314a042c0e50482069203ec7cd2d19014e0cc90448093023c0f24039861208b43758276806f00dc01c809103c200dc01c809100a6044427596a7009204940bb830706de0c4c06e819d04164922024c313006e00e408c8111010a0c1c186809100a60dbc7f5851500920294275808708065a9c9018095076e08d4100807d127a03740ce91530b261d9c1f48c6480fb08d4820859318ca0a4c14882970fc601f4827904b0ea2200464142978fe249a43cd8c0f190e32142f1875a85271f9c124905106c240fa10fc7ef043d08061008d78852342ac8248235829e0804098421fa0a6062483c41198b3a00da088c58b006d00e601280378072044401b4087810e023a088c1e10231021e04380250121021e2ce808280a7009c11a831300a600949f482912bde140c3e5962d0bfa100c40681110aba021c30685c30dea599433881430b3a01fca1095c5043d0a4611a831300a60094154428f83c2067211ac40308b217f48c740d5846a) (q (ReplayFast.packedGroup 6 0xcbc07681bb215503be9b79353038a4282076c1b7065d03a6837906d036e41c2073c03d01af081c0f240c5818a05ca03cc07904d10316062819903924bf2062d2f1036e4bb2051c1c103c901e603c8199039a418a03cd06103764afa032c2f300864c1c1798189296248d2018c2f720dd002e0c681932369001e01880070016035c09d89310382228c0268f6b03c900c600580070062423484c81b7214500c6018816f03764d52018d367038a4d2a005c00701ce002c01880ef00f20194051802280cb140403280f5225101960e280f5227500ee00081cb04ee49c4028855b0a0213cc03283010c7600ec08982250a8501e60e5827701ce05fc0c6807924e2156c28084f300760c02051c1cb04ee0894116847708f218ec31c800f002213742a1830080f347840e291ce8063000c018800703f6002c36180790146044401640a38fd609b203cc1930fde09c202dc02304022082018c66d2b1e002c45c81110276000c3f787eb08ee119c15d82010152208407a9144805b02a4410400b801600b41008310805b00b4851800701de002c85981cb04ee390c07385370a0213cc27e85d500062cfc0f5875f006241a4a358f2708b900b600590b30fde41cc2248003022202a458b400b805a428c3f7805b005a428c0e590b320e611248568007211a04443f587e7020a42bc00582bf02fa205410d8daf20ba092422c405b805a428c0e5827701ce1dcc34987ef0d8241cc09d87e70312412c0189667067900b600380e70d5203bc016820124e2042409d8059839609dc23c8477001e18ec31c84d109ba0c02016c02d03d6001c35480ef02fe072c13b8e4301ce14dc28084f309fa175401d903505261eba016c0070d5203bc0bf81cb04ee390c073802d0a6e140427984fd0baa00c4084803b80a2044c9d789d48063457c0a2832a805b001c35480ef211a1a0c39d8201091e49c41429057206a42bc32e803b066e534a015c53728c2140414e9502800f039c00380c5005609dc0e5802d2146390c23888b705ca002c00180310212016c02c8201022204ec025405b839649fc92d8019001a0904166813f0b824eba02cd0b300b242b40f5881503c23212018c0c5000e00ac01690a30046080459f81eb0222496a016c47103ea3f540e5827701d203d48c4913b00f20b94a59402b818a001c1178230800f028c003802b0062041c02d9551254e039c09c8471116e48fc005836700ce221c444887b2a3e03b42b2827d0ada09044f185070ae6478489d928918aa00b432a86370422507c194814281db039c07d936704c603b48c4405b80b6041e0039337018b04445fa40a3800e028c99b8bf52a4a0312051c47b01460034a0f8637048211da015cfd51f2e19b401540c5844a0314011405b8cda2fd4a13800d048256da003c007006342040888152800f05bc003803100b611ec07380fb025a156c8ec818308e248da02dc03102de039c2bc805b01f6099202dd271021100c60b780e7020e03ec09c81530aca09042bb85790ae6002c91b8089175e554402d865d25460d9c0338887111221eca8f821113c6056c19491d9021600c20a9c13b025b508409695268273089411682a1284204b631b8208820f008c116821481f7072c13b84f304160c042b680f3a842549c00c868a800f05bc996934301e611c491280fb00460804aa888b7167e4a6c005874506ce019c99f88892ba6496ca8f91790aca071c00340fb844a098c074917881e711c406240ef81de4cdc84081c5264103be19681f5033e4232068c17f05c60c7c0f094612a06307c16c8299027208d419140c5a44a061c84040b9899600ca039c19d0046064c0c4902500e6466c079919d039602e439a86ad2d6d02e6011818903264094039919b01720984062819f0632466205cd0cd01f64652039c02303260624812838500e622148d280b9233a12ec8f8827723460a4c86691a7103e205422480d126be227205cc0230312064c81280b901de072409680c4817301cc02380b881e706dc0cc80c5099a4662077c1892331038e0c482b924d5026e04d81b70392470204dd1cd03324712017c2592061007604d801d005e05fc071819f01e64c0c12e92cf01de45f449e804101f644aa079c189031e0d0a071c17f01c64bdc0c4818f0681038e12e92c501de45ec49e804101f6448204dc01d008e00bc0bf80e301e65234aa686550016041c9a8875302a64c0ca1d8093246201c404d92a082a7011c12e92cf01de24f48be4107803a011c0bf80e3005e06dc083930d02a624f48c24107808e0624083415384ba03bc96c40f3805e038c2ad80f3003a011c0c08153036e50ec9184153808e041ea1d923a81e7474c0db91dc81c70074023802f039650ec09d817f008e24f414b80930032131c005808d00664ebc10085b501c61d44a3040e3a3de0604925401d805e009400e8205033e07148424025804a424c0b79350803b04ec00e8083212500761b8800b0ae602340e28e4f1c9a42e480a90590ea20a2c071805120760a4c0c081b320a22dec0798107003903ce0288277039613cc10085d50ae205b418283db0e1d038e1b8800b038a42e43a8890508f242dc15d8201066500be0bf935b005e42a40d481bb26764db40e58187031a49048f281530ab60144087808d275d00be017935b02fe038c99d819905d603cc920806f032a) (ReplayFast.packedGroup 6 0x28e8da91b1033246ca010c0a3033a00c403187eb0132000c0118009022204ec074800b03ba02d41438027021a1c4c099802101b1009e001813b004e59040a040e980621b0c03140b58b2e05dc160946c81470674018806301aa1fac0a3800710020aec04c8009042502563f387eb048a1324121822a810b1b0c0ee408381d2411203ac0ef245a05bc9154059844234aa024c0f110622cfa018c03100120674001813b0092023401d829300b252f200dc001039609dc01e95b708f218ec279801a80b3012400081cb04ee00c40ce8111027601d421a81d30536020c02c84f30225020e00081cb04ee067409d88a3126213cc2d485d5025e457a03ac04904ee06740888003027601d404288a280eb000c0ce804904ee01d402382b680eb067409d85730222000c135826f00ea020c14b85972bca0422041c19d02761e3c3f885a9120901d616882aa8093000c08880750092081c04180858b2e07440e984390b51020e09d80030222067401880750092081c04181190ae60024adb954d08f218dc15a8085012a494c4708155046d0256049826b04de5044168823a810b070431d820709f2141c2c0915f0a8610e4b4c81d0809301d41038083033a04ec0244083833a04ec0518930809301240238435053615cc3dd85a88093553423c82bd058a012203ac13b033a004c02695b70c7218dcaa688a303860b0c14a80090222000c03a872f01060684a814083834a00b203ac04d2b6e18e431b954d114601d401bc0370efd01360268051052500de18487388027000c0094033904205340424031800606ac0d68013a97a00260ce8111027600c40968083001200cc009819d006e03ea041c031022206745fa403780620024019801300060444054819d027600dc02f80270fd609540c2818b01060f9481681c92065020e0a19420806f00c422c8313001200cc153801300060444054819d02760dbc04a8131010600dc0eb83e52142332409c94d1052102560ce8111006204ec0b580b480631164189800900660a9c0098003022202a40ce813b0062035403187eb0fce017c157821906de02540298139024a0a22029c053244208fc823405380a606ec0e6921e812b02641f2809501d60644029409583160252018c4590626002401982a70026000c08880a9033a04ec2b980310fd61f9c45c824500be0abc15483e5066a0dbc05880eb027210ac35240eba33606ec8124031833a04ec2b980090066004c0018111015200c4028955b2b6e1fc4075812505320a32075c141293e0ffc7e240e78ec61d3412640958ad20614817403f812a039c91c919d2442022491d878d0a8e00fa073c0b10332466204ad22b0162466a032c1b92465002622c8065033a000c0198013022202a409d8313060e0984073800902fa06f404a400983860022073c037022206740018261027609fc0de80330026000c08880a9033a04ec434948d013603140c28145010e032e0e481992459019601980648163075c0b640958282026c062816d030a075c043406588b2091c0ad40338026000c08880a9033a04ec04a80b1024205040658207054610bc22c81e52bfa11540e081dd07960e040198b8f04c203141398064819700f4a1d40b180060254009819d022204ec0cd95fd0242050400581c103ca081c0bb87cb24061004065812701ce1442009c459060e004a055c16d01621b8405540138006004c04a813b02420504088819d01d611c422c80a902ae579412487f101ea04dc48285a9054503d60ce80b3031e063407a855482af116418680030026025409d8121028204440ce80eb2bfa00040e582770152055c0b9803d02ee1f2c13d87e704d60a9416780b3000e083c0b686e1016105ce0d682a3085e1364b4c85810baa582c13d4157abfa067429b41218222000c1d487db02ed03ae22c83070241004e98d819d2bfa14dc0e58003022202a409d801301d60a6416982910f9e58540a095831d0a5a8420080a7291a05ec28940eb80261f8c02f8111033a0a9c22c95fd0396000c054813b02e6094c1238cc702b6055c07580098552100c0a1800880270a9c22c95fd0006044405482af02e6091c0ad801282e7037414782f4802757f415780dd033a14dc15384590002072c13b8003022202a41308247037a1fc4353801302ae03ac0d582a9053a13dc3c880fc81d711640ce8003061a098409d827f01d5055e06e818f03020a3c90d40eb82220674001817b054e57f40e58277015205cc0be80eb055e03740ab40eb854e57f40bf80eb22b6055e14791bb0312468a075d4690522055c07582dc82ff3a14148828c82fb044409d948d2a9e18ec31b8e850fe20a443ef41738e2601cc07c91b882b70c5c901412184ee50ec1c0800f007a10ac75840b3814e11c413a8193206640b40cf902e816302c419481210165054e1778086828b026c0e7818505e104fe826818d234504e60a68234806300c40174137807a05dc1bb8109920a1fc2018c03107ca060c0c881bb242903a682481b7208d00c601780e907ca061482481b7208900be0178109239a06ec8eb400b80460774005803081cf076c28280e682271754085c855028a1fc2084c02f066205bc8e54025804a4db485481bb26b5041e17c8bec8137026c17340fb85da09440fa816f2441014e029904281eb04dc83540ef8376071491a40ed81de)))) (q (q (ReplayFast.packedGroup 6 0xa1c01986c3049202f403c844701ce36aa019c287033a00c4088800f17ea001400b80d50fce1fac00581c100061b0c36086bb060600cc01f85450b86079201fc00f0fd6002c004805d044e0692019c0e10016070409d8207086a01f48af969500b9005e007800b00620674088800300de50ec1c091f1007a10d412786c10d760b5403e84e8800b04440ce800f17ea00c4001813b002e00cc021800500aa060405140058062003c00b819d00061b0c00587e70d82014c05e813b0066010c127837f04b60024088869117ea1fac002803f030a053c0388057239615a48ee4057833235f48e891d5102a474a002c031001e005c0ce80030d86002c3f386c100a602f409d80330086093c130811117ea1fac00482c12c820f1c05d82e3000a113402b4053819204ac15f404382865712019c00f0fce005c0ce8003049e0dfc35d86c10d86096c130811117ea1fac0058031001204ec26f82451e1a284449e827f05620b7c0d58409017a3adc02e8587089a022c0c48056800b0614019800523d5005e088819d001e2fd4018805303120262007c031033a003c031847101f6016400b4039905a219200bc19d022200c4007800301e2204c0318b7723ce02441bf8878801f005c0078031033a04440de8021018a06540744017800604440de8009162e003c018819d004201bc001819523e20a4ca67400f802e01b4001800f0292002414b9500802f000c0ce91f1001600c40cd82d4801f00c40ce8111037a0624062400b8062067408880030046003c01c80170086072c00581bd00b3062412a404380b209dc021800f0006008c004819d022204ec0ac804a80b3035c01c8017033a04440078003004600248f38b7706fe0392019c03301ed010e000811880730674238800e80170674088800f282a065c001813b0386072c66486c30015005e0888017033a2fd40074017801e000c0118031033a044409d801701f609dc0e58001067e012a00bc00f022206f2007c03100120674007801700721f9c021805300ca0154224826100b2488490492270ec61b0c127837f24020d846b04059833a005c00780310086019402a84490012067409d821680af483490581992411015690b92150332484a021c039002e003c00180230012044402b8055008601640ea87e70fd600c40ce814d029e01c401381ef16da2d7c143837f00d22dba02cc04300aa00e43f3800f0006008c018813b00e601c402c8e45028101ce00481110d21010e004811100861a42034c82d00e5010e0018023033a04ec0a6814f008601640ec8c6480b300e40ce80310006008c00b87e700d20b1c02c4069813208640c58569010a422202cc0390c5a000c011814f00aa1fac00b800f033a04ec12d86c304fe0774ab5847f011201646918d2510523502021c0030046053402b80390fce1fac00b800f00620dfc17f82c90086081c11e40438006008c0ce811102763194034804300e5015602b80390fce1fac00b800f0006008c0188009033a044409d82c12c821a440a68c6500aa01a40a5804306fe01ce12780d480ab00e400b82c10276000c011811100121a440a68c650fd659043f3800f00620674039814b18c2178c02a407380621f9c08880090d220b0409d814d18ca053c0ce85e100aa30e2038c0710ad24bb40c291c080e34bdc0c291c680ab14fc354837f05fe01c42a588e911b2093c04c8219031615a402a4071823603fa02bc0170006008c004811100ae0b04348814d188d015e001819d0062008c007801700721fac02b80710fd600c4004819d000604ec08d8185013e55ac04c40718046081c0d681890232066c0e980990146080c12d8a1080af00e43f387eb002e003c0018023006200240ce813b00ae05343e88c6516c2311414382ff0a7e047c0d385e900d2314c164854b0fea181c62888e311d60ff42db886f031206d427092ee80af000c011800902220752021c14b18c20a1c4168c628043021c06580208073005c0ce8031018a003c0018023001204ec0c480650892085c010c153243d005e02b800f006206740108039002e484c0cf9218802f00e40108057033a14dc0018023006206040c38043002e099a021d1b7033e46c200bc19d000604ec00b40398042015c0ce8537001e000c011803102764bf490a92ed03ea0604836801723650086001819d0062003c02b80210012008c09d8193089206240c7803900e5005eb55827f0086005c00c80710286029409e40398046085c82181e12d56311c03682968043008c12f8283031248a40cf9242801f002401080030046056400781cb033a14dc3618095021e0674088800300f605d40bc8435007224ec14d407b800604ec00b800d00f633240a193c1014b1084060400f8042003c0048003004600c40ce813b014a063c0c9903d064e40b2052c021001e000c011819d006202943f580ad001209d409d80b70a8e07e46d240a5816606340c78266801f067408880032876003c008803d018606b402b80951e26591c29b86130dcd025600081cb04ee044409d810b0601015e0ce80a48043000c0118031033a0444010806f28760e040ca91f1008a00f421a8293016203a43f587e704c21b0c04a824f03ba0dec04480b5015e088402b90d481d3063c04d40b58006063c01140b1833a000c01880090276031405182610d8602540588445013d) (q (ReplayFast.packedGroup 6 0x44400181f124a60e9400a82e0806700143f7819d061e044400180330152004405094bc8067007c00287ed0fd21fbc0ce8111000604ec00e8033297a0fe41d28691007600f401a811f03f22f0c3df8ba4806b00d40d481c5238900f601e91cd205e07d48e0403d831a42442a3907a807707b40834033876e0012018c031041a00cc0c0902e806b40cc0cf902c804f00140888003035a06aca5e80a9074205dc75f401f800a1fb43f7819d0222000c09d8027003e0c3c0088035035605641d68140806b00143f7819d0006007c18781110fda009c1b787e902760ec41d283b70282050c02d9435003a00c40198187029e422c83d803503f21c5a01ac0050fda009c000819d022208049ca8d790ea2001c27a86cf01f900ce916904503ea487a018c569047207140cf9042803f018401d4017800a0674001813b0762010a008c0a900b5003e0e582770b2e05dcadb8479035a18ec279831a80170e940024009800a067408883a50701001600480050016080413b8011002e07840fc800f28d6311a007c01f000a005c19f800f001607040ce8111000604ec04a84f705260a7c9e08195079200f42cb804f0f76136200fc01703f207b40048bb6802f000c0048b17001600141008011000603c440980dd0222123459f87190276067400480450a2e00c4024841d05fa079c40d895910961da40af82d705562b12008c00f00120014005820104ee00c40ce8003003e005c00880f1167e2c5c2b781e703e60124562803515590046004803303c207b40fc8011188e2edc0358dae80670024002800b0402007c00b8003102600cc008c19d0012001400f800f04ee00c400181e103da07e46238bb7002200d6080805305f5007e09d800302220674004800b000a01140078201006200d401f805700b2017400f805520d901660ce80050276000c08880090016011402c833f001e1cfc3a292fd26aa062427a809524590176005800504020024001950303f2031c6e04055833a001409d8003022200240058045006208040078035007e015c02c8277102600cc00f92fd0e8a51eca8181f900aa2efa00fc00302220674018800500160804007813b0012011401a803f00ae007c02cc2812609015e09d800302220674004800b000a0114100827701e22cfc2b78b1703ce07cc0248ac5155a425402ac10100a7065403b403f800604440ce8031000a002c007813b00120114040830f003e4bf40fa92ec806b00fc01a4045800209dc0e0847105ca5084a9394bd0032003432181ab275e150c27b8300807f4d5c0fa9322806b00d401f9357211e4c042248053245e0654a1d91d1008a063c946927a80a74d5c0c48b3f0642058c12380e3253d00fe5bb81bd08e2549c82f9075209a19f422480e2806b4d8c0de90b4802f003c018819d002e007c9c1819f2689007e00480030892004458b4017a622067c97a40118016001410080091b5607840f68c47176e031cb158166801f0024002800b0402000c3f587e7001e0afc0088035002e00cc00f907508922c5c6d78dab031e20a481b80271b59007e0018009000a002c10087e7001e0afc0088033006a04440ce8bf50062007c980844903262c7c43e80f0803f06a497a844903262c5a00bc0170022067400186e7003e0a5a01ac0110fce003c15f8111033a002c0028bf500121a441008031000600cc9b18279003e49242b4938c8067036409480f0803f005c008800b033a044400186e70066030a00bc0110fce003c15f800b000a00240018013840252f4b159395062a113401f80db22e24bac147873080231f9c0078111033a002c00287eb04ee00240018011064a04bc0098101006a014c00f81f72c56005a029c00504ee000c08887eb0fce0044192800b040204bc0098101001e0afc00494bd2c5600fe0d2805a806b098412783c705c5004e0bb82ad02f10046002800b0006002401a80110026135c01f8053299e2c5a029c1ed03f22eda00bc7e7001e0afc088819d000a2fd401880090006005a01fc29f079601fa00fc111033a2fd4018821f032607fa008c7e7001e0afc088819d001600145fa8201000209dc0188009000604ec2e585cf22be150c07e801f002200641498093014e03c459f887d043a52f40b48878806b1f9c00782bf02220674005800517ea1fac00080310012000c09d850309ee0aec01a801384ee070401f400f80160014100827703820024001869300261cbc26b800f007f398c180400f80160704018819d000a080419c869300261cbc26b851327be0374007811117ea1f9c0048001000604ec01ac5cf22be150c07e86a1003247c4053801780b621e410e4013833a002c002820106721b0434987e704ee07040188111000604ec40980c905620334078873307ae135cb3385130616150c00c91f0801f1a4c3f387eb00160014100819d04da089c19d81be800b00240018005162e00240888003000a03c40ce800f17ea002c0e08031002620b406a82610d86035c59f80cf01a6075c96d40138222000c00280f1102606740078bf50fd6002c0188017167e012405e80d504c2093c09a8013058259041e382e315e1004e00581c101ae004a00bc0030069001600581c102220014001801701ae05da019c6bb0d82038410381ad0382045c08a969500fd005e0ce80310222003c5fa8005002e035404c800b0012) (ReplayFast.packedGroup 5 0x8c0e082cb02a2079492d82070f0e08a4a5e964102e1006600287ef0fda00040ce80190466006c07d81110276007c1d683a100be0a9c1b7814d029e319461f879f1845007e00287ef0002067400d80fb0222018c5bb8027003e5082013c01b003a000400287ef033a044410383f90582074416d81e5012e07040f481dd03c500760ce800500021fbc031801b01f600740ce811116ee00143f6800302760574a108263052e007c1d683a100be0c4c0a1836f0272058200fc0050fd20444001813b0d2252f4047839b099e050c07f401d800a1fbc000819d02221fa4048800301e20e944364019800a1fbc000819d003603ec03187ed0222000c0c380a9004607040f28207297a590492d8111000200143f78063033a098c00c81228037000400287ef00c606742384019800a1fa40ce811100021fbc0318b7701221fb4001813b003a05bc0fa933125324cbc99a87450032006c0c680fb2386004c1d894b0803b196c32c823302de4cc200dc6810d5e524c0334019800a0444001813b015203c41d883a50072068a00ac25d017e1e22009c0050222000c1744011800a04440019156801f01d4041400b83fa0cdc04d40018016067408894210276000c0068019039609dc0008005037a003c0798011060213dc9d78cc90026001c08287ed0576080492d815d08e20b9402280a90742058409c813f0e7e5182008c13b001606740889421000606f40d58010802704ec0018111033a09dc0e58001001606f40079421001a0064079850309ea4ebc18080119992009a007d421001a012c0d881ab035e047466480288017072c00287e9033a000c005825d002e0edc00794bd0d5a0a4c07f96b723e20f241e68201254a0ac406e8012801f0674001800b001209dc08086e7052d002e00081cb04ee00143f7819d0222000c09d801f002215cc1b8808d000e005400d801d004608042798b3f0016003c2c0810128d6055418a831c803b005400d800507f204ec0ce87ed06e20aec13b8111000600741d2800e803b02341498101052e05840f482010b5211e200dc005033a0444001813b0742003c153401582760674046829306e2001c08881cb020a00143f682bb0ae6009c3f487ef0006006ca5e80a9075a0e841578161002a100400e81551b0d00760ce813b0ae60dc40468003000a1fbc3f682bb0222072c08280070526009c00d94bd01520eb41d087e9055e058400a82b31fda00aca24828f0ea2059200ad4bd002a57cc07c4015840200ac09c80ab0ea2467a008c01f039600143f687e90fde06740888003061e00cc15486912c821ab414980ff0022007400a9157006100561e48277000a))) (q (ReplayFast.packedGroup 3 0x1e22003c009000200143f7819d022204ec0058007096a11e449a8013002d001e0058009033a000400287ed0fd21fbc088813b038207941038011001a553415d8007025a04140768025001e061c0a6856921222004636400d801a0144a108017805e0604007400b8012000400287ed0fde067408880030276097405f8047291a02e41258015057607040f282c312a2081c0088105127a0342004c001000a1fb43f7819d0222000c00c801700120ec41db82570036066c01181c1037a0b540f28041040e24f458b809d03ce002c55f401b837a00840c0809a8033007400080050fde018c0cd87ed033a044400180190152) (q (ReplayFast.packedGroup 1 0x40c06f8b3e801700040028003000e008c0e081e5040e03c440981110152067409d80090fda1fbca5e9641009a5534adb812d0c6e18e4076802d006e) (ReplayFast.packedGroup 0 0x13b000600143f780010012001c07888130016097405f948d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38650 : (runProg 6 (evenMask 217) (s38650,get4 s38650 0) p38650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h72 h80 h84 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3169,Z6713,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4366,Z7322,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5213,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),(R (R Z5837 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z141,Z3495,Z6843,Z141⟩,⟨Z1095,(R (R Z4644 u39 39) u103 103),Z7542,Z1095⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6082,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3762,Z6973,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u84 Z1228 84),Z4987,Z7701,(R u84 Z1228 84)⟩,⟨Z1963,(R (R Z5559 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2774,Z6280,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4092 u39 39) u103 103),Z7147,(R u16 Z566 16)⟩,⟨Z1411,Z5100,(R Z7836 u128 128),Z1411⟩,⟨Z2241,Z5696,Z2241,Z2241⟩,⟨(R Z2888 u128 128),(R Z6529 u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3259 u128 128),Z6744,(R u65 Z29 65)⟩,⟨Z934,Z4428,Z7354,Z934⟩,⟨(R u29 Z1565 29),Z5233,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u44 44),Z5968,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3546,(R Z6862 u128 128),(R u65 Z233 65)⟩,⟨Z1132,Z4907,Z7603,Z1132⟩,⟨Z1825,Z5442,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z6122,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z475,Z3826,Z6999,Z475⟩,⟨(R u93 Z1292 93),Z5010,Z7736,(R u93 Z1292 93)⟩,⟨(R u8 Z2045 8),Z5594,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2815,Z6408,Z2815,Z2815⟩⟩,⟨⟨(R u108 Z607 108),Z4138,Z7183,(R u108 Z607 108)⟩,⟨(R u124 Z1446 124),Z5123,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5723,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R Z2967 u60 60),Z6564,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,Z6768,(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),Z4520,Z7386,(R u84 Z1018 84)⟩,⟨Z1606,Z5257,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6010,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3615,Z6891,(R Z296 u72 72)⟩,⟨Z1158,Z4926,Z7644,Z1158⟩,⟨Z1854,Z5480,Z1854,Z1854⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6172,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z508,Z3868,Z7028,Z508⟩,⟨Z1345,(R (R Z5034 u39 39) u103 103),Z7761,Z1345⟩,⟨(R u109 Z2128 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,Z6450,Z2843,Z2843⟩⟩,⟨⟨(R Z721 u80 80),Z4194,Z7248,(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),Z5146,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z5749,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3021 u60 60),Z6606,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3427,Z6819,(R u1 Z99 1)⟩,⟨(R u84 Z1034 84),Z4568,Z7512,(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5283,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6046,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3677,Z6926,(R u8 Z354 8)⟩,⟨Z1196,Z4965,Z7676,Z1196⟩,⟨Z1928,Z5525,Z1928,Z1928⟩,⟨Z2749,Z6224,Z2749,Z2749⟩⟩,⟨⟨Z543,Z4052,Z7089,Z543⟩,⟨Z1369,Z5062,(R Z7790 u128 128),Z1369⟩,⟨Z2182,Z5659,Z2182,Z2182⟩,⟨Z2859,Z6486,Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4252,Z7278,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1496 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z5807,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3080 124),Z6674,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3205 u128 128),Z6721,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4384,Z7333,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5217,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z5859,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z176,Z3503,Z6848,Z176⟩,⟨Z1111,Z4668,Z7552,Z1111⟩,⟨Z1789,Z5418,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6090,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3774,Z6980,(R u8 Z376 8)⟩,⟨(R u84 Z1234 84),Z4992,Z7707,(R u84 Z1234 84)⟩,⟨Z1969,(R (R Z5564 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2778,Z6354,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z571 16),Z4104,Z7158,(R u16 Z571 16)⟩,⟨Z1416,Z5104,Z7846,Z1416⟩,⟨(R u108 Z2272 108),Z5703,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z2892 u128 128),Z6534,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3266,Z6751,(R u65 Z34 65)⟩,⟨(R Z959 u20 20),Z4452,(R Z7361 u128 128),(R Z959 u20 20)⟩,⟨(R u29 Z1569 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z5982,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3568,Z6872,(R u8 Z261 8)⟩,⟨Z1137,Z4911,Z7621,Z1137⟩,⟨Z1834,Z5449,Z1834,Z1834⟩,⟨Z2628,Z6132,Z2628,Z2628⟩⟩,⟨⟨Z488,Z3843,Z7004,Z488⟩,⟨Z1307,Z5014,(R Z7740 u128 128),Z1307⟩,⟨(R u8 Z2049 8),Z5601,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2822,Z6416,Z2822,Z2822⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4148,Z7204,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1450 84),(R (R Z5130 u39 39) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2300 45),(R (R Z5727 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2975 124),Z6572,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,Z6773,(R u65 Z66 65)⟩,⟨(R u84 Z1022 84),Z4528,(R Z7394 u128 128),(R u84 Z1022 84)⟩,⟨(R u16 Z1625 16),Z5261,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2515 113),Z6018,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3633,Z6896,Z300⟩,⟨Z1170,Z4931,Z7652,Z1170⟩,⟨(R u108 Z1858 108),Z5494,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2681,Z6188,Z2681,Z2681⟩⟩,⟨⟨Z512,Z3876,Z7054,Z512⟩,⟨Z1350,Z5040,Z7770,Z1350⟩,⟨(R Z2157 u44 44),Z5638,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2847,Z6458,Z2847,Z2847⟩⟩,⟨⟨Z750,Z4212,(R Z7256 u128 128),Z750⟩,⟨(R u93 Z1484 93),Z5150,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3026 124),Z6614,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3452,Z6824,(R u1 Z103 1)⟩,⟨(R u84 Z1038 84),(R (R Z4590 u39 39) u103 103),Z7517,(R u84 Z1038 84)⟩,⟨Z1712,(R (R Z5287 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6056,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3712,Z6951,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1200,Z4970,(R Z7681 u128 128),Z1200⟩,⟨Z1943,Z5530,Z1943,Z1943⟩,⟨Z2757,Z6238,Z2757,Z2757⟩⟩,⟨⟨Z550,Z4064,Z7099,Z550⟩,⟨Z1383,Z5068,Z7804,Z1383⟩,⟨Z2209,Z5666,Z2209,Z2209⟩,⟨Z2865,(R Z6492 u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4326,(R Z7286 u128 128),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1500,Z5174,Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6681,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,Z6726,(R u65 Z21 65)⟩,⟨(R Z907 u20 20),Z4402,Z7341,(R Z907 u20 20)⟩,⟨(R u93 Z1536 93),Z5222,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),Z5868,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3528,Z6853,(R u84 Z187 84)⟩,⟨Z1118,Z4704,Z7559,Z1118⟩,⟨(R Z1814 u103 103),Z5427,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6098 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3797,Z6984,(R u65 Z440 65)⟩,⟨Z1242,Z4998,Z7719,Z1242⟩,⟨Z1974,Z5572,Z1974,Z1974⟩,⟨Z2783,Z6368,Z2783,Z2783⟩⟩,⟨⟨Z579,Z4116,(R Z7166 u128 128),Z579⟩,⟨(R (R Z1437 u20 20) u60 60),Z5113,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5711,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u113 Z2927 113),Z6546,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3273,Z6756,(R u1 Z38 1)⟩,⟨(R u84 Z970 84),Z4492,Z7368,(R u84 Z970 84)⟩,⟨(R u93 Z1583 93),Z5246,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2499 49),Z5990,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z281,Z3581,Z6876,Z281⟩,⟨Z1143,Z4915,Z7634,Z1143⟩,⟨(R u108 Z1846 108),Z5460,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2651 u20 20),Z6146,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z497,Z3850,Z7011,Z497⟩,⟨Z1321,Z5023,Z7745,Z1321⟩,⟨Z2070,Z5607,Z2070,Z2070⟩,⟨Z2835,Z6428,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4160 u39 39) u103 103),Z7238,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5136,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2305 45),Z5733,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2985 124),Z6584,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,Z6777,(R u65 Z70 65)⟩,⟨(R u84 Z1026 84),Z4538,Z7492,(R u84 Z1026 84)⟩,⟨(R Z1653 u80 80),Z5266,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2519 113),(R Z6026 u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3644,Z6907,Z340⟩,⟨Z1180,Z4936,(R Z7659 u128 128),Z1180⟩,⟨(R u108 Z1862 108),Z5504,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2714 113),Z6200,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z528,Z3880,Z7063,Z528⟩,⟨Z1356,Z5049,Z7774,Z1356⟩,⟨(R u108 Z2165 108),Z5648,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2851,Z6470,Z2851,Z2851⟩⟩,⟨⟨(R Z772 u80 80),Z4228,Z7261,(R Z772 u80 80)⟩,⟨(R u93 Z1488 93),Z5160,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),(R (R Z5792 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3031 124),(R Z6628 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,Z6833,(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4608,Z7525,(R u29 Z1044 29)⟩,⟨Z1735,Z5293,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6064,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3719,Z6961,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1205,Z4977,Z7691,Z1205⟩,⟨Z1950,Z5537,Z1950,Z1950⟩,⟨Z2763,Z6252,Z2763,Z2763⟩⟩,⟨⟨Z557,Z4076,(R Z7117 u128 128),Z557⟩,⟨Z1394,Z5088,Z7808,Z1394⟩,⟨(R u108 Z2219 108),Z5675,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2870,Z6500,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z790 16),Z4336,Z7307,(R u16 Z790 16)⟩,⟨(R u29 Z1504 29),Z5181,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6688 u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3234,Z6734,(R u65 Z25 65)⟩,⟨(R u84 Z923 84),Z4414,Z7347,(R u84 Z923 84)⟩,⟨(R u29 Z1555 29),Z5228,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2433 u103 103),Z5960,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),Z3536,Z6858,(R u65 Z221 65)⟩,⟨Z1124,Z4720,Z7589,Z1124⟩,⟨Z1819,Z5436,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6108,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z3813,Z6992,Z455⟩,⟨(R u29 Z1255 29),Z5005,(R Z7726 u128 128),(R u29 Z1255 29)⟩,⟨Z2041,Z5582,Z2041,Z2041⟩,⟨Z2787,Z6386,Z2787,Z2787⟩⟩,⟨⟨(R u108 Z595 108),Z4124,Z7178,(R u108 Z595 108)⟩,⟨Z1442,Z5118,Z1442,Z1442⟩,⟨(R u108 Z2283 108),(R (R Z5717 u39 39) u103 103),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z2942,Z6554,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3280,Z6761,(R u1 Z42 1)⟩,⟨Z980,Z4512,Z7374,Z980⟩,⟨(R u93 Z1593 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z5998,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3589,(R Z6883 u128 128),Z292⟩,⟨Z1147,Z4920,Z7640,Z1147⟩,⟨Z1850,(R (R Z5465 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u124 Z2659 124),Z6156,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z503,Z3856,(R Z7015 u128 128),Z503⟩,⟨Z1330,(R (R Z5029 u39 39) u103 103),Z7756,Z1330⟩,⟨(R (R Z2080 u72 72) u103 103),Z5618,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2839 u103 103),Z6436,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z715,Z4176,Z7243,Z715⟩,⟨(R u124 Z1458 124),Z5141,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),Z5743,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2991,Z6594,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,Z6804,(R u1 Z89 1)⟩,⟨(R u84 Z1030 84),Z4552,Z7503,(R u84 Z1030 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5278,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2524 49),Z6034,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3656,(R Z6916 u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1190,(R (R Z4958 u39 39) u103 103),Z7665,Z1190⟩,⟨(R u109 Z1906 109),Z5521,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6214,Z2734,Z2734⟩⟩,⟨⟨Z535,Z3884,Z7084,Z535⟩,⟨Z1360,Z5058,Z7784,Z1360⟩,⟨(R u108 Z2176 108),Z5654,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2855,Z6478,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z778 16),Z4240,Z7267,(R u16 Z778 16)⟩,⟨(R u93 Z1492 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z5800,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3035 124),Z6664,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,(R Z6838 u128 128),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),(R (R Z4632 u39 39) u103 103),Z7533,(R u93 Z1082 93)⟩,⟨Z1760,Z5299,Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6072,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3756,Z6966,(R u8 Z366 8)⟩,⟨(R u8 Z1215 8),Z4982,(R Z7696 u128 128),(R u8 Z1215 8)⟩,⟨Z1957,(R (R Z5543 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2770,Z6264,Z2770,Z2770⟩⟩,⟨⟨Z562,Z4084,Z7132,Z562⟩,⟨Z1407,Z5093,(R Z7816 u128 128),Z1407⟩,⟨(R u108 Z2224 108),(R (R Z5683 u39 39) u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2878,Z6516,Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4350,Z7312,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1508 29),Z5188,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6704,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3181,Z6717,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4368,Z7323,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z5853,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3496,Z6845,(R u8 Z159 8)⟩,⟨Z1101,(R (R Z4648 u39 39) u103 103),Z7543,Z1101⟩,⟨Z1774,Z5308,Z1774,Z1774⟩,⟨(R u49 Z2578 49),Z6084,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3763,Z6974,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1229,Z4989,Z7703,Z1229⟩,⟨Z1966,(R (R Z5560 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2775,Z6284,Z2775,Z2775⟩⟩,⟨⟨Z567,Z4094,Z7148,Z567⟩,⟨Z1412,Z5101,(R Z7839 u128 128),Z1412⟩,⟨(R u108 Z2269 108),Z5698,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2889,(R Z6530 u128 128),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3260 u128 128),(R Z6747 u128 128),(R u65 Z30 65)⟩,⟨Z936,Z4430,Z7356,Z936⟩,⟨(R u29 Z1566 29),Z5235,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2466 108),Z5974,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z244,Z3547,Z6869,Z244⟩,⟨Z1133,Z4908,Z7607,Z1133⟩,⟨Z1828,Z5443,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6126,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z478,Z3827,(R Z7000 u128 128),Z478⟩,⟨(R u93 Z1293 93),Z5011,Z7737,(R u93 Z1293 93)⟩,⟨(R u8 Z2046 8),Z5596,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2817,Z6410,Z2817,Z2817⟩⟩,⟨⟨(R u108 Z611 108),Z4140,Z7184,(R u108 Z611 108)⟩,⟨(R u84 Z1447 84),Z5125,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5724,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R Z2968 u60 60),(R Z6566 u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,Z6769,(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),(R (R Z4522 u39 39) u103 103),(R Z7387 u128 128),(R u84 Z1019 84)⟩,⟨(R u16 Z1616 16),Z5258,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3619,Z6892,(R Z297 u72 72)⟩,⟨Z1161,Z4928,Z7646,Z1161⟩,⟨(R u108 Z1855 108),(R (R Z5483 u39 39) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6182,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z509,Z3873,Z7029,Z509⟩,⟨Z1347,(R (R Z5035 u39 39) u103 103),(R Z7762 u128 128),Z1347⟩,⟨Z2133,(R (R Z5631 u39 39) u103 103),Z2133,Z2133⟩,⟨Z2844,Z6452,Z2844,Z2844⟩⟩,⟨⟨Z722,Z4198,Z7249,Z722⟩,⟨(R u29 Z1474 29),Z5147,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z5752,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3022 u60 60),Z6608,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3428,Z6820,(R u1 Z100 1)⟩,⟨(R u84 Z1035 84),Z4576,Z7513,(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5284,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6050,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3707,Z6946,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1197,Z4966,(R Z7677 u128 128),Z1197⟩,⟨Z1936,Z5526,Z1936,Z1936⟩,⟨Z2750,Z6228,Z2750,Z2750⟩⟩,⟨⟨Z544,Z4054,Z7091,Z544⟩,⟨Z1370,Z5064,(R Z7793 u128 128),Z1370⟩,⟨Z2187,Z5661,Z2187,Z2187⟩,⟨Z2860,Z6488,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z783 16),Z4314,Z7279,(R u16 Z783 16)⟩,⟨(R u93 Z1497 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z5809,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6676,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3206 u128 128),Z6722,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4388,Z7334,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),Z5218,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),Z5862,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3505,Z6850,(R u84 Z177 84)⟩,⟨Z1114,Z4670,Z7553,Z1114⟩,⟨(R Z1791 u39 39),Z5422,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),Z6092,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3793,(R Z6981 u128 128),Z406⟩,⟨Z1236,Z4993,Z7709,Z1236⟩,⟨Z1971,(R (R Z5565 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2780,Z6358,Z2780,Z2780⟩⟩,⟨⟨Z573,Z4106,Z7161,Z573⟩,⟨Z1419,(R (R Z5107 u39 39) u103 103),(R Z7848 u128 128),Z1419⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5704,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z2893,Z6536,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z35,Z3267,Z6753,Z35⟩,⟨(R Z960 u20 20),Z4472,Z7362,(R Z960 u20 20)⟩,⟨(R u93 Z1580 93),Z5242,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z5984,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3575,(R Z6873 u128 128),(R u8 Z262 8)⟩,⟨Z1138,Z4912,Z7625,Z1138⟩,⟨Z1837,Z5454,Z1837,Z1837⟩,⟨Z2634,Z6134,Z2634,Z2634⟩⟩,⟨⟨Z491,Z3847,Z7007,Z491⟩,⟨Z1309,Z5017,Z7742,Z1309⟩,⟨(R u8 Z2050 8),Z5603,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2828,Z6418,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4150,Z7206,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,Z5131,Z1451,Z1451⟩,⟨(R u45 Z2301 45),(R (R Z5728 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2976 124),Z6578,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,Z6774,(R u65 Z67 65)⟩,⟨(R u84 Z1023 84),Z4532,(R Z7397 u128 128),(R u84 Z1023 84)⟩,⟨(R u16 Z1626 16),Z5262,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2516 113),Z6020,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3639,(R Z6900 u128 128),(R u8 Z303 8)⟩,⟨Z1172,Z4932,Z7654,Z1172⟩,⟨(R u108 Z1859 108),Z5499,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2682 49),Z6192,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z518,Z3877,Z7055,Z518⟩,⟨Z1353,Z5041,Z7771,Z1353⟩,⟨(R Z2158 u44 44),Z5643,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2848,Z6460,Z2848,Z2848⟩⟩,⟨⟨Z767,Z4220,Z7257,Z767⟩,⟨(R u93 Z1485 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3028 124),Z6616,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,Z6829,(R u1 Z104 1)⟩,⟨(R u84 Z1039 84),(R (R Z4592 u39 39) u103 103),Z7520,(R u84 Z1039 84)⟩,⟨Z1723,(R (R Z5288 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z6058,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3715,Z6953,(R u8 Z359 8)⟩,⟨Z1201,(R (R Z4971 u39 39) u103 103),(R Z7684 u128 128),Z1201⟩,⟨Z1946,Z5531,Z1946,Z1946⟩,⟨Z2758,Z6244,Z2758,Z2758⟩⟩,⟨⟨Z551,Z4066,Z7102,Z551⟩,⟨Z1386,Z5069,Z7805,Z1386⟩,⟨(R Z2212 u44 44),Z5668,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2866,Z6494,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z787 16),Z4328,(R Z7289 u128 128),(R u16 Z787 16)⟩,⟨(R u29 Z1501 29),Z5176,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6682,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,Z6728,(R u65 Z22 65)⟩,⟨(R u84 Z920 84),Z4404,Z7343,(R u84 Z920 84)⟩,⟨Z1552,Z5224,Z1552,Z1552⟩,⟨(R u109 Z2420 109),Z5954,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3530,Z6854,(R Z189 u72 72)⟩,⟨Z1119,Z4708,Z7567,Z1119⟩,⟨Z1815,Z5432,Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R Z6100 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,Z6986,(R u65 Z441 65)⟩,⟨(R u84 Z1245 84),Z5000,Z7721,(R u84 Z1245 84)⟩,⟨Z1975,Z5577,Z1975,Z1975⟩,⟨Z2784,Z6370,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z582 16),Z4118,(R Z7169 u128 128),(R u16 Z582 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5114,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5712,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u113 Z2928 113),Z6548,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3274,Z6758,(R u1 Z39 1)⟩,⟨(R u84 Z971 84),Z4500,(R Z7369 u128 128),(R u84 Z971 84)⟩,⟨(R u93 Z1590 93),Z5247,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2503 49),Z5992,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z282,Z3582,(R Z6877 u128 128),Z282⟩,⟨Z1144,Z4916,Z7635,Z1144⟩,⟨Z1847,Z5462,Z1847,Z1847⟩,⟨(R (R Z2652 u20 20) u60 60),Z6148,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z498,Z3852,Z7012,Z498⟩,⟨Z1322,Z5024,Z7746,Z1322⟩,⟨Z2073,Z5610,Z2073,Z2073⟩,⟨(R Z2836 u103 103),Z6430,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u16 Z682 16),Z4164,Z7239,(R u16 Z682 16)⟩,⟨(R u124 Z1455 124),Z5138,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2306 45),Z5739,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z2986 124),Z6586,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R Z6778 u128 128),(R u65 Z71 65)⟩,⟨(R u84 Z1027 84),Z4546,Z7493,(R u84 Z1027 84)⟩,⟨(R Z1654 u128 128),Z5267,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2521 113),(R Z6028 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,Z3647,Z6908,Z343⟩,⟨Z1181,Z4954,Z7661,Z1181⟩,⟨(R u108 Z1864 108),(R (R Z5513 u39 39) u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2719 113),Z6202,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z3881,Z7064,Z531⟩,⟨Z1357,Z5052,(R Z7775 u128 128),Z1357⟩,⟨(R u108 Z2166 108),Z5649,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2852,Z6472,Z2852,Z2852⟩⟩,⟨⟨(R Z773 u80 80),Z4234,Z7263,(R Z773 u80 80)⟩,⟨(R u93 Z1489 93),Z5161,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),(R (R Z5795 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3032 124),Z6654,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,Z6834,(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),Z4616,Z7528,(R u93 Z1070 93)⟩,⟨Z1736,Z5294,Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6066,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3722,Z6962,(R u8 Z363 8)⟩,⟨(R u8 Z1209 8),Z4978,Z7692,(R u8 Z1209 8)⟩,⟨Z1951,Z5538,Z1951,Z1951⟩,⟨Z2764,Z6256,Z2764,Z2764⟩⟩,⟨⟨Z559,Z4078,Z7120,Z559⟩,⟨Z1396,Z5090,Z7810,Z1396⟩,⟨(R u108 Z2220 108),Z5676,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2872,Z6504,Z2872,Z2872⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4338 u39 39) u103 103),Z7309,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1505 29),Z5182,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6692,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3235,Z6740,(R u65 Z26 65)⟩,⟨(R u84 Z924 84),Z4416,Z7349,(R u84 Z924 84)⟩,⟨(R u29 Z1556 29),Z5229,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z5962,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3538,Z6859,(R u65 Z226 65)⟩,⟨Z1125,Z4732,Z7592,Z1125⟩,⟨Z1821,Z5438,Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6114,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3816,Z6993,Z459⟩,⟨(R u93 Z1281 93),Z5006,(R Z7729 u128 128),(R u93 Z1281 93)⟩,⟨Z2042,Z5589,Z2042,Z2042⟩,⟨Z2796,(R Z6400 u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u108 Z600 108),Z4130,Z7179,(R u108 Z600 108)⟩,⟨(R u124 Z1443 124),(R (R Z5119 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5718,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z2946,Z6556,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3284,Z6762,(R u1 Z43 1)⟩,⟨Z988,Z4514,Z7375,Z988⟩,⟨(R u93 Z1594 93),Z5253,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z6000,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,Z3591,Z6887,Z293⟩,⟨Z1148,Z4922,Z7641,Z1148⟩,⟨Z1851,Z5474,Z1851,Z1851⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6164,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z504,Z3857,Z7022,Z504⟩,⟨Z1336,(R (R Z5030 u39 39) u103 103),Z7757,Z1336⟩,⟨(R (R Z2081 u72 72) u103 103),Z5619,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2840,Z6440,Z2840,Z2840⟩⟩,⟨⟨(R Z718 u80 80),Z4182,Z7244,(R Z718 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5142,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2314 109),Z5745,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z6596,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3413,Z6809,(R u1 Z90 1)⟩,⟨(R u84 Z1031 84),Z4556,Z7504,(R u84 Z1031 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5279,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2525 49),Z6036,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3672,Z6920,(R (R Z350 u72 72) u103 103)⟩,⟨Z1193,Z4961,(R Z7666 u128 128),Z1193⟩,⟨(R u109 Z1917 109),Z5522,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,Z6216,Z2742,Z2742⟩⟩,⟨⟨Z536,Z3885,Z7085,Z536⟩,⟨Z1362,Z5059,Z7785,Z1362⟩,⟨(R u108 Z2177 108),(R (R Z5655 u39 39) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2856,Z6480,Z2856,Z2856⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4246,Z7269,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1493 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z5802,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,Z6668,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z6839,(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),(R (R Z4634 u39 39) u103 103),Z7535,(R u93 Z1083 93)⟩,⟨Z1761,Z5302,Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6078,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3758,(R Z6970 u128 128),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1217 8),(R (R Z4983 u39 39) u103 103),Z7697,(R u8 Z1217 8)⟩,⟨Z1960,(R (R Z5551 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2771,Z6272,Z2771,Z2771⟩⟩,⟨⟨Z563,Z4086,Z7135,Z563⟩,⟨Z1408,(R (R Z5094 u39 39) u103 103),(R Z7817 u128 128),Z1408⟩,⟨(R u108 Z2225 108),(R (R Z5685 u39 39) u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2882,Z6520,Z2882,Z2882⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4352,Z7314,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1509 29),Z5208,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6706 u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3182,Z6718,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4378,Z7328,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),Z5215,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z5855,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3498,Z6846,(R Z165 u20 20)⟩,⟨Z1107,Z4656,Z7544,Z1107⟩,⟨(R Z1786 u39 39),Z5309,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),Z6086,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3765,Z6976,(R u8 Z372 8)⟩,⟨Z1231,Z4990,(R Z7704 u128 128),Z1231⟩,⟨Z1967,(R (R Z5561 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2776,Z6288,Z2776,Z2776⟩⟩,⟨⟨Z568,Z4096,Z7150,Z568⟩,⟨Z1413,Z5102,Z7844,Z1413⟩,⟨(R u108 Z2270 108),Z5700,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z2890 u128 128),(R Z6531 u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3261 u128 128),Z6748,(R u65 Z31 65)⟩,⟨(R Z957 u20 20),Z4432,Z7357,(R Z957 u20 20)⟩,⟨(R u29 Z1567 29),Z5236,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2472 108),Z5978,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z247,Z3564,Z6870,Z247⟩,⟨Z1134,Z4909,(R Z7611 u128 128),Z1134⟩,⟨Z1830,Z5445,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z6128,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z483,Z3829,Z7001,Z483⟩,⟨(R u93 Z1299 93),Z5012,Z7738,(R u93 Z1299 93)⟩,⟨Z2047,Z5597,Z2047,Z2047⟩,⟨Z2818,Z6412,Z2818,Z2818⟩⟩,⟨⟨(R Z612 u80 80),Z4144,Z7186,(R Z612 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5127,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2297 45),(R (R Z5725 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2970 u60 60),(R Z6568 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3326,Z6770,(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),(R (R Z4524 u39 39) u103 103),Z7390,(R u84 Z1020 84)⟩,⟨(R u16 Z1623 16),Z5259,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2513 113),Z6014,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z298,Z3620,Z6893,Z298⟩,⟨Z1167,(R (R Z4929 u39 39) u103 103),Z7650,Z1167⟩,⟨Z1856,(R (R Z5486 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u84 Z2673 84),Z6184,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z510,Z3874,(R Z7030 u128 128),Z510⟩,⟨Z1348,Z5037,(R Z7765 u128 128),Z1348⟩,⟨Z2136,Z5636,Z2136,Z2136⟩,⟨Z2845,Z6454,Z2845,Z2845⟩⟩,⟨⟨Z724,Z4200,Z7251,Z724⟩,⟨(R u29 Z1477 29),Z5148,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z5757,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3023 u60 60),Z6610,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3430,Z6821,(R u1 Z101 1)⟩,⟨(R u84 Z1036 84),Z4584,Z7514,(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5285 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6052,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3708,Z6949,(R u8 Z356 8)⟩,⟨Z1198,Z4967,Z7678,Z1198⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨Z2754,(R Z6230 u128 128),Z2754,Z2754⟩⟩,⟨⟨Z545,Z4056,Z7092,Z545⟩,⟨Z1375,(R (R Z5065 u39 39) u103 103),(R Z7796 u128 128),Z1375⟩,⟨Z2189,Z5662,Z2189,Z2189⟩,⟨Z2862,(R Z6489 u128 128),Z2862,Z2862⟩⟩,⟨⟨(R u16 Z784 16),Z4316,Z7281,(R u16 Z784 16)⟩,⟨(R u93 Z1498 93),Z5172,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z5810,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3082 124),Z6678,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3207 u128 128),Z6723,(R u65 Z19 65)⟩,⟨Z883,(R (R Z4390 u39 39) u103 103),Z7335,Z883⟩,⟨(R u93 Z1534 93),Z5220,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z5864,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3506,Z6851,(R u84 Z181 84)⟩,⟨Z1116,Z4694,Z7554,Z1116⟩,⟨(R Z1812 u103 103),(R (R Z5423 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z6094,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3794,Z6982,(R u1 Z408 1)⟩,⟨(R u84 Z1238 84),(R (R Z4994 u39 39) u103 103),Z7710,(R u84 Z1238 84)⟩,⟨Z1972,Z5567,Z1972,Z1972⟩,⟨Z2781,Z6362,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z576 16),Z4108,(R Z7162 u128 128),(R u16 Z576 16)⟩,⟨Z1425,Z5108,(R Z7851 u128 128),Z1425⟩,⟨(R u108 Z2275 108),Z5707,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u49 Z2895 49),Z6538,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3268,Z6754,(R u1 Z36 1)⟩,⟨(R u84 Z967 84),Z4474,Z7364,(R u84 Z967 84)⟩,⟨(R u93 Z1581 93),Z5243,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z5986,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3577,Z6874,(R u8 Z263 8)⟩,⟨Z1140,(R (R Z4913 u39 39) u103 103),(R Z7629 u128 128),Z1140⟩,⟨(R Z1842 u44 44),(R (R Z5456 u39 39) u103 103),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2649 u60 60),Z6138,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z492,Z3848,(R Z7008 u128 128),Z492⟩,⟨Z1310,(R (R Z5021 u39 39) u103 103),Z7743,Z1310⟩,⟨Z2067,Z5604,Z2067,Z2067⟩,⟨Z2831,Z6420,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4152,Z7207,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1452 124),Z5132,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2302 45),(R (R Z5730 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2983 124),Z6580,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,Z6775,(R u65 Z68 65)⟩,⟨(R u84 Z1024 84),Z4534,Z7489,(R u84 Z1024 84)⟩,⟨Z1628,Z5263,Z1628,Z1628⟩,⟨(R u113 Z2517 113),Z6022,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3641,Z6901,(R u8 Z306 8)⟩,⟨Z1177,Z4933,Z7656,Z1177⟩,⟨Z1860,Z5501,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6194,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z519,Z3878,Z7056,Z519⟩,⟨Z1354,Z5045,Z7772,Z1354⟩,⟨(R Z2159 u44 44),Z5645,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2849,Z6462,Z2849,Z2849⟩⟩,⟨⟨Z768,(R (R Z4222 u39 39) u103 103),Z7259,Z768⟩,⟨(R u93 Z1486 93),Z5158,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),(R (R Z5789 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3029 124),Z6620,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,Z6830,(R u65 Z115 65)⟩,⟨(R u84 Z1040 84),Z4596,Z7522,(R u84 Z1040 84)⟩,⟨Z1733,(R (R Z5290 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z6060,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3716,Z6954,(R u8 Z360 8)⟩,⟨Z1203,Z4972,Z7688,Z1203⟩,⟨Z1947,Z5532,Z1947,Z1947⟩,⟨Z2760,Z6246,Z2760,Z2760⟩⟩,⟨⟨Z555,Z4070,(R Z7106 u128 128),Z555⟩,⟨Z1389,Z5071,Z7806,Z1389⟩,⟨(R u108 Z2217 108),Z5671,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2867,Z6496,Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4332,(R Z7291 u128 128),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1502 29),Z5177,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6683,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3216,Z6729,(R u65 Z23 65)⟩,⟨(R u84 Z921 84),Z4406,Z7344,(R u84 Z921 84)⟩,⟨Z1553,Z5226,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z5956,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3531,(R Z6855 u128 128),Z194⟩,⟨Z1121,Z4716,Z7576,Z1121⟩,⟨(R Z1817 u103 103),Z5433,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z6102,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3800,Z6987,(R u65 Z446 65)⟩,⟨(R Z1251 u72 72),Z5002,(R Z7722 u128 128),(R Z1251 u72 72)⟩,⟨Z1976,Z5579,Z1976,Z1976⟩,⟨Z2785,Z6372,Z2785,Z2785⟩⟩,⟨⟨Z593,Z4120,Z7176,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),Z5116,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 Z2281 108),Z5713,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u113 Z2933 113),Z6550,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3278,Z6759,(R u1 Z40 1)⟩,⟨(R u84 Z972 84),Z4508,Z7371,(R u84 Z972 84)⟩,⟨(R u93 Z1591 93),Z5248,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z5994,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z290,Z3585,(R Z6880 u128 128),Z290⟩,⟨Z1145,Z4917,Z7637,Z1145⟩,⟨Z1848,Z5463,Z1848,Z1848⟩,⟨(R (R Z2653 u20 20) u60 60),Z6150,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z499,Z3854,Z7013,Z499⟩,⟨Z1323,Z5025,(R Z7747 u128 128),Z1323⟩,⟨(R (R Z2078 u72 72) u103 103),Z5611,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2837 u103 103),Z6432,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z696,Z4170,Z7240,Z696⟩,⟨(R u84 Z1456 84),Z5139,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2310 45),Z5741,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z2987 124),Z6588,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z87,Z3357,Z6798,Z87⟩,⟨(R u84 Z1028 84),Z4548,Z7495,(R u84 Z1028 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5269 u39 39) u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2522,Z6030,Z2522,Z2522⟩⟩,⟨⟨(R Z347 u72 72),Z3649,Z6909,(R Z347 u72 72)⟩,⟨Z1182,Z4955,Z7662,Z1182⟩,⟨Z1867,Z5516,Z1867,Z1867⟩,⟨(R u113 Z2720 113),Z6210,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z533,Z3882,Z7082,Z533⟩,⟨Z1358,Z5053,Z7782,Z1358⟩,⟨Z2171,Z5652,Z2171,Z2171⟩,⟨Z2853,Z6474,Z2853,Z2853⟩⟩,⟨⟨(R Z774 u80 80),Z4236,(R Z7264 u128 128),(R Z774 u80 80)⟩,⟨(R u93 Z1490 93),Z5163,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z5796,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3033 124),Z6656,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,Z6835,(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R Z4622 u39 39) u103 103),Z7529,(R u93 Z1076 93)⟩,⟨Z1737,Z5296,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6068,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3724,Z6963,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1210,Z4980,Z7693,Z1210⟩,⟨Z1953,Z5540,Z1953,Z1953⟩,⟨Z2768,Z6260,Z2768,Z2768⟩⟩,⟨⟨Z560,Z4080,Z7123,Z560⟩,⟨Z1402,Z5091,(R Z7811 u128 128),Z1402⟩,⟨(R u108 Z2222 108),Z5679,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2873,Z6512,Z2873,Z2873⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z4340 u39 39) u103 103),Z7310,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1506 29),Z5183,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6696,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3237,Z6742,(R u65 Z27 65)⟩,⟨(R u84 Z925 84),Z4418,(R Z7352 u128 128),(R u84 Z925 84)⟩,⟨(R u29 Z1557 29),Z5230,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2451 16),Z5964,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3539,Z6860,(R u65 Z227 65)⟩,⟨Z1127,Z4904,Z7597,Z1127⟩,⟨Z1822,Z5439,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6118,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z471,Z3818,Z6995,Z471⟩,⟨(R u93 Z1286 93),Z5007,Z7733,(R u93 Z1286 93)⟩,⟨(R u8 Z2043 8),Z5592,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2805,Z6402,Z2805,Z2805⟩⟩,⟨⟨(R u108 Z601 108),Z4132,Z7180,(R u108 Z601 108)⟩,⟨(R u84 Z1444 84),Z5120,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5720,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z2953,Z6560,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,(R Z6763 u128 128),(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),Z4516,(R Z7376 u128 128),(R u84 Z1016 84)⟩,⟨(R u93 Z1595 93),Z5254,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),Z6006,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3594,Z6888,(R Z294 u72 72)⟩,⟨Z1154,Z4923,(R Z7642 u128 128),Z1154⟩,⟨(R u108 Z1852 108),Z5476,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u124 Z2665 124),(R Z6168 u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z506,Z3861,Z7025,Z506⟩,⟨Z1341,(R (R Z5031 u39 39) u103 103),(R Z7758 u128 128),Z1341⟩,⟨(R Z2082 u72 72),Z5621,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2841,Z6444,Z2841,Z2841⟩⟩,⟨⟨(R Z719 u80 80),Z4184,Z7245,(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),Z5143,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z5746,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R Z6598 u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,Z6813,(R u1 Z91 1)⟩,⟨(R u84 Z1032 84),(R (R Z4558 u39 39) u103 103),Z7506,(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5280,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6038,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3674,Z6922,(R (R Z351 u72 72) u103 103)⟩,⟨Z1194,Z4962,Z7673,Z1194⟩,⟨(R Z1920 u103 103),Z5523,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,Z6218,Z2743,Z2743⟩⟩,⟨⟨Z537,Z3886,Z7086,Z537⟩,⟨Z1365,Z5060,(R Z7786 u128 128),Z1365⟩,⟨(R u108 Z2178 108),Z5656,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2857,Z6482,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z780 16),Z4248,Z7270,(R u16 Z780 16)⟩,⟨(R u93 Z1494 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z5803,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3044,(R Z6670 u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,Z6840,(R u65 Z129 65)⟩,⟨(R u93 Z1088 93),(R (R Z4636 u39 39) u103 103),Z7540,(R u93 Z1088 93)⟩,⟨Z1762,Z5303,Z1762,Z1762⟩,⟨Z2575,Z6080,Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3759,Z6971,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u8 Z1221 8),Z4985,Z7699,(R u8 Z1221 8)⟩,⟨Z1961,Z5553,Z1961,Z1961⟩,⟨Z2772,Z6274,Z2772,Z2772⟩⟩,⟨⟨Z564,Z4088,Z7143,Z564⟩,⟨Z1409,Z5097,Z7833,Z1409⟩,⟨Z2231,(R (R Z5686 u39 39) u103 103),Z2231,Z2231⟩,⟨Z2885,Z6524,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z796 16),Z4356,Z7318,(R u16 Z796 16)⟩,⟨(R u29 Z1510 29),Z5209,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6708 u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3183,Z6719,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4380,Z7332,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5216,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z5858,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3500,(R Z6847 u128 128),(R u84 Z175 84)⟩,⟨Z1108,Z4660,(R Z7545 u128 128),Z1108⟩,⟨(R Z1788 u39 39),Z5312,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),Z6088,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3767,Z6977,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u84 Z1232 84),Z4991,Z7706,(R u84 Z1232 84)⟩,⟨Z1968,(R (R Z5562 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2777,(R Z6292 u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u16 Z570 16),Z4102,(R Z7151 u128 128),(R u16 Z570 16)⟩,⟨Z1414,Z5103,(R Z7845 u128 128),Z1414⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5701,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R Z2891 u128 128),(R Z6532 u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,Z6750,(R u65 Z32 65)⟩,⟨(R Z958 u20 20),Z4444,Z7360,(R Z958 u20 20)⟩,⟨(R u29 Z1568 29),Z5238,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5980,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z251 8),Z3566,Z6871,(R u8 Z251 8)⟩,⟨Z1135,Z4910,Z7618,Z1135⟩,⟨Z1831,Z5448,Z1831,Z1831⟩,⟨Z2626,Z6130,Z2626,Z2626⟩⟩,⟨⟨Z486,Z3830,Z7003,Z486⟩,⟨Z1304,(R (R Z5013 u39 39) u103 103),Z7739,Z1304⟩,⟨(R u8 Z2048 8),(R (R Z5600 u39 39) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2820,Z6414,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4146,(R Z7187 u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1449 124),Z5129,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2299 45),(R (R Z5726 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2973 124),Z6570,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z6771,(R u65 Z65 65)⟩,⟨(R u84 Z1021 84),Z4526,(R Z7391 u128 128),(R u84 Z1021 84)⟩,⟨Z1624,(R (R Z5260 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u113 Z2514 113),Z6016,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3632,Z6895,(R Z299 u72 72)⟩,⟨Z1169,Z4930,(R Z7651 u128 128),Z1169⟩,⟨Z1857,Z5489,Z1857,Z1857⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6186,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z511,Z3875,Z7039,Z511⟩,⟨Z1349,Z5038,(R Z7768 u128 128),Z1349⟩,⟨Z2156,Z5637,Z2156,Z2156⟩,⟨Z2846,Z6456,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z729 16),Z4210,Z7255,(R u16 Z729 16)⟩,⟨(R u29 Z1483 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),Z5759,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3024 u60 60),Z6612,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3451,Z6823,(R u1 Z102 1)⟩,⟨(R u84 Z1037 84),Z4588,Z7516,(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5286 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6054,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3710,Z6950,(R u8 Z357 8)⟩,⟨Z1199,Z4968,Z7680,Z1199⟩,⟨Z1940,Z5528,Z1940,Z1940⟩,⟨Z2755,(R Z6232 u128 128),Z2755,Z2755⟩⟩,⟨⟨Z546,Z4062,Z7093,Z546⟩,⟨Z1380,Z5067,Z7803,Z1380⟩,⟨Z2203,(R (R Z5664 u39 39) u103 103),Z2203,Z2203⟩,⟨Z2864,(R Z6490 u128 128),Z2864,Z2864⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4319,Z7285,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1499 93),Z5173,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z5812,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6680,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3208 u128 128),Z6725,(R u65 Z20 65)⟩,⟨(R Z906 u20 20),(R (R Z4392 u39 39) u103 103),Z7339,(R Z906 u20 20)⟩,⟨(R u93 Z1535 93),Z5221,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),Z5865,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3527,Z6852,(R u84 Z183 84)⟩,⟨Z1117,Z4696,Z7555,Z1117⟩,⟨(R Z1813 u103 103),Z5426,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z6096,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3795,Z6983,(R u65 Z434 65)⟩,⟨(R u84 Z1240 84),Z4997,(R Z7711 u128 128),(R u84 Z1240 84)⟩,⟨Z1973,Z5571,Z1973,Z1973⟩,⟨Z2782,Z6366,Z2782,Z2782⟩⟩,⟨⟨(R u16 Z577 16),Z4114,Z7165,(R u16 Z577 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5110,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z5709 u39 39) u103 103),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u113 Z2921 113),Z6540,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3272,Z6755,(R u1 Z37 1)⟩,⟨(R u84 Z969 84),Z4476,Z7366,(R u84 Z969 84)⟩,⟨(R u93 Z1582 93),Z5245,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z5988,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z267,Z3579,Z6875,Z267⟩,⟨Z1142,Z4914,Z7633,Z1142⟩,⟨Z1845,Z5459,Z1845,Z1845⟩,⟨(R (R Z2650 u20 20) u60 60),Z6140,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z496,Z3849,Z7010,Z496⟩,⟨Z1315,Z5022,Z7744,Z1315⟩,⟨Z2068,Z5606,Z2068,Z2068⟩,⟨(R Z2834 u103 103),Z6426,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4156,Z7209,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1453 84),Z5133,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2303 45),(R (R Z5731 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2984 124),Z6582,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,Z6776,(R u65 Z69 65)⟩,⟨(R u84 Z1025 84),Z4536,Z7491,(R u84 Z1025 84)⟩,⟨Z1643,Z5264,Z1643,Z1643⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3642,Z6905,(R u8 Z308 8)⟩,⟨Z1178,Z4935,Z7658,Z1178⟩,⟨(R u108 Z1861 108),Z5502,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2713 113),Z6196,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,Z3879,Z7057,Z522⟩,⟨Z1355,Z5047,Z7773,Z1355⟩,⟨(R u108 Z2164 108),Z5646,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2850,Z6464,Z2850,Z2850⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4224 u39 39) u103 103),Z7260,(R Z771 u80 80)⟩,⟨(R u93 Z1487 93),Z5159,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3030 124),Z6624,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,Z6831,(R u65 Z116 65)⟩,⟨(R u84 Z1041 84),Z4604,Z7523,(R u84 Z1041 84)⟩,⟨Z1734,(R (R Z5291 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z6062,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3718,Z6959,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1204 8),Z4974,Z7689,(R u8 Z1204 8)⟩,⟨Z1948,(R (R Z5534 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2762,Z6248,Z2762,Z2762⟩⟩,⟨⟨Z556,Z4072,Z7110,Z556⟩,⟨Z1390,Z5072,(R Z7807 u128 128),Z1390⟩,⟨(R u108 Z2218 108),Z5674,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2869,Z6498,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z789 16),Z4334,(R Z7292 u128 128),(R u16 Z789 16)⟩,⟨(R u29 Z1503 29),Z5178,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6684,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3233,(R Z6730 u128 128),(R u65 Z24 65)⟩,⟨(R u84 Z922 84),Z4408,Z7345,(R u84 Z922 84)⟩,⟨(R u29 Z1554 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),Z5958,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3533,Z6857,(R u1 Z195 1)⟩,⟨Z1122,Z4718,(R Z7577 u128 128),Z1122⟩,⟨Z1818,Z5434,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6106,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3811,(R Z6991 u128 128),(R u65 Z447 65)⟩,⟨Z1254,(R (R Z5004 u39 39) u103 103),Z7725,Z1254⟩,⟨Z2030,Z5580,Z2030,Z2030⟩,⟨Z2786,Z6382,Z2786,Z2786⟩⟩,⟨⟨Z594,Z4122,Z7177,Z594⟩,⟨Z1440,Z5117,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5716,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u113 Z2934 113),Z6552,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3279,Z6760,(R u1 Z41 1)⟩,⟨Z979,Z4510,Z7372,Z979⟩,⟨(R u93 Z1592 93),Z5249,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z5996,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,Z3586,Z6881,Z291⟩,⟨Z1146,Z4919,Z7638,Z1146⟩,⟨(R u108 Z1849 108),Z5464,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6154,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z502,Z3855,Z7014,Z502⟩,⟨Z1327,Z5027,Z7754,Z1327⟩,⟨(R (R Z2079 u72 72) u103 103),Z5613,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2838 u103 103),Z6434,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z714,Z4172,Z7242,Z714⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5140 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2312 45),Z5742,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2988 124),Z6592,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z6801,Z88⟩,⟨(R u84 Z1029 84),Z4550,(R Z7500 u128 128),(R u84 Z1029 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5271,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2523 49),Z6032,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3651,Z6911,(R (R Z348 u72 72) u103 103)⟩,⟨Z1184,Z4957,Z7663,Z1184⟩,⟨(R u109 Z1905 109),Z5520,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6212,Z2731,Z2731⟩⟩,⟨⟨Z534,Z3883,Z7083,Z534⟩,⟨Z1359,Z5056,Z7783,Z1359⟩,⟨(R u108 Z2175 108),Z5653,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2854,Z6476,Z2854,Z2854⟩⟩,⟨⟨Z776,Z4238,Z7266,Z776⟩,⟨(R u93 Z1491 93),Z5164,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z5797,Z2329,Z2329⟩,⟨(R u124 Z3034 124),Z6660,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,Z6836,(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R (R Z4630 u39 39) u103 103),Z7531,(R u93 Z1077 93)⟩,⟨Z1759,Z5297,Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z6070,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3733,Z6965,(R u8 Z365 8)⟩,⟨(R u8 Z1211 8),Z4981,Z7695,(R u8 Z1211 8)⟩,⟨Z1954,Z5541,Z1954,Z1954⟩,⟨Z2769,Z6262,Z2769,Z2769⟩⟩,⟨⟨Z561,Z4082,Z7129,Z561⟩,⟨Z1406,Z5092,(R Z7814 u128 128),Z1406⟩,⟨(R u108 Z2223 108),(R (R Z5682 u39 39) u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2876,Z6514,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z793 16),Z4344,Z7311,(R u16 Z793 16)⟩,⟨(R u29 Z1507 29),Z5185,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6700 u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3258 u128 128),Z6743,(R u65 Z28 65)⟩,⟨Z926,Z4422,Z7353,Z926⟩,⟨(R u29 Z1564 29),Z5231,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2455 16),Z5966,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,Z6861,(R u65 Z232 65)⟩,⟨Z1131,Z4906,Z7601,Z1131⟩,⟨Z1824,Z5441,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6120,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z472,Z3823,Z6996,Z472⟩,⟨(R u93 Z1287 93),Z5008,Z7735,(R u93 Z1287 93)⟩,⟨Z2044,Z5593,Z2044,Z2044⟩,⟨(R Z2810 u39 39),Z6404,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u108 Z606 108),Z4136,Z7182,(R u108 Z606 108)⟩,⟨Z1445,Z5122,Z1445,Z1445⟩,⟨(R u108 Z2286 108),Z5721,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z2965,Z6562,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,Z6766,(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),Z4518,Z7383,(R u84 Z1017 84)⟩,⟨Z1604,Z5256,Z1604,Z1604⟩,⟨(R u113 Z2510 113),Z6008,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3613,Z6889,(R Z295 u72 72)⟩,⟨Z1155,Z4924,Z7643,Z1155⟩,⟨(R u108 Z1853 108),Z5479,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u84 Z2667 84),Z6170,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z507,Z3866,(R Z7026 u128 128),Z507⟩,⟨Z1343,(R (R Z5032 u39 39) u103 103),Z7759,Z1343⟩,⟨(R u45 Z2084 45),(R (R Z5627 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2842,(R Z6448 u128 128),Z2842,Z2842⟩⟩,⟨⟨(R Z720 u80 80),Z4188,(R Z7247 u128 128),(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),Z5144,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z5748,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3018,(R Z6600 u128 128),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3422,Z6814,(R u1 Z92 1)⟩,⟨(R u84 Z1033 84),(R (R Z4560 u39 39) u103 103),(R Z7511 u128 128),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5281,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6040,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3675,Z6923,(R Z352 u103 103)⟩,⟨Z1195,Z4964,Z7674,Z1195⟩,⟨Z1924,(R (R Z5524 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2748,Z6220,Z2748,Z2748⟩⟩,⟨⟨Z539,Z4050,Z7087,Z539⟩,⟨Z1368,Z5061,Z7789,Z1368⟩,⟨Z2180,Z5658,Z2180,Z2180⟩,⟨Z2858,Z6484,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z781 16),Z4250,(R Z7271 u128 128),(R u16 Z781 16)⟩,⟨(R u93 Z1495 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z5806,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3051,(R Z6672 u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,Z6842,(R u65 Z130 65)⟩,⟨Z1091,(R (R Z4642 u39 39) u103 103),Z7541,Z1091⟩,⟨Z1763,Z5305,Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z6081,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3760,Z6972,(R u8 Z369 8)⟩,⟨(R Z1223 u20 20),Z4986,Z7700,(R Z1223 u20 20)⟩,⟨Z1962,Z5554,Z1962,Z1962⟩,⟨Z2773,Z6276,Z2773,Z2773⟩⟩,⟨⟨Z565,(R (R Z4090 u39 39) u103 103),Z7146,Z565⟩,⟨Z1410,Z5098,Z7835,Z1410⟩,⟨Z2235,Z5688,Z2235,Z2235⟩,⟨(R Z2887 u128 128),Z6528,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4364,Z7320,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1527 93),Z5211,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,(R (R Z5834 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3158,(R Z6712 u128 128),Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38650 ok38650)
