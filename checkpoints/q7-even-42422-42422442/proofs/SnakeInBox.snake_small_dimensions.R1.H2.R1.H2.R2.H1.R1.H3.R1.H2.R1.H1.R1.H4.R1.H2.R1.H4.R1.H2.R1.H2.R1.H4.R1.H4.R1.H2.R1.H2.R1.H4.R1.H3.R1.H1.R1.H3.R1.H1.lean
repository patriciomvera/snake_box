import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s29695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457101795695841518534718) (lf 57349) (lf 57349)) (node (lf 125355869642884) (lf 116561923440716) (lf 125355869642884) (lf 125355869642884)) (node (lf 55531042086981) (lf 1130517866685792292) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 891802890870767652) (lf 15101305045) (lf 15101305045))) (node (node (lf 109960827576452) (lf 3522847) (lf 109960827576452) (lf 109960827576452)) (node (lf 61026184060967) (lf 9371846808334429126708) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 1130534360702631992) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 1098979471933243430) (lf 1892455) (lf 1892455))) (node (node (lf 26939175837705) (lf 3293529) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916265447573) (lf 136354475212896) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432081) (lf 6493884492663606050824) (lf 14027432081) (lf 14027432081)) (lf 16040943791)) (node (node (lf 10256777044239291965446) (lf 7379508356586416799760) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056381) (lf 698140415144149006) (lf 2056381) (lf 2056381)) (node (lf 122609976533143) (lf 8707601870102859120652) (lf 122609976533143) (lf 122609976533143)) (lf 140204310323383))) (node (node (node (lf 2483101701) (lf 3162371) (lf 2483101701) (lf 2483101701)) (node (lf 3825606693) (lf 2031736) (lf 3825606693) (lf 3825606693)) (node (lf 1026937276964839556) (lf 138001997414438) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15101321431) (lf 9002803831672416895012) (lf 15101321431) (lf 15101321431))) (node (node (lf 42334217805837) (lf 3506479) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780697969082510) (lf 117659958689846) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1925323) (lf 1130538759554515012) (lf 1925323) (lf 1925323)) (node (lf 1108016365787996358) (lf 8560226100085774745656) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 9731940489) (lf 3211625) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508503) (lf 137997836402696) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 8560027915313891016712) (lf 16309182611) (lf 16309182611)) (lf 66528305913909)) (node (node (lf 1302683) (lf 138548129792016) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1130533258372415502) (lf 4094074925) (lf 4094074925)) (node (lf 103972048137830297584173128) (lf 675618011981463566) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 8121147449))) (node (node (node (lf 13221798021) (lf 3211529) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 105563719991326) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 1130504673351368752) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 9076680879959936892964) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046280383705464964) (lf 3522881) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524526737) (lf 9298077857433082495048) (lf 97318524526737) (lf 97318524526737)) (node (lf 8117504253868195217548) (lf 1130531063778312272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 9003074076237361938520) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 3162487) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1130533257969762312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007239381) (lf 8707655911099364409352) (lf 134705007239381) (lf 134705007239381)) (lf 136905641074869)) (node (node (lf 86441664369572064459407374) (lf 116559775957036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 1062934734143586324) (lf 4362592311) (lf 4362592311)) (node (lf 1117012018962530504) (lf 8560081961807954444302) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 136905775554745))) (node (node (node (lf 10134610055) (lf 3162391) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 139649520484396) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333810761) (lf 1130537658700693552) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258181) (lf 9076770951952484466724) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956875) (lf 3457357) (lf 9731956875) (lf 9731956875)) (node (lf 16308936883) (lf 9298113888429124780108) (lf 16308936883) (lf 16308936883)) (node (lf 1071971074081079438) (lf 1099005862830047336) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 139104127590605)) (node (node (lf 117110136283269) (lf 94567664025616) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614297269) (lf 1130500272888872972) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426915254343) (lf 9002983960264349253640) (lf 65426915254343) (lf 65426915254343)) (lf 113039213253971786519461942)) (node (node (lf 123158188507292) (lf 117659958689846) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819226783) (lf 1130531059885998102) (lf 12819226783) (lf 12819226783)) (node (lf 2056403) (lf 6789140491931134230550) (lf 2056403) (lf 2056403)) (lf 1007723)))) (node (node (node (node (lf 155655) (lf 9408965512754617893054) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 138552156323916) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940561512800755716) (lf 1044925283906158628) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 14832804045) (lf 1062939679260983332) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033287691) (lf 3227943) (lf 5033287691) (lf 5033287691)) (node (lf 91276186993368266130636814) (lf 9150539922645040398388) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668971721) (lf 891820488761327684) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 1108015258624950310) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035244958226898321416) (lf 3318163) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702322458773) (lf 139654620758136) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 639585916427550728) (lf 123709085556937) (lf 123709085556937)) (lf 1144045712696983726)) (node (node (lf 118209782210711) (lf 105562780467216) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 137998239055886) (lf 2056383) (lf 2056383)) (node (lf 9076798002144061571222) (lf 792710503452688396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9372063017957968363702))) (node (node (node (lf 2483200005) (lf 3227907) (lf 2483200005) (lf 2483200005)) (node (lf 7046897701) (lf 139654620758136) (lf 7046897701) (lf 7046897701)) (node (lf 12027736550504451858438) (lf 138003205521446) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1827031) (lf 7674674287159932289060) (lf 1827031) (lf 1827031))) (node (node (lf 95117487743115) (lf 3359031) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 138550679928886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388872717) (lf 1130522267014070342) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 9002983986652628320312) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940557) (lf 3195245) (lf 14026940557) (lf 14026940557)) (node (lf 93694038668630720082395158) (lf 1130504670667014152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610181) (lf 828737101985267720) (lf 64327403610181) (lf 64327403610181)) (lf 112434676557187077582389300)) (node (node (lf 10478020865789331144716) (lf 105563585773596) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 85222083575828) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509781) (lf 7231862345302922264590) (lf 123709622509781) (lf 123709622509781)) (lf 8121131113))) (node (node (node (lf 1543577607) (lf 3178765) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 138549069316126) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852103) (lf 1130512369932877872) (lf 48933703852103) (lf 48933703852103)) (node (lf 942183) (lf 8707755005684329529380) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 105564995961004) (lf 9298113886230101524552) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 1130538760359821392) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 9076897092324469669996) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 3309943) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1130537656016338952) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 7969822176946659196936) (lf 134704738771093) (lf 134704738771093)) (lf 9298276040563618513108)) (node (node (lf 10671595665) (lf 116559910174766) (lf 10671595665) (lf 10671595665)) (node (lf 4228309039) (lf 1130538756333289492) (lf 4228309039) (lf 4228309039)) (node (lf 1007699) (lf 738671705299648532) (lf 1007699) (lf 1007699)) (lf 136905641238745))) (node (node (node (lf 1122313) (lf 3326231) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 7896107279136445759534) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 1130511270958104632) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 9076843009546522525732) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 3244369) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 138552156323916) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1130534364192292972) (lf 1712209) (lf 1712209)) (lf 1135037413930598604)) (node (node (lf 954862087049461892) (lf 116557896908816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136351858475188) (lf 891797947766325260) (lf 136351858475188) (lf 136351858475188)) (node (lf 65426780905495) (lf 7674485122781442850828) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672243)) (node (node (lf 1351717) (lf 1572928) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 90170355662884) (lf 4362543153) (lf 4362543153)) (node (lf 9224371956932425629850) (lf 7969732112650693017622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2056427)))) (node (node (node (node (lf 1204357) (lf 8523817057) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 1736788) (lf 2617548809) (lf 2617548809)) (node (lf 125907840344261) (lf 1107975678689460260) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832738461) (lf 6789194542823244169252) (lf 14832738461) (lf 14832738461))) (node (node (lf 7453250302387237781643) (lf 3424553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 138550545711156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443769540) (lf 1130522266879852612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986798631) (lf 8560226095687728234544) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956877) (lf 3514795) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 698136016694919176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229187940496) (lf 675614713446580232) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16443662547)) (node (node (lf 963870386419851410) (lf 7822338300747308433424) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1400987) (lf 1130511268139532302) (lf 1400987) (lf 1400987)) (node (lf 1777753) (lf 8707655913298387664908) (lf 1777753) (lf 1777753)) (lf 9372058511608756486326))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 7046832137) (lf 7527172387765978988572) (lf 7046832137) (lf 7046832137)) (node (lf 127008023060679) (lf 138004547862566) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826975) (lf 9002839860469435924516) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835723) (lf 3391803) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477615) (lf 116561118134336) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114897932) (lf 1130533262130511942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542600) (lf 8560181070686570725444) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559497) (lf 3211631) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957911) (lf 1130512367248523272) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 972852292208607240) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028083)) (node (node (lf 10537312397) (lf 1277980) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 828747553519894548) (lf 16980123837) (lf 16980123837)) (node (lf 136904298930391) (lf 8560027918612425900046) (lf 136904298930391) (lf 136904298930391)) (lf 66528306077753))) (node (node (node (lf 2617368583) (lf 3211535) (lf 2617368583) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 109962706092076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964745) (lf 1130522265537675312) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990885) (lf 8560226089090658467876) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 3162439) (lf 25840603766799) (lf 25840603766799)) (node (lf 105564995944592) (lf 9150593976835685220424) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040730767) (lf 1130533263338471512) (lf 16040730767) (lf 16040730767)) (lf 13429788191944845590604)) (node (node (lf 29139004465157) (lf 3219847) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543159) (lf 666609718919331852) (lf 4362543159) (lf 4362543159)) (node (lf 8117540287063797563540) (lf 7305793433487435923464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9298262528114529304756)) (node (node (lf 15100797073) (lf 100067638165556) (lf 15100797073) (lf 15100797073)) (node (lf 8523341855) (lf 792716001010737174) (lf 8523341855) (lf 8523341855)) (node (lf 1810635) (lf 7305649324896429572116) (lf 1810635) (lf 1810635)) (lf 1121531563521933528))) (node (node (node (lf 9740205138888510980100) (lf 3473693) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 116559910174766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013063) (lf 1130517868027969592) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241477) (lf 936845484885409830) (lf 15638241477) (lf 15638241477))) (node (node (lf 6420178585566483398790) (lf 3424597) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 9371909876321398472788) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 1130538762238869612) (lf 53331750363153) (lf 53331750363153)) (lf 9298226494919463764140)) (node (node (lf 30238650327059) (lf 136349106503696) (lf 30238650327059) (lf 30238650327059)) (node (lf 499755) (lf 972862741059141644) (lf 499755) (lf 499755)) (node (lf 135804250415315) (lf 738667307253137420) (lf 135804250415315) (lf 135804250415315)) (lf 140204444672215)) (node (node (lf 55528894341157) (lf 112163608428616) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575601) (lf 828752501791981604) (lf 12953575601) (lf 12953575601)) (node (lf 8389402717) (lf 9076536757075279380502) (lf 8389402717) (lf 8389402717)) (lf 139104664527037)))) (node (node (node (node (lf 80273610948740) (lf 8389599297) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046832167) (lf 1753174) (lf 7046832167) (lf 7046832167)) (node (lf 117111747289221) (lf 138001057775654) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338079) (lf 7969786163542802956324) (lf 6510338079) (lf 6510338079))) (node (node (lf 42333143932939) (lf 3457325) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015240155279) (lf 7896107283534492270646) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443769480) (lf 1130533261996294212) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 8707746009480191049784) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 3260771) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 698140414741495816) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 6789140484234552836104) (lf 16309199059) (lf 16309199059)) (lf 16309182643)) (node (node (lf 237595) (lf 8265105194513416765456) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 972862741193359374) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348809) (lf 8707908114877520871436) (lf 53332287348809) (lf 53332287348809)) (lf 66528440393817))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 116558702215196) (lf 3154485291) (lf 3154485291)) (node (lf 15503777927) (lf 138005084799014) (lf 15503777927) (lf 15503777927)) (node (lf 12986944728738600517712) (lf 8560172045895129923620) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049477) (lf 3350935) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288702993) (lf 138551351017536) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323533) (lf 1130538759688732742) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 9076861041537218084932) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 3178869) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 1130522262853320712) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 6789194527430081380360) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104933028069)) (node (node (lf 1302559) (lf 95669054717996) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 1130517865612050452) (lf 12684992669) (lf 12684992669)) (node (lf 136903762026697) (lf 792711602964316174) (lf 136903762026697) (lf 136903762026697)) (lf 8120901689))) (node (node (node (lf 4765048839) (lf 3457297) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292645) (lf 116559775957036) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 1130533260654116912) (lf 44535120437257) (lf 44535120437257)) (node (lf 133056612319460) (lf 9076734923155465437220) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 9961376916589078724614) (lf 3293511) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7717953587) (lf 9298276015816687157320) (lf 7717953587) (lf 7717953587)) (node (lf 14966907023) (lf 1130538760896692312) (lf 14966907023) (lf 14966907023)) (lf 13429788191944442740780)) (node (node (lf 10182981059645083369476) (lf 3383707) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 1130493675819008012) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002018649834291348) (lf 7674737322161552801800) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66528440148023)) (node (node (lf 15101075613) (lf 1474612) (lf 15101075613) (lf 15101075613)) (node (lf 17114341567) (lf 828747553654112278) (lf 17114341567) (lf 17114341567)) (node (lf 1827019) (lf 8707601874500905631764) (lf 1827019) (lf 1827019)) (lf 1121530463204868280))) (node (node (node (lf 900799099506311300) (lf 3408159) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 7527136372163099492404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 1130531062167699512) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676901) (lf 936849882931986470) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898509) (lf 3424599) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740197) (lf 136353804124246) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513262256791060496) (lf 1130538762373087342) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 69826438291503)) (node (node (lf 47832447049751) (lf 7379472327789397770256) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 1062934733606715404) (lf 1564861) (lf 1564861)) (node (lf 119311441649815) (lf 7305649320498383061004) (lf 119311441649815) (lf 119311441649815)) (lf 136905775308983)) (node (node (lf 125905692565637) (lf 1638472) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953526449) (lf 1130512369127571492) (lf 12953526449) (lf 12953526449)) (node (lf 6241820701) (lf 9076861016248450646038) (lf 6241820701) (lf 6241820701)) (lf 1139548160517701820))))) (node (node (node (node (node (lf 90117) (lf 1148555360443678942) (lf 90117) (lf 90117)) (node (lf 125356406513796) (lf 117661435084876) (lf 125356406513796) (lf 125356406513796)) (node (lf 46734412128261) (lf 972867685371379739) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305037) (lf 936838887815561252) (lf 15101305037) (lf 15101305037))) (node (node (lf 1138699) (lf 3326245) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 7822338320538517733428) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906181) (lf 1130537659237564472) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 1044949469739221030) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 3342681) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 138553498501216) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 7674476113383164837896) (lf 15101206729) (lf 15101206729)) (lf 17114718439)) (node (node (lf 118208171532435) (lf 7822230214356251344912) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 1130485979371716622) (lf 1564851) (lf 1564851)) (node (lf 135804116066455) (lf 8781388846397831544844) (lf 135804116066455) (lf 135804116066455)) (lf 140204310192311))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 3288637449) (lf 2064508) (lf 3288637449) (lf 3288637449)) (node (lf 1630279) (lf 114359611818022) (lf 1630279) (lf 1630279)) (node (lf 1843423) (lf 9076590807967389319204) (lf 1843423) (lf 1843423))) (node (node (lf 81000833945388945089052676) (lf 3375413) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176731410602) (lf 9150548930943806783542) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1663115) (lf 936857584546742342) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 8707800052675719594040) (lf 1908841) (lf 1908841))) (node (node (lf 97316510998665) (lf 3228009) (lf 97316510998665) (lf 97316510998665)) (node (lf 30239992635415) (lf 792718755695558664) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089988771796639890) (lf 8707601867903835865096) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 68727329169461)) (node (node (lf 1269907) (lf 139647641436176) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 1130485979774369812) (lf 4094074909) (lf 4094074909)) (node (lf 12691900403601495457864) (lf 738668406764765198) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 66528440295513))) (node (node (node (lf 7231862348606289805445) (lf 3227913) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 109961766567966) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 882802294390292528) (lf 48933166964805) (lf 48933166964805)) (node (lf 843877) (lf 7674737337554715590692) (lf 843877) (lf 843877))) (node (node (lf 7527046286980976582794) (lf 3547567) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783057) (lf 7896161336625625464904) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707800064226900869260) (lf 1062963871671484496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 9076861052532334362712) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3211639) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 1071941932593037320) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510599237781) (lf 9002803816279254106120) (lf 121510599237781) (lf 121510599237781)) (lf 139104664461525)) (node (node (lf 10671546511) (lf 1409068) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 1071941933398343700) (lf 4362592303) (lf 4362592303)) (node (lf 1117015867454570696) (lf 8560226076996030562318) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775456473))) (node (node (node (lf 13355835527) (lf 3211543) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 7896026214343152943150) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933703852041) (lf 1107982275759226928) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 8707908128071660404772) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731956871) (lf 3539277) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 117661435084876) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 1130537662458789992) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 139104127590573)) (node (node (lf 810733704834072708) (lf 100065222246416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184567) (lf 828747552983023628) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106488855) (lf 9076861008551869251592) (lf 48934106488855) (lf 48934106488855)) (lf 113038991888536552793096246)) (node (node (lf 1008911880251736208) (lf 1490998) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 17114325167) (lf 1062934734277804054) (lf 17114325167) (lf 17114325167)) (node (lf 1728667) (lf 7231862349700968775702) (lf 1728667) (lf 1728667)) (lf 2072827)))) (node (node (node (node (lf 1161938600137375748) (lf 8523849849) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144912193109417990) (lf 139651667968076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940565910847266820) (lf 1130531060825522212) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16980353237) (lf 1071946878649942052) (lf 16980353237) (lf 16980353237))) (node (node (lf 9597722763) (lf 3260711) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 9371900851529957670964) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311039013001) (lf 1130512371275055172) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927751) (lf 7674674293757002055728) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389090457605750796) (lf 3375457) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 6936804533563976614036) (lf 139654889193596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912724066449) (lf 6493893499862860808200) (lf 114912724066449) (lf 114912724066449)) (lf 7986913395)) (node (node (lf 118209782145159) (lf 7527172381168909221904) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 792718756098211854) (lf 1466539) (lf 1466539)) (node (lf 9076770979996205891734) (lf 936825693676027916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9372063017957968232630))) (node (node (node (lf 4630683653) (lf 3260675) (lf 4630683653) (lf 4630683653)) (node (lf 7046733833) (lf 7895918118056491204636) (lf 7046733833) (lf 7046733833)) (node (lf 1468229559387742214) (lf 127553751547942) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 17114587351) (lf 7969822192339821985828) (lf 17114587351) (lf 17114587351))) (node (node (lf 112709673787531) (lf 3424567) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450033) (lf 139650191573046) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 1044943975603830854) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 9003074058645175894072) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 114910844559501) (lf 3244397) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855654) (lf 882790748243132424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 882780298319020040) (lf 48933972254741) (lf 48933972254741)) (lf 112434676557187077582258228)) (node (node (lf 10478164980977407000588) (lf 109961632350236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 137998641709076) (lf 8389107741) (lf 8389107741)) (node (lf 119311441764553) (lf 7305649321597894688782) (lf 119311441764553) (lf 119311441764553)) (lf 8121131097))) (node (node (node (lf 2617319431) (lf 3195149) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 7084333445201925619756) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874311) (lf 936845489918836784) (lf 57729796874311) (lf 57729796874311)) (node (lf 1594336947366314084) (lf 9002902910864219226148) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 17043571204107) (lf 3260741) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318457409680) (lf 117661166649416) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040730827) (lf 1044953871208480856) (lf 16040730827) (lf 16040730827)) (lf 68726792478765)) (node (node (lf 1220629) (lf 3342711) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1107970729612066824) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 8560117987306438590472) (lf 121510330671253) (lf 121510330671253)) (lf 9298276040563618513076)) (node (node (lf 12953313437) (lf 117659421818926) (lf 12953313437) (lf 12953313437)) (node (lf 4228309023) (lf 738675561106538518) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608356753915930) (lf 6493992585651732906004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905641238713))) (node (node (node (lf 1140924423) (lf 3375389) (lf 1140924423) (lf 1140924423)) (node (lf 130304812916909) (lf 109962840309806) (lf 130304812916909) (lf 130304812916909)) (node (lf 119310502125765) (lf 891813891691561016) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 9003074047650059616292) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911367) (lf 3342673) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 1099008061853302892) (lf 53331750395977) (lf 53331750395977)) (lf 1135037413930598572)) (node (node (lf 7822230220957683957892) (lf 117657408552976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136352328261814) (lf 1130512367516958732) (lf 136352328261814) (lf 136352328261814)) (node (lf 103367511432038939215151174) (lf 6051198665889813790732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905775538391)) (node (node (lf 3557138469) (lf 136352327729216) (lf 3557138469) (lf 3557138469)) (node (lf 11806208975238779568176) (lf 137999715450916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810525) (lf 8560027923010472411158) (lf 1810525) (lf 1810525)) (lf 2072701)))) (node (node (node (node (lf 1138823) (lf 8523817025) (lf 1138823) (lf 1138823)) (node (lf 7046750245) (lf 136353669906516) (lf 7046750245) (lf 7046750245)) (node (lf 112713432342661) (lf 96767425511462) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353181) (lf 7231916400593078714404) (lf 16980353181) (lf 16980353181))) (node (node (lf 1155085) (lf 3457321) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 139650057355316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7969930299079227113608) (lf 1044942876092203076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6912794663) (lf 8560262124484747264048) (lf 6912794663) (lf 6912794663))) (node (node (lf 97316511015053) (lf 3162467) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857884217955877012) (lf 1130481580922486792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 7305586267904576503816) (lf 1728595) (lf 1728595)) (lf 16443662515)) (node (node (lf 963870385950048390) (lf 7896125277042280857616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 891797947900542990) (lf 2056363) (lf 2056363)) (node (lf 53332287348821) (lf 8707691942095406694412) (lf 53332287348821) (lf 53332287348821)) (lf 2039929))) (node (node (node (lf 11074084997) (lf 3326211) (lf 11074084997) (lf 11074084997)) (node (lf 7046897673) (lf 109961632350236) (lf 7046897673) (lf 7046897673)) (node (lf 118210990497927) (lf 130852286480422) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587295) (lf 7305793448880598712356) (lf 17114587295) (lf 17114587295))) (node (node (lf 95117487743109) (lf 3473723) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719377) (lf 117660629778496) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 1071965573368102982) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020816129425608) (lf 8560226106682844512324) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14027202705) (lf 3285391) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669491) (lf 936833943771676680) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 1044909887320277000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641320629)) (node (node (lf 14832345237) (lf 136349911810076) (lf 14832345237) (lf 14832345237)) (node (lf 12685058221) (lf 1130504671472320532) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043081) (lf 8707601871202370748430) (lf 136903762043081) (lf 136903762043081)) (lf 66528305946681))) (node (node (node (lf 4764852231) (lf 3244303) (lf 4764852231) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 7822338316140471222316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 1044931880975925296) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 8707800041680603316260) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 3211591) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 136352864600136) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 1071975468972752984) (lf 16040681671) (lf 16040681671)) (lf 13429788191944845590572)) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 1130484879725854732) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406036) (lf 7674728314962298044424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023543)) (node (node (lf 15101075615) (lf 105565196386356) (lf 15101075615) (lf 15101075615)) (node (lf 12953575607) (lf 792718756635082774) (lf 12953575607) (lf 12953575607)) (node (lf 2056413) (lf 7674584206371291693076) (lf 2056413) (lf 2056413)) (lf 1121531563521933496))) (node (node (node (lf 110510650499207) (lf 3490077) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488486564) (lf 139649654702126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 972878684984377400) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 972874282441244710) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 136353669906516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513262256791060552) (lf 1099009161364930670) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1135037413527748780)) (node (node (lf 47830836371475) (lf 138548129792016) (lf 47830836371475) (lf 47830836371475)) (node (lf 516139) (lf 1130522263121756172) (lf 516139) (lf 516139)) (node (lf 119311441748119) (lf 6493992581253686394892) (lf 119311441748119) (lf 119311441748119)) (lf 140204444672183)) (node (node (lf 10773348927599370608644) (lf 116561655005256) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115557171377) (lf 882795697320525860) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321693) (lf 792716001010827286) (lf 6510321693) (lf 6510321693)) (lf 1139548161054703836)))) (node (node (node (node (lf 1089541) (lf 8389402689) (lf 1089541) (lf 1089541)) (node (lf 3825524745) (lf 136353804124246) (lf 3825524745) (lf 3825524745)) (node (lf 1026937276964864197) (lf 107762541953062) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523604055) (lf 8560081973902582349860) (lf 8523604055) (lf 8523604055))) (node (node (lf 24740957921293) (lf 3522861) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458762415) (lf 109963377180726) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443753096) (lf 1071964473856475204) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 9002893914660080746552) (lf 16577847527) (lf 16577847527))) (node (node (lf 11879456911) (lf 3309923) (lf 11879456911) (lf 11879456911)) (node (lf 65424767508531) (lf 1130485978969063432) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295916691) (lf 7231862342004387381256) (lf 14295916691) (lf 14295916691)) (lf 9224480056519836713138)) (node (node (lf 253979) (lf 9150548910053085855760) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 1130522263255973902) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769431) (lf 9076861010750892507148) (lf 66526963769431) (lf 66526963769431)) (lf 66528440393785))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 7895981169550786134046) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044231) (lf 135250333057062) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101321433) (lf 8707745998485074772004) (lf 15101321433) (lf 15101321433))) (node (node (lf 112711552966797) (lf 3375425) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 139650862661696) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629957) (lf 972891879123910736) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 8560226107782356140102) (lf 7449976939) (lf 7449976939))) (node (node (lf 82814444134824463330082835) (lf 3195253) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 1044920334828765192) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307530437) (lf 7674638242969750470664) (lf 119311307530437) (lf 119311307530437)) (lf 139104933028053)) (node (node (lf 10551816850382935736334) (lf 98967589650476) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 1130522263658627092) (lf 16980091053) (lf 16980091053)) (node (lf 136904298930377) (lf 1044913185855160334) (lf 136904298930377) (lf 136904298930377)) (lf 66527500640313))) (node (node (node (lf 9597689991) (lf 3358995) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292621) (lf 117659287601196) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745221) (lf 1071953478740197424) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 8560262117887677497380) (lf 1876069) (lf 1876069))) (node (node (lf 9961448974183116652550) (lf 3342663) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691405331) (lf 9372062992111659581512) (lf 3691405331) (lf 3691405331)) (node (lf 16040648847) (lf 1062977065811017832) (lf 16040648847) (lf 16040648847)) (lf 139104127639757)) (node (node (lf 10182981059645553156100) (lf 3506559) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639541) (lf 85221546704908) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 8560181037701221892104) (lf 1761367) (lf 1761367)) (lf 69826975031351)) (node (node (lf 15101075601) (lf 136351522422836) (lf 15101075601) (lf 15101075601)) (node (lf 12819292335) (lf 1130504671606538262) (lf 12819292335) (lf 12819292335)) (node (lf 2056415) (lf 9076861015148939018260) (lf 2056415) (lf 2056415)) (lf 1024123))) (node (node (node (lf 900799099506311300) (lf 3440927) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 105565196386356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 1062950677531951160) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 972878680487821350) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854089) (lf 3178841) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973740181) (lf 138552827412566) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513262256791027728) (lf 1130538762775740532) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1648378493627318318)) (node (node (lf 10256632915856606773254) (lf 94567664025616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548467) (lf 1130533258238197772) (lf 1548467) (lf 1548467)) (node (lf 135804250415255) (lf 7674584201973245181964) (lf 135804250415255) (lf 135804250415255)) (lf 140204310421719)) (node (node (lf 125906229436549) (lf 136352864600136) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 936838887815544859) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8389369933) (lf 792723697592221732) (lf 8389369933) (lf 8389369933)) (lf 9335178535360133824700))))) (node (node (node (node (node (lf 155653) (lf 1148555360443547838) (lf 155653) (lf 155653)) (node (lf 1026919682631049348) (lf 1671244) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565911115726917) (lf 972867689868099620) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16980386013) (lf 972867685371396132) (lf 16980386013) (lf 16980386013))) (node (node (lf 1006739467) (lf 3162407) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 112162266251316) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502109321) (lf 1107986673805738040) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986815079) (lf 1044953867785797670) (lf 7986815079) (lf 7986815079))) (node (node (lf 44533509398541) (lf 3440987) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025317) (lf 139653010145376) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 8559919828922833928200) (lf 14027399313) (lf 14027399313)) (lf 16040911023)) (node (node (lf 118209782145171) (lf 7379517363785671557136) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 738675560569667598) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571270) (lf 9002749775282748817420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 135805189939383))) (node (node (node (lf 1409392645) (lf 3195139) (lf 1409392645) (lf 1409392645)) (node (lf 7046832165) (lf 2080894) (lf 7046832165) (lf 7046832165)) (node (lf 1468220762355195910) (lf 138002668584998) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 17114603743) (lf 7231952429390097743908) (lf 17114603743) (lf 17114603743))) (node (node (lf 81000834017446539126980612) (lf 3424565) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 9371909859828724056118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 1130517868967493702) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 9002947957855609290808) (lf 7047258185) (lf 7047258185))) (node (node (lf 114908697043081) (lf 3260777) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638307581975) (lf 1130500272620437512) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 9002749773083725561864) (lf 1744981) (lf 1744981)) (lf 64328208916533)) (node (node (lf 1269899) (lf 94568469331996) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 738675560972320788) (lf 8389107765) (lf 8389107765)) (node (lf 12691900407449987498056) (lf 6493992582353198022670) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 66528440295481))) (node (node (node (lf 1105927) (lf 3260681) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438154) (lf 7896125284738862252062) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729259987013) (lf 1130511270421233712) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 7969885242734605287460) (lf 876645) (lf 876645))) (node (node (lf 7527046286980775231620) (lf 3178821) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 116561655005256) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 1130533262801600592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 9076861061328427384936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287310998) (lf 1130534357481406472) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704738771141) (lf 7231952413996934955016) (lf 134704738771141) (lf 134704738771141)) (lf 139104664461493)) (node (node (lf 14966579351) (lf 139649520484396) (lf 14966579351) (lf 14966579351)) (node (lf 4362592287) (lf 1130534358286712852) (lf 4362592287) (lf 4362592287)) (node (lf 1117015867454554312) (lf 9076861011850404134926) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905775456441))) (node (node (node (lf 13355901063) (lf 3277079) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 100067235512366) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 1130538758212337712) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 8781695104366632828964) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938927759) (lf 3178833) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308920467) (lf 123158993305676) (lf 16308920467) (lf 16308920467)) (node (lf 1071978771065127054) (lf 1130538761970434152) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 130307497500845)) (node (node (lf 954848892909928580) (lf 109960827043856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184565) (lf 882790748511567884) (lf 136902151184565) (lf 136902151184565)) (node (lf 65426915254295) (lf 6051171644292049518604) (lf 65426915254295) (lf 65426915254295)) (lf 113039213253971785714155574)) (node (node (lf 123158188507280) (lf 136351656640566) (lf 123158188507280) (lf 123158188507280)) (node (lf 17114325151) (lf 1130534358420930582) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 7305649325995941199894) (lf 2056395) (lf 2056395)) (lf 2089211)))) (node (node (node (node (lf 1106053) (lf 8523849825) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 117661971955796) (lf 3288653861) (lf 3288653861)) (node (lf 11953940565911115702276) (lf 1062939682415673380) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 14832803997) (lf 1098968476816818212) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476770955) (lf 3309863) (lf 11476770955) (lf 11476770955)) (node (lf 91277957880799342247591950) (lf 117659824472116) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035209) (lf 1130517868833275972) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 8560118009296671146032) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605734408) (lf 3408225) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857885867424759972) (lf 698134917183275016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 7674485120582419595272) (lf 123709085556881) (lf 123709085556881)) (lf 111830139851395719213236274)) (node (node (lf 819742003734659206) (lf 109960827043856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466523) (lf 1130500273023090702) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061472918) (lf 1098955282677284876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9150697582724241866934))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 3825606665) (lf 7822230220953321111580) (lf 3825606665) (lf 3825606665)) (node (lf 14430052551) (lf 138004279394342) (lf 14430052551) (lf 14430052551)) (node (lf 14967038111) (lf 8560118002699601379364) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 3473719) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622125) (lf 109964048269376) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 1130531063107223622) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129425608) (lf 9076861034940148318264) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456905) (lf 3260781) (lf 11879456905) (lf 11879456905)) (node (lf 93696104730989123407855638) (lf 1130511267736879112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 891787497707978760) (lf 64327403610133) (lf 64327403610133)) (lf 112434528969722038816768052)) (node (node (lf 10478164998020038606868) (lf 112160655638556) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 792718756500865044) (lf 12953559221) (lf 12953559221)) (node (lf 136903762043093) (lf 7674584203072756809742) (lf 136903762043093) (lf 136903762043093)) (lf 8121131065))) (node (node (node (lf 4764803079) (lf 3244301) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 105564659515436) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453641) (lf 1130517867491098672) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 9076689887159191650340) (lf 1892581) (lf 1892581))) (node (node (lf 25839664226315) (lf 3293509) (lf 25839664226315) (lf 25839664226315)) (node (lf 864788446912544912) (lf 9371909869724328706120) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040730823) (lf 1130531064315183192) (lf 16040730823) (lf 16040730823)) (lf 59930162339885)) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655861) (lf 1130538755527983112) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 8707691939896383438856) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618382004)) (node (node (lf 15100797085) (lf 1425454) (lf 15100797085) (lf 15100797085)) (node (lf 4228243487) (lf 85222217793558) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 6789140490831622602772) (lf 1827037) (lf 1827037)) (lf 136905641107641))) (node (node (node (lf 1140924421) (lf 3391773) (lf 1140924421) (lf 1140924421)) (node (lf 130304007577741) (lf 7822338317239982850094) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 1130512370469748792) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 9076861023945032040484) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671480967) (lf 3375445) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 117661971955796) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 1130537662727225452) (lf 44535388905489) (lf 44535388905489)) (lf 1067481769849749676)) (node (node (lf 954862087519248516) (lf 123154966773776) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136352328261812) (lf 936833944040112140) (lf 136352328261812) (lf 136352328261812)) (node (lf 103367511432038939215151126) (lf 7674512144379207122956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775538359)) (node (node (lf 3557072901) (lf 138551351017536) (lf 3557072901) (lf 3557072901)) (node (lf 106115691389105) (lf 792723704772952100) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321749) (lf 8707601875600417259542) (lf 6510321749) (lf 6510321749)) (lf 8389566573)))) (node (node (node (node (lf 1204359) (lf 8523620417) (lf 1204359) (lf 1204359)) (node (lf 3825606695) (lf 138552693194836) (lf 3825606695) (lf 3825606695)) (node (lf 125907571875973) (lf 138000520839206) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510338135) (lf 7305703376888051138596) (lf 6510338135) (lf 6510338135))) (node (node (lf 15944059559947) (lf 3375405) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318524510351) (lf 7896071254737473241142) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 1130531062973005892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 9076861030542101807152) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956873) (lf 3195235) (lf 9731956873) (lf 9731956873)) (node (lf 9002857885867424645268) (lf 698139315229851656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 738665108229881864) (lf 5839167571) (lf 5839167571)) (lf 16577880275)) (node (node (lf 963870386419851398) (lf 112159850332176) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056347) (lf 936833944174329870) (lf 2056347) (lf 2056347)) (node (lf 48934106603593) (lf 9002839847275296391180) (lf 48934106603593) (lf 48934106603593)) (lf 8121147509))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 10920940896786848186376) (lf 7822338307344378200092) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 15503909063) (lf 138004682096678) (lf 15503909063) (lf 15503909063)) (node (lf 1843297) (lf 7674728330355460833316) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787525) (lf 3506491) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622097) (lf 123158187999296) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306155323589) (lf 1130534361642156102) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355080093896) (lf 8707836088069808390212) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7674638247921714299016) (lf 3482023) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015777091735) (lf 1130517864806744072) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762089264516544363790356) (lf 1062924286098194440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576213)) (node (node (lf 103914386137229) (lf 1294366) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 1130511268542185492) (lf 12685058205) (lf 12685058205)) (node (lf 123709622493385) (lf 9002749776382260445198) (lf 123709622493385) (lf 123709622493385)) (lf 8121032793))) (node (node (node (lf 2617434119) (lf 3326223) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 112161729380396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852101) (lf 1130531061630828592) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990887) (lf 8781587017975575740452) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750407) (lf 3227975) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 138551887888456) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 1130534362850115672) (lf 13624729743) (lf 13624729743)) (lf 13429720636300764741676)) (node (node (lf 10182836931262867980292) (lf 3539325) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120639543) (lf 698140415009931276) (lf 8120639543) (lf 8120639543)) (node (lf 9002984002601856041108) (lf 8560172030501967134728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69827109511283)) (node (node (lf 12953297041) (lf 109963242962996) (lf 12953297041) (lf 12953297041)) (node (lf 12953575599) (lf 792716006044074006) (lf 12953575599) (lf 12953575599)) (node (lf 1810587) (lf 7969732111551181389844) (lf 1810587) (lf 1810587)) (lf 1121531563521802424))) (node (node (node (lf 110510650499205) (lf 3522845) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707655931444491223180) (lf 7822239241346715402292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 1130522266074546232) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 1044931877552914470) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 3539285) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 138552693194836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632368042000) (lf 1130537662861443182) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1957999)) (node (node (lf 47832446984211) (lf 7379400270195359711248) (lf 47832446984211) (lf 47832446984211)) (node (lf 417835) (lf 1044920335097200652) (lf 417835) (lf 417835)) (node (lf 122610110881991) (lf 6789140486433576091660) (lf 122610110881991) (lf 122610110881991)) (lf 136905775440087)) (node (node (lf 99517413499013) (lf 117661166649416) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559225) (lf 1130511269615927332) (lf 12953559225) (lf 12953559225)) (node (lf 6241820749) (lf 828744798566662166) (lf 6241820749) (lf 6241820749)) (lf 1139548161054703804)))) (node (node (node (node (lf 872488965) (lf 8120967233) (lf 872488965) (lf 872488965)) (node (lf 7046897703) (lf 139652339056726) (lf 7046897703) (lf 7046897703)) (node (lf 1026932878649892996) (lf 138001863180326) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6376054815) (lf 8707655926492527198244) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143965709) (lf 3359023) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221903) (lf 112162400469046) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167996939) (lf 1130534361507938372) (lf 5167996939) (lf 5167996939)) (node (lf 16040911047) (lf 8707755016679445807160) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026940559) (lf 3342691) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 738675560167014408) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 7674584199774221926408) (lf 16309215443) (lf 16309215443)) (lf 2007157)) (node (node (lf 221203) (lf 123154966773776) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 1130531059349127182) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332425) (lf 6051198666989325418510) (lf 53332287332425) (lf 53332287332425)) (lf 8121147497))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 7822230222052832739358) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789254) (lf 138005219033126) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15101305049) (lf 8781532974780047196196) (lf 15101305049) (lf 15101305049))) (node (node (lf 6346382602072256233604) (lf 3408193) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477585) (lf 7822338331533634011208) (lf 4362477585) (lf 4362477585)) (node (lf 130305886822541) (lf 1130522267685158992) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 9076861042636729712710) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3277173) (lf 10134659219) (lf 10134659219)) (node (lf 855785096552530070) (lf 1130531058946473992) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 134704738771155) (lf 7969786148149640167432) (lf 134704738771155) (lf 134704738771155)) (lf 139104933028021)) (node (node (lf 10551960982613777399830) (lf 109962706092076) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 1044920335634071572) (lf 16980091037) (lf 16980091037)) (node (lf 1008925627905638600) (lf 1098956382188912654) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 136905775554793))) (node (node (node (lf 10134560903) (lf 3195157) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577771) (lf 123156845821996) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166948361) (lf 1130534360165761072) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726437) (lf 8707836070477622345764) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961448981879765196806) (lf 3391821) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12282405043) (lf 9372081006510169096264) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065159878) (lf 1130533264412213352) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 139104127639725)) (node (node (lf 117110136283283) (lf 3244417) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705081) (lf 137998104838156) (lf 8120705081) (lf 8120705081)) (node (lf 48934106587159) (lf 8560226073697495678984) (lf 48934106587159) (lf 48934106587159)) (lf 113039213253971786519593046)) (node (node (lf 105563720745104) (lf 109963377180726) (lf 105563720745104) (lf 105563720745104)) (node (lf 12819292319) (lf 1130511268676403222) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 738672804811276310) (lf 1826971) (lf 1826971)) (lf 1040507))) (node (node (node (lf 109960357789828) (lf 3473695) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 7527172400960118521908) (lf 1433647) (lf 1433647)) (node (lf 119311039013061) (lf 1130533261190987832) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 1044936275599491110) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 3211609) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 139652339056726) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432137) (lf 5239505895649074839560) (lf 14027432137) (lf 14027432137)) (lf 17114718443)) (node (node (lf 10256777031044682629126) (lf 7084333429808762830864) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548459) (lf 1130537656284774412) (lf 1548459) (lf 1548459)) (node (lf 118211661586583) (lf 7969732107153134878732) (lf 118211661586583) (lf 118211661586583)) (lf 140204310421687)) (node (node (lf 98967590576260) (lf 138551887888456) (lf 98967590576260) (lf 98967590576260)) (node (lf 1613893) (lf 936838892849070116) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 828752495148056612) (lf 6241755165) (lf 6241755165)) (lf 2089087))))) (node (node (node (node (node (lf 90119) (lf 1148555359906676926) (lf 90119) (lf 90119)) (node (lf 3691372583) (lf 136353133035596) (lf 3691372583) (lf 3691372583)) (node (lf 11953868503918762827780) (lf 972867687720615972) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15101304989) (lf 1044925280483065892) (lf 15101304989) (lf 15101304989))) (node (node (lf 2885804043) (lf 3211559) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 116560312827956) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 1130538758749208632) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 1098997064119549990) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398537) (lf 3539291) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025301) (lf 138555109113976) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206673) (lf 8707493781512778776584) (lf 15101206673) (lf 15101206673)) (lf 17114718383)) (node (node (lf 118208171532423) (lf 7379562399781945344016) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 1130493675953225742) (lf 1564827) (lf 1564827)) (node (lf 8191327264458147414166) (lf 9076536751577721241612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9372063017957968363734))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 3825508361) (lf 138555109113976) (lf 3825508361) (lf 3825508361)) (node (lf 1468229558448218118) (lf 118757658394662) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15101321375) (lf 7305739405685070168100) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017453136196747268) (lf 3506485) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071961176731410574) (lf 123157516910646) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 59928820162629) (lf 972886381565771846) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196222757368004680) (lf 8707836081472738623544) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11879456909) (lf 3309929) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 828747552714588168) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 792708304429432840) (lf 46734814781461) (lf 46734814781461)) (lf 112434676557187077582389332)) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 1130493676355878932) (lf 4094009373) (lf 4094009373)) (node (lf 12691900407449987481672) (lf 6789140487533087719438) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 66528440164409))) (node (node (node (lf 1006706695) (lf 3326217) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 136350046027806) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 891809493645049904) (lf 40136939708425) (lf 40136939708425)) (node (lf 942181) (lf 8560181053094384680996) (lf 942181) (lf 942181))) (node (node (lf 7527046286980976582788) (lf 3195205) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 864788446912544912) (lf 9150539933640156676168) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854107422429315212) (lf 1130537660848177232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 9076870070726705397868) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 3277175) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220161174) (lf 1098963530357309448) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311307415701) (lf 7674674271766769500168) (lf 119311307415701) (lf 119311307415701)) (lf 139104664330421)) (node (node (lf 8191210140077751713934) (lf 100067235512366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 1130537656821645332) (lf 8523358271) (lf 8523358271)) (node (lf 761931) (lf 6051207677487115059220) (lf 761931) (lf 761931)) (lf 136905775325369))) (node (node (node (lf 891795199122014343) (lf 3293463) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 130304007577765) (lf 7527172397661583638574) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745161) (lf 882806692436803640) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564549) (lf 9003056033251550101540) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671497359) (lf 3211601) (lf 10671497359) (lf 10671497359)) (node (lf 1089971177462849682) (lf 136353133035596) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1071978770662473870) (lf 1071986464089030764) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 139104127393965)) (node (node (lf 954862087519248530) (lf 112159850332176) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105565532897460) (lf 1130511268005314572) (lf 105565532897460) (lf 105565532897460)) (node (lf 52232641372183) (lf 6493893502061884063756) (lf 52232641372183) (lf 52232641372183)) (lf 113039213249465437307715638)) (node (node (lf 123158188490896) (lf 138550679928886) (lf 123158188490896) (lf 123158188490896)) (node (lf 1581121) (lf 1130537656955863062) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 7674584207470803320854) (lf 1663131) (lf 1663131)) (lf 2056435)))) (node (node (node (node (lf 1138821) (lf 8523849793) (lf 1138821) (lf 1138821)) (node (lf 3825524773) (lf 123159530176596) (lf 3825524773) (lf 3825524773)) (node (lf 117111747322053) (lf 1071946881670430756) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 1107975676205776932) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476787339) (lf 3326247) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 123157382692916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906121) (lf 972885282054144068) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 8707691961886615994416) (lf 7986798663) (lf 7986798663))) (node (node (lf 79724190736521) (lf 3490145) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759956) (lf 1130480481410842632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085524113) (lf 8559928836122088685576) (lf 123709085524113) (lf 123709085524113)) (lf 16577896691)) (node (node (lf 963857191810515078) (lf 9150485859658302554128) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 828747553117241358) (lf 2056371) (lf 2056371)) (node (lf 9076798001593970114710) (lf 7674638245168773726220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372063017957162926262))) (node (node (node (lf 9463472261) (lf 3293443) (lf 9463472261) (lf 9463472261)) (node (lf 7046897713) (lf 7896026204447548293148) (lf 7046897713) (lf 7046897713)) (node (lf 15503794375) (lf 129752774836262) (lf 15503794375) (lf 15503794375)) (node (lf 2089183) (lf 8707691955289546227748) (lf 2089183) (lf 2089183))) (node (node (lf 112710479093899) (lf 3359035) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189365777) (lf 112163071557696) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827885064449117683724) (lf 1062958374113345606) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136355080093924) (lf 7674737355146901635140) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14026940553) (lf 3309933) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730988573316399126) (lf 891797947497889800) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51132995510293) (lf 936823494652772360) (lf 51132995510293) (lf 51132995510293)) (lf 112434676557187076642734132)) (node (node (lf 10478164998020038606860) (lf 117658213859356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 1130500273425743892) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509769) (lf 7969732108252646506510) (lf 123709622509769) (lf 123709622509769)) (lf 66528306077785))) (node (node (node (lf 1543626759) (lf 3162383) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 7527172396562072010796) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 972874286937866288) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925349) (lf 7969930278730879074340) (lf 1925349) (lf 1925349))) (node (node (lf 25839664226311) (lf 3342661) (lf 25839664226311) (lf 25839664226311)) (node (lf 105564995960976) (lf 123158724870216) (lf 105564995960976) (lf 105564995960976)) (node (lf 14027382927) (lf 1062968269717995608) (lf 14027382927) (lf 14027382927)) (lf 68726792233005)) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524279136309) (lf 698136016963354636) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406084) (lf 9002839845076273135624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9150688575524852891828)) (node (node (lf 12953313425) (lf 136351119769646) (lf 12953313425) (lf 12953313425)) (node (lf 8523341871) (lf 137998775926806) (lf 8523341871) (lf 8523341871)) (node (lf 1810643) (lf 7231862348601457147924) (lf 1810643) (lf 1810643)) (lf 136904835801273))) (node (node (node (lf 4899086345) (lf 3440925) (lf 4899086345) (lf 4899086345)) (node (lf 130303739076749) (lf 112161863598126) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 936849887965347896) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 828759092217905190) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745353871) (lf 3391829) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864341) (lf 9150548947436481200212) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 1108015261108060268) (lf 53331750395921) (lf 53331750395921)) (lf 1135037413930401964)) (node (node (lf 1237015) (lf 1179664) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 1130517865075179532) (lf 499763) (lf 499763)) (node (lf 119311441748167) (lf 6051207673089068548108) (lf 119311441748167) (lf 119311441748167)) (lf 140204444672231)) (node (node (lf 29140078338053) (lf 139650862661696) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575609) (lf 1130500274499485732) (lf 12953575609) (lf 12953575609)) (node (lf 6510321741) (lf 9002749780780306956310) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276)))) (node (node (node (node (lf 1204363) (lf 8389599329) (lf 1204363) (lf 1204363)) (node (lf 3288653833) (lf 139652204838996) (lf 3288653833) (lf 3288653833)) (node (lf 125908377247941) (lf 101165472088102) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523620447) (lf 7674638258362913259556) (lf 8523620447) (lf 8523620447))) (node (node (lf 24740957888523) (lf 3391789) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403519221931) (lf 105565330604086) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262138234951729288) (lf 1062957274601717828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 7969876246530466807864) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015049) (lf 3228003) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 1130484879457419272) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 6493992579054663139336) (lf 14430150867) (lf 14430150867)) (lf 16577880243)) (node (node (lf 7896026205551422750854) (lf 7896161305839299887120) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 1130517865209397262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 66526426882133) (lf 8560226075896518934540) (lf 66526426882133) (lf 66526426882133)) (lf 66528440393833))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 9298077833243826683932) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 134150821412902) (lf 14430036103) (lf 14430036103)) (node (lf 6510288977) (lf 7969876235535350530084) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552868493) (lf 3522875) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477613) (lf 136352327729216) (lf 4362477613) (lf 4362477613)) (node (lf 114912724033677) (lf 1130537660177088582) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355080077512) (lf 9002983993249698086980) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 972862740790706184) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 1098953083654029320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576181)) (node (node (lf 8117414155484147122316) (lf 138549069316126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 1130512368053829652) (lf 16980091061) (lf 16980091061)) (node (lf 136904298930389) (lf 9076536752677232869390) (lf 136904298930389) (lf 136904298930389)) (lf 8121032761))) (node (node (node (lf 4764917767) (lf 3408145) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307602444) (lf 9298077842039919706156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 1062946279485440048) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 9002947946860493013028) (lf 1990891) (lf 1990891))) (node (node (lf 81604190059559036492267526) (lf 3260743) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3557187603) (lf 139651399532616) (lf 3557187603) (lf 3557187603)) (node (lf 16040681615) (lf 1130537661385048152) (lf 16040681615) (lf 16040681615)) (lf 13429788191944845393964)) (node (node (lf 10182981046450943836164) (lf 3359103) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362543157) (lf 738675560435449868) (lf 4362543157) (lf 4362543157)) (node (lf 9003002017000365523092) (lf 9002893888271801679880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69827109511255)) (node (node (lf 15100780689) (lf 116560312827956) (lf 15100780689) (lf 15100780689)) (node (lf 12953575583) (lf 1130500273559961622) (lf 12953575583) (lf 12953575583)) (node (lf 1827027) (lf 8560027921910960783380) (lf 1827027) (lf 1827027)) (lf 1121531562716496056))) (node (node (node (lf 79174032212100) (lf 3359007) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488486540) (lf 100067638165556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906183) (lf 1044936279022436408) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 882806686598234150) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175854093) (lf 3359063) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025196665124454420) (lf 139652204838996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1513254010118275088) (lf 1108016360619688046) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 69826438324271)) (node (node (lf 30238650327047) (lf 6420241635954756255760) (lf 30238650327047) (lf 30238650327047)) (node (lf 94905178124558540946620442) (lf 1130531059214909452) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804250415303) (lf 7231862344203410636812) (lf 135804250415303) (lf 135804250415303)) (lf 136905775440055)) (node (node (lf 125906229502117) (lf 123158724870216) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559217) (lf 891802896575283236) (lf 12953559217) (lf 12953559217)) (node (lf 8389369941) (lf 891795194289373206) (lf 8389369941) (lf 8389369941)) (lf 1139548161054572732)))) (node (node (node (node (lf 1409359877) (lf 1729451534196670528) (lf 1409359877) (lf 1409359877)) (node (lf 7046750217) (lf 1835104) (lf 7046750217) (lf 7046750217)) (node (lf 1026937276696404100) (lf 108862053597222) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8523603999) (lf 8781442902787499622436) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217707533) (lf 3457327) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 116560447045686) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679563) (lf 1130537660042870852) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 9002902921859335503928) (lf 16577781959) (lf 16577781959))) (node (node (lf 114910844559503) (lf 3178857) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508519) (lf 85221278269448) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 7969732104954111623176) (lf 14430134419) (lf 14430134419)) (lf 68727597867123)) (node (node (lf 1286299) (lf 136349106503696) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 1062934733740933134) (lf 8389140541) (lf 8389140541)) (node (lf 66526963769429) (lf 6051207674188580175886) (lf 66526963769429) (lf 66526963769429)) (lf 8121147481))) (node (node (node (lf 13221666949) (lf 3178761) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 7896026205547059920926) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 828759098861748272) (lf 1646665) (lf 1646665)) (node (lf 15101272273) (lf 9002893903664964468772) (lf 15101272273) (lf 15101272273))) (node (node (lf 7526974222789667537028) (lf 3473729) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 112163608428616) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 1044949473161969744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 9076861048134287851600) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3309941) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287311026) (lf 1062934733338279944) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 117112149942421) (lf 8560081958509419560968) (lf 117112149942421) (lf 117112149942421)) (lf 136905641205941)) (node (node (lf 10551960982613777399822) (lf 112161729380396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 1130531059751780372) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570708) (lf 7674638246268285353998) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905775554777))) (node (node (node (lf 13355786375) (lf 3277077) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 1098975076504469552) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 9002983975657512042532) (lf 7852597349) (lf 7852597349))) (node (node (lf 96216999387275) (lf 3440973) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170899) (lf 116561923440716) (lf 12148170899) (lf 12148170899)) (node (lf 999913480043151502) (lf 1130534363923857512) (lf 999913480043151502) (lf 999913480043151502)) (lf 130307900154029)) (node (node (lf 117110136348821) (lf 86871082516496) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 792718755963994124) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232775720983) (lf 8707836055084459556872) (lf 52232775720983) (lf 52232775720983)) (lf 113039213253971786519593014)) (node (node (lf 123155906789520) (lf 116560447045686) (lf 123155906789520) (lf 123155906789520)) (node (lf 17114325175) (lf 1044920335768289302) (lf 17114325175) (lf 17114325175)) (node (lf 1728715) (lf 6493992586751244533782) (lf 1728715) (lf 1728715)) (lf 1007731))) (node (node (node (lf 109960827576454) (lf 3490079) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941189316623) (lf 109963242962996) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 1071957876786708536) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1062950674377408550) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398543) (lf 3277145) (lf 44533509398543) (lf 44533509398543)) (node (lf 103916265447589) (lf 9372062999808240975958) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 630578717172793352) (lf 15101206733) (lf 15101206733)) (lf 140203773485231)) (node (node (lf 10256777044238822162438) (lf 9150368766067990708240) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548443) (lf 1130538755796418572) (lf 1548443) (lf 1548443)) (node (lf 135804116164759) (lf 8560027917512914272268) (lf 135804116164759) (lf 135804116164759)) (lf 140204310323415)) (node (node (lf 125356406571173) (lf 139651399532616) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 936838890701586468) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 882795691481808932) (lf 8389369885) (lf 8389369885)) (lf 8523800687))))))
set_option maxRecDepth 524288 in
private def p29695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x406e038800301b540663e790179e9238a2806ce431ca63d247148e03201a195432686950d2e395435d8e590d2601348088e4f1fda234c4688951129e245441f864b00e21c2c011801f1cae38d46e990158a9a0c1c3a75011809a3fcc804500d9c06085c70b8693201a393c8088fd8a02719c471a5011862e01348028de7067239647f688d1129e20fc03880231c6a19c43575005809a158c8028428a01f234c7b1408d806e049c0d8808d04b602f2806cff31c06402e02690099fde01c2803c1b102c9401646888d7129e24cc41f886500e200140bf4fc1802e03127a4c21b1c053c1e34c8f0708da38d40118fc09e0f10f478385251e91400e35e86eca00319b43574fff8046102a7fac70f1fe91e3e011840b1f8614ac3c78e57060e374a7fec5831bcd3d26294852d1c6a3d246e94ffb90da21e27acc243072d1d967ac88c682d706d40b547618eca19243b04ff980463f0a3c7c02308163f0c2928e570cde1e3a7f8c03f1fe13fd63a785250a8a3fd27fbc5250a8e3fd62058e349fe7006c011801f1ba638d42a386711fe3120c20f4fef908e22e446d8f629fdb1a3c2b084289fd71c2c3b14fe99f8e1a9a7f3c00d0cf6151420f4fe5801a00542a381649fc71ea472b426984d2096c1cb4fe19dd6234a7efc8b911b53f7600680150a923f6e18381689fb30fe41b54885910a082a7ebc8d91f933f243534fd58bb212fa7becf7d11893f4e3ce8e589fa32364484888d1f9f082c7e6c27d059d195e32b87089f9709b425e80c09f9324244934fc7884e3d0c48f4fc5867239627e1c6671f8314a42054fbf9172236c2134fbd8f121bfc32c458d88de3d322c5c58b0bae16327ddc52b08153ec602b84450ad23eb47d8817e9f7319ec2a28f4e9f6f0fe40ee4fb5804200746bd4fb3885205f47d8cf9311ad3ebe2b189f49f5b1a3c2b484289f57017403e43458d3e017c21e434386860e0c1a24fa98cde1f243594fa78cde1f2c3594fa5809e02140054fa380663e8602f807c9f3f22247cec94510a53e6e2bc843c9f330044006818c9f2f00340c74f958e1e1f043c64f939266219218ac48f01010c4618a837b06213e46314842d0b093be61f18ef89f1f19c43564195805e01dc00980c08323065400a81909f1b00e40fe4f8b893e137a379c13d02c51bbe379864f0ddd226649a88989137230c44d428f84720a3a29fc53f0bd13e2635e87088117022c05e4f87866e0ccc1cb4f8587b60cf27c1c13d031d3e063268f7f8c9e1c227bec94f11a2109a7bdc13d02d13de60af830e9eef022c0784f75811603023c7c70f0e9d1e2e3c586550f1d12c61ea84b0915725344554f7384e609ec11e80be9ee30ce42c34f6f834a067c05f4f6d8a321c6a7b5c8d31ed3254449d4f67847a00627b2cb470f322cda7b1c693084d3d8602c84289ebf24cc49e4f5d85ba0e5a7adc03f02c915ce0a285730a453d664a888409eaf3d0c4724f5591a2253c41f4f5388ca112c5984f5184760a82478c94d11e13d3e2428f4d806a107a7a5c6590fce1c542f44f49807e107a7a3c6950d5d3d164a788209e87253c4684f418baa179c260495f92d6258c0bc895e8e231f9c3884f3f8cc2115c2044f3d84ba0e5a388c7110bd13cee11d808f01e13ce63a387f6900f04f40b240c78c660f9440340c38186003c063410b89de042a3c1c7e50c561e0c40247358e861cd432c47f98fca0f6431288050d360ec430287f91e6f1af479645c78c4a3cd2258c23b057e0a92257c4af0b8e12c279ac7e507b2201a2b6c56d106e21ea799cab5160a203c5814f318c1e1fe2797c4a10fd218bc37e8807070a1b12796c7e30fee1fe438786750cb1059e0b3801102d93cae0198f298cfa3c9e182820281030204006807e9e4b017403f48278016209c4124f238fca1da440285d70e353c861f18808883719c420d4f1f8ce61ac247fc5770879136633786ae89ab070c47f8195031e0f6c14a8143028a0e5c26a84d907ee17a478ec1e50c0e077278dc4731e331a6421e48ff838623fc0784f17807e05a247fc017031d20b641688ff0b453c5609e819290131f944044f1380820062788c42109fa107a771c6090bd1000600480011dc53c3e4a8885c906320c449f4f0d8cfe010420e4f0b92122332784c1c3031a005c0784ee382b23b8c2d14f078ab6168a782c57908e210f2441c52b13e520d641a88829e0706940484f01926623fa544c2ef15113bee301849f09fe130243bcefb10ed3bfe3f288069dfb04f40c64efb92b2242a77cc7e50c5e1c1c4034ef78c0614242604ef5919221364a2884c9de7232c778c93310bd24ae4a2892a9ddf180c2604ee39dc621724aec94512b93bb63f187f89dd725444634ee99256251446448f792b223da47cc86d1219225e4a98896906f20dc47c4ee78b463b964638ee392a223f2770c8a5129a21ba439c64b10e6231235bc23b05451ad635a864d0d6d3b7e34d8788910b22144a788c49da70f047694839907221640854edd917a21b64a9886c8e9b1c3c3a64edb8a2a15b276cc2dd1daf08ec1d983969dab06642ff81ac9da70b5419649138cf6107a460c94f110920f641e88c09047208c489864a913f24d444f489d92b22272768c5170aa53b3e45d8ecd92b221da43fc91110fd255e4ac89569d970ecc1394873929e244a41dc83b10e5215e436895310ad) (q (ReplayFast.packedGroup 6 0x11dc35941b383661e4c721804d00d6191c321878f1c9e405c3e287cb1cb2395c7f6856111b22344484894f129223ec3ae85a50b46205439289e906ca27623c7d01903651ca601d8f7a8643191c32185691f5a0c8426ac8d9207a1d8a1fac5470a92411c71a4335860e15243a741b39c06086c71481b31c2e03cc0e2433186720daa0e2c3f906d60db46008bfd204205b61ed9056811b0fe404681b103ba0db41b583dd00db0c0417d839680d703cc6008bfd0f1e1e4c035806d202e1f3c3e287cb1c9e396472b816d1c8606cc70b8e03066a379c0e28d7b01ea36b41fc84d4838b1e3c3c9806d202e1f3c72787cb1cae01ac0b68e4307ea1f1472c81b31c2e380c19a8de70e1603cc1988e4f07f20d9c0e282e91ba614b439643f5927a24ec4998951119623f478343358d221594193901286631f1472c87930f9e393c3e58e571c061a446008bfd062e0d8c80985651bce0cd4198902a8367085c701416d8f8a39643e58e570e161f3c727879318023fb4347856111a6236446889511212253c463893b129223ec7e1875d0b46169471a85250a5a20544068dd30e5200fc17489e902da288c1fa81b30fed406e24f84e2a0271c2c3b18943128225444a788c711f63c1a7fec66d0d6116063c987c30f92396472b87ff0e161d7a26ac1c309aa079478e85810c81071601b81b1100e07740f38601038a1902783cf071f86404a439c31f063a3ff472c478f81e601ac03690491af6040407a8e171b5a380c10d8e2907f2406c34c9027201a38d4727836b062e1e3c72c8691059e0a7472a88730d5d1e3e10d8e290f1e2334484888d059e09f414e820b0d1a395282ec6bb0da9406e8248d7b0202385c701821b1c520fe403580f31c861a4c1b58317204209f4105888f1172236c80d505b8f3e2bfa82bced905a14126036806b01e6380c10d82171c52385c824905720b521ce337866d1cae394c3858fc30d7621ca82dd00d1c9e380c72c8691204e38d41fc836b062e0b3c13e820b110e2544463840b0a4a3f0c2958e571ba606c41838166a0b306c405f50579c06085c70b821b1c5203cc6008bfd07f20b441b5905586660cdc1345053862e0daa824c06b01e64124721504f8d5e1ad43388492a093380c10b8e17043638a41fc8c0117fa0db41b582dd2092413c19a902aa09f396418b8de7068e15a47d683dd11ae077449981b110ca374c825c13902fd412610d8e2906d60db416e82171c2e30045fe8337205709a4168502187f20b3a7cdc69908ee3e6a80dc04d1ec53dee25e841c91ff18a42f447678d2e11dc47f441b8d16109a1f9ce511ef6190c323865b07e61e4c20d8e590ece394c7a48e290f9e1f2c7278e571c06199c0258e3520361a6434a8e431caa3fb42b087ff2095406e10b8e1700961ac42368e431fda158446c88d111aa24244a78945129220fc42987630eba081c3fe87ff1caa1af480d476787e6198c72b87cb202d106e81583f38cb640848248e03042e385c10d8e291c86106c80086530d2a395410b8e17043638a420d8e5900961ffc7ec86470c860c5c3b38de706620cd41f98fbf84163efc44743f398022ff413e82871b5a413c1cb826b07e60b22827c25d011e091220dce590096196c32386431802394c33186651cae38d435786550836393c7f6856111b224244a4904f20a30c5c7ec504f9c9e1e7c3b1441b890615143a7841b0e920edc798504d8ac2412e46c903d0eb9412632d901ca08f199c72b50438ed2196281dc04d1fd9404638983969ef739447bd866d20221e4c8158e591e9238a43e787cb1c9e395c3858e030d22085c70b903b1c6a410c7218699208b11b43585043a02240ac72c8f491c52380c348804b0f96395c38587cf1c9e1e4c7f685612086236434a89091caa25243ff875ca07730045fe80231f8614a481d9025119a1fac6f38909123624fc325872d0d720ba4375826b04ba0fe41b38331066a0e5a821d01120563d247148e03042e385c72c869100961f2c72b870b0f9e393c3c98fed0ac2234c46c88d111aa2544484894f128a24544a4883f10a6192c3ae87630d721ff43ff82071caa406e384829d203636b2812c049204940467bd866d2042404281bc8b9129540467bd90371cb2390c026868f20021a547018e550436085c7148e172022393c7f688d9121222347ec8317041609f41438dad07f2410608d82cea07f254448a864a9e7b1ba437687f11e791d9e3478fad0ad223643b3903d9212252281bc66d203b1a5c3574f7b9ca63dec34c901d0f2640ac72c8e03043638a43e787cb1c9e395c38587ed206e40ee01185291f861c9c418c831119940e64a78940a06f38d481ac46d206719c4358503188da19c4817c6990d6140ae3e29016a03b3dec34c8e53203a409c71a80232056380c025902f042e385c10d8fd91c5140be72c86911c9e0c5c357864f0cde395c3cc870b1f862334484891b111a2524325820b0ebe1aec816c27d0ffa1c2472a502ba04e38d40118e4f1c06012c10d8e2920461e3a814c84100e1409e34c846d1f1d40960118fc320471d9403850218d321aba80fc7b912e140767bd900d88ee1ad27bdce531c8640343c9804d2032393c7a48e290f8a1f2c72c8e571c061a3c7f685610e161fb446988d912a2242449d89490e4e1ca43b185250a5214b417483271c6a374c6f3803f1ef5) (ReplayFast.packedGroup 6 0x158438588d911a224244a7894911f61d8c3ae83170ffa1ffc72a82170d2a385c14a8dd307f20d9c17d830112ca0a6c14b839692cb1c2416782c90d861af40938278852b14b42d140eb9ca203ac03541c58ca61aba075c0eb00c236b47218e031a3a01cc02281c51c9e085c70b896501e60fe41b58295130925964b288d1129e20fc68e8c0117fa01c400f8fb51ba60236093808c92cb393c7218fed1cb21a5c82741c59c863fcc7f7807101e603ec0e28e1681d7379c7218e030d2601cc02280eb1c9e158c21488d7126621944b28e1713ae03cc1fc836b062e06040dc8f1d03ca27de311864093af390c3498e4f1a3a41448024965842e34720b8c31720aa0d7c105827d058d03ae6f38e431c061a4c68e8073008a05c407980eb1cb23eb419388d9042e242470b888d12c7082c14ac27d204103ae0398d1d1c0605c4079806718022ff410b8e1707f20db41b5833706660b3c075829503ba0ed41cb41719a3a3fcc7218e03008a4022039ce43008a38a44b9805d00b6379c7018dad063a1a4c03989d71c9e158c21488d911ae2424499888d10ca082c0c0821501a2385c096896302e225aa039ce030d2638a402e8de7063a016c6d6804513ae393c2b18965085201cc46c88d7121224cc446886504160604068901e93af123c4b2c96501e602024b2d03d12c925ce7148f491a3924fe33690029207190c213485381a2060226cc7ed15b10246338866f1c6a409472b406b9ca201ac68e809109b203cc3b0c47b01011566018807889b30244079806b1a3a394472184d9062a01fc03b8e4f090e004400d80311c6a374c2958559130e380c02c86930852234c46c89511212231c4a489d70816395c323865b0f961abc7a386971caa39643ff879f0eb915660358d1d1ca20244079807f090e38d418a885289b3390c0798e2900fe01dc24784870062393c71a8dd30a56380c02c86930ab21d842b087b91cb215f434b84d88ec310a4468894f11f61ee42d1457d9c9e38d46e9852b1c52395c1888555151102460358d1d1ca2024434c847b087a156c48187930afa1f3c3e287cb1c9e396472b870b00fa380c01a803113ae1a4471a8dd3119a231c29586671212254449f894911fa1c9c7ef875c8afb240c3c9869908f610f42ad8e29208a3e6c2c1857d1c9e396403e8035006238d46e9852b13e6168c4b985510e821cec480860113aa27f448489f7069a25244068760a08b240c34c847b087a18a403e8035006238d46e989730f921ef472785890a56145c4f9502b824204546bd8dad010a09fc0288f9f84163e7c06d4ff78ef20d0a481c47b0d6902460358d1d1ca2390c048879312061f3c3e287cb1c9e396472b868f0ac21c2c70180591fda234c46c88d112a224244a788c71276252447d875d13ae01f42438e350cce14a43938fdf901a16824ebc01b006a3f0c71a49039c86240c247848713ae380a551c03100ed275e7148aa30ab338d47278e290f26374c2958fdf1cb21ef472b831105de275c2aac5550b9e15627efc6930ac20c7c7e2c52b0056168c47e890112a2242446389490816191c3b14903920638a4701902b1e49263e3b68658920738a43c98e431bce015c4c7848f090e393c71a85631c060c744818dd3154700c4815807693d704b470b4903827214ac0bf85a310d222e4481498f9bce38a47218e03063a27741a187c30ef23ebc72749739ba638a472b831105de27520b8c7790b150246728806b1a3a024472186b5091e121c7278e3502e2214c4b88077002200c46e9852b12d2261c4b585170aa2182c3008973102e25b24c3c55b0ac23f140c948539c9e01ac68e8e431bce015c2b18e030d2610a44698951118e209442e8077003600c40178dd31af604e4295800b02ae026420341719ca201ac68e8e4301221ad42438e35091e393c0908d7b004e05c4701869300b204b408a8e171b5a021413f898506d6073c0c68191026e156c00584291fbe20ca0b8ce5100d6347472186b5090e38d40908d7b004e123c7278de700ae158c70186930852236446a8909128a2234429869300ae04b408a8e171b5a2214042827f01ae05c410549858d260c5c19c820b1cb2223c7ef8fec910b1a4c02c808504fe3e94419882f104a22e4484895111b622344288429041605e406b435b8d260164443888f12a222e446388db0852156c2e08ff70a8e009c71a424181b6037e7ce88d4812338a47c7835b1bce1ad42478e4f203e390c35a8e03090e38d42478e4f1af62ff410a8e17022e36b43dc80df0d2a1a5c72a8e59050e0c7c2b089cf0122279206fc7b91c861a4c02c802701be09f416186af13d619bc72b8fc306a2221206fcdad139e0a1c72a86af0c9e19b43848e530c5e12b47c58a06812301d450d81850032037c12080911303177c2ec858486b73e3c6bd8e291c8605bc02b8e030d260c741ad848f090e393c71a8563004e10a44698951118e3f0c72b866f0d5e1a5c72c83430b161e9c551435b9c5240f403d898f130a00c41ad835d1302261c16e83ad061540f67018e29205704b410a8e16a027048c03b500f918e254402c900e9f1f00bc09080769ef719bc3594f07805e048403c478f890e3e3a1f9c02b0a5604e4205817f118a06ce4a7886080d739441f981b30d3201ac32d90170f1e1f2c72b8667208a38d23c7c1b300d61a6432d86ae8e4b))) (q (q (ReplayFast.packedGroup 6 0x24a47dc8e3502723ec472c802b0cc21a1c04c842711a6254446384091fea25cc33a8e528133001409c802b0cc21a1c4948c0117fa0ba421388d312a2231c412885d0812002c0aa84a5013209a24b9c92918022ff425284ad04d309a46bd494b800a1e4c4a5831706d608641fc8e16929700144f183391fa525064a18e4f1c06390c4a58de71252393c1fa89fb090a38d400286610d0e25021fac0050d0e1f1c3e68e591cae1c2c2b483f51f59252e7218dd31252001434389731cae197c4e48e35005614c44a549c9806a12147d549739c8624a400286871f7238d4330894192821a9a4a5cf7d0815252634d86bd0cb121a60bf8763206e21a24a1ce29000a087470149418afa0012134c12304d2065249ec21d000924ee41388d29253001468e821f1c05246648688ef92a623ba219c7c1086524563308fba8a973b741f5453f8a9614fa445c3b7072d21ce002884f8d0e109a3d9c56308511d7e2a385c08d931edc002457d8d0e3f1a219c70f0cf64052206c7ff14490606130839681cb1fb4583407f8f3a0012039c7071e410016002843f086615f46f38065081a347403f89eb0556001421f8073086615f46f380651ca2103468e83f303021f3c3e5807d006a15547278e571ba614b403f8e030d920c5c1038f99139203941f082a107160df40e7831306cd1b26002843f00e610cc2be8de700ca39442068d1d030201fc0798e030f8a3964348902a8afb01cc72881810f96395c3e28e590e16380c34887cf1c9e1e4c2198005087e01542b283270ec6252c45c88692096374c2068d1d00be0fca272c0650b0610f2206c0731ca210cc34c8005087e06043e78e4f08ba2462039ce5108661a64002843f1c52380c4b9805f087a156c43980731c9e13943c9857d0cb619c4337866d1c6a395c7298529042a385c3af8e590e161ecc34887631286254448a88c71276192c20686c90e4d1ece00d802700f6048c6bd475f9c0638a4728857d0cde395c0398e4f0ce238d429484e50866001421f869912e6017c21e88730ef20fcc3af47678c12154a3afce571c52374c188855505de29d2272c0731c9e38a42198e51000a10fc4b9805f0ebe395c3d9902709c901ce7148e030866394434c8005087e25cc02f843d10e6156c3b38e590d2201cc3c987c91cae1c2c3b1894312a224ec44283f31c6a374c177898480e710cc4b9805f00e51d7e2198005087e394434c8f7a8afb39442198699000a10fc35844e587e615f2039ce51000a10fc21986990d6619bc72b8e290ece0fcc72c8dd3062201ca219ce511c86139402281810f261d7c68e805d1bce380c34984331c521f3c3e287cb1c9e396472b8563064e213a219ce4309ca1d7c68e8e030d26016c6d6805d1bce0114728831d11161a5434b8e551cb20a1c2b484329117390c002843f1ca2222c7278443123340cc71a488b89ca1d7c68e8e0300ba379c18e8e430d2606043c980451ca21f0c3e48e591cae15a4427c70b0ec6213c4a3475f8302390c0028e5108a2406472745d992a224a2272ce43000a10fc728818109ca1f3c4a444e59c8613942ec44338866082a2ecc0051c9e110c71a843f08a2221468e4581893e17a2272ce2903021e4c7218005087e39443e187c91cb2395c347870b202e34741f98dd305de221471a89851272253c4a084e50d2a380c72a831f0b0113963e48e5705de390c3e18e590d1e380c02c831f0f8639643e48e570e161e4c3338985127a24e4499894f1232222c4a0864b041616043af86b92059138627085d909c9261633385310e5925960dc818e9293393c22884431a3a38d4442c03500f9213e49988d708551e6e09680808f1f253c4274543849a1994256905c8867223c45c88db08550fce018807c81d719c40754297822a01e20c0ce51000a10fc35a40eb8a8e3fc2048c959115e0dda039c2ef0f36276a035c43f00f90016728806b008a01cc032805f00c6380c6f38d1d1b5a03ac04887930f9e1f143e58e4f1cb2395c19386910aca1c2c3b18947129624cc45c888b108a21a4105817f030200140688070812303ac0318dad00be34740328de71c061a64022900d1c9e085c70b90271c6a0a5c21985431cb20c9c2b286af18022ff432d809107e603d46e9808d1af5150e6008bfd0d5e1944048878d01e603d419983371af609a426ac3f905a10a5e60086b31f4e19b472b8e530f561fb42948ad9158e182c3f940eb9c06017c68e821b1c5101ce03580451ca2390c03980eb00ba379c701869309aa0a5c2a18e4f0ac610a446c8909111a0fe4096875d86d60c5c7e74543891e1ad226ac6930f261f3c3e287cb1c9e396472b85631fda1c2c1fac32709a90a5e701805b1b5a385c13f804500ba379c349800d00260a5c72785630852234c46c89511212231c42e888d04160c5c19383691cb20ba434b878f1c6a0d6c6e983071cae3f0c2948667004e10146bd84a50362048405f435b82720a6e295802b02b10a5e701805b1b5a385c13f804500ba379c349800d002a3004247831501e604846bd82971ba63f7472b829b06b6082c18b832706d20dac72c830103aa1a5c7f281650d6638d42a18f390cda394c13d84c9049a12b43f68a568537196c33383f51e9e38d214bc139004a2212075ce5100d601cc7218c0117fa3474701869301d61e4c3e787c50f96393c72c8e572076) (ReplayFast.packedGroup 6 0x295e6bf84571aed286e23084551c7127f631a85c292a3254443249fb8d3a10f24f5ce2d0896389a4ebcdb1089636aa4c3ce150896386a4b9cdb108ae36a24acce0708ae37fa4a9ce1b08ae384a4a8cf5709f5253e6d784611b6125362548f3e92971f6438787d6928f112c2208e38928b009429584a9080d250e01288269283175c2ef84de927b14b4725491b923639142258e5a926f24dc70d82151c0d24de10e822f1bf524d649a8e45088238da49ac455089238ca48bc5cd122d24ce3118f8a92530c5c0c8491d9bae112c6e8400b9de2002a48dc4610892391a48bc5d109bd245633a8f3c92231a6c7de490f80ae3eca484c4511f5d0c8602b8320920f01847844905805e404a043c05b010d240634a86b0866b1f3419a48e98fc63ce23fcc7f90b8d06b60cc81ac8377066c0dd41bf833606fa3f7c7db0fdd06be0cc81ae835306640d441ab833206aa461c34b1da507060cd81c0837b066c0de48018fba20022a4c45b0a912206461888090eb230c43a48b99222243a419c8b91065215645c8854908f22e4423482f921220ba470c9091201236648488d890cf242443348dd926a2382449c9351125216649a8858914b25344524891929a2242386c9530e1920ae4a9882a91a3254c46e413b92b204ea454c959115123364998946918f2514474484b92a2212a410c94f10411c3649b870c8c97247432548b59236192a459c9170c95172e48385ca916324142e54377916a0dda42dc8b306ed20ae45883768277216c09d400b9056002a414c82900152086410800a905f20bc00548339066002a20dc053083522de02e8f8e915f114481d48738fce3db2432c0591ec521863f18f3090bf019478241498346052238dc7e70e35200e3f28802900b1f9440241b7833e06da362c7e90d891fde3f187f68feb1f8c3fa47f38fc61fca0e3c1a1038d1fee3f187fa80e718bc03944e58d3e13923c1c3df0f05031e3f280c6896f014c02c8da280ff12dc20e4005800a390c03f80591c051d3628b858481071e3c46240059c061d344948083000a086470b812d1e491d3649484791c9e217c3a68e0290bf020c00287bb0f461ebc7148e591cae160c34f83391f2921762928fda8e9b24a43a680311252020c02e894a8e9b10fc002892908de38d4330868908f2393c6e986c98a9209ee7e488cc84eb09d41be827a8abf1744271455d902a2a4a041ce03000a21744948de71c06250c0418dd30062015403f805f10ca01da192cfc302af3b942d34087822e01da041c05500fe24a4364846f1c6a10fc3a68e4f069200143448bff17f604e429585490056233446288c7119624244a7895112662234410886111fa217c005835b02ae020c6d68089010e0c9410580d302f50c961d18323064a0ddc45b88af1186256448388a305e61ebc2d185a70abe15742f985ca8107015403f89290d9211bc71a8139005600143a68e4f087e1524462894f1042002c0418861119a2424446805f0d1221cc105817b043209f40dc8e17111f045c078487380aa01fc49486c908de38d43a68e4f000a10fc2a488cb1266217c1ad82e9062e21741fc836690d3116c48a46c98e9a393c494805500fe017c002885d1252001403e8081006a045c71a8dad08b61b223a6c92900aa01fc00284790e9a217610c8e168e9b1e6c4944729822e0202364c929000a006c018802f1ba635ec09c89151f4a3d14462464f810a036a2a4c02b12290fd600b80bc866f00d424842fb8cee1ca20e4c05d104905b60b682ce827b0f6c76c40998062209203fc005027a01fc3da8e4e80ff026409e8793000a1b24714807f1cb207247f142699172223a0e4c549060e1c3c0b3874d066a0ef4309864d0c9e3cb209ec0051c8609a4727844f12520264018868718022ff4701813d07ea07246f385630852286c468858b129e086447d8e170b4621942928077002a05a41fc82fb06d60b4416783371dad072600289290062017442e413d9c06001472182691c9e113c494809900621a1c6008bfd128604f46f38563085223444a788fb0b46169429286351282385c4328077002a05a417d836505a20b3c76b83e103c904f64a180051c8609a4727844f12520264018868700ba04f44c3842911a2253c47d85a30a4a201c0b48361039201da1fac005043a38a20e4c1c91df909a64948099000a390c13480050d0e0fd4701893d1c52250470b886507f20dac18b8fd110e52196096892887eb24a40188e03127a38a41fa8de700ba04f47d585b30b723c541b081688133001404c87b510d200147218099089e164470189431ba61a1c35189fb092225cc6f385630852235c499821910ca385c828904a92e724a402e8929006a252e42e800490d3026470189431ba6390c4a588691bcd252e002844f0d0e158c21488d111ae253c49988fb10ca168c825852d064e395c3e08e5890d300147218099089e164470189431ba624a4351805d10d239643e08e570a5a250470b894b006a20924a5c4910aaa27ca4a0c219000921a6002844f125215847f688d1129e23ec2d1852b1c6a00d442ec2191c2e209609680768667127c26240999252001404c8269887e380c040821913d505563858569064e21a204cc9431c9e380c6e980051c8625044a58de71fc61e4c00282191c2e41444948fb91c6a04e40028fb11cb23f641998337000a)) (q (ReplayFast.packedGroup 6 0x3f3a68ec90512c604b41fc88251ad600442a4818f118a06e43c78c019f9a03724b2cde11afd258e04287ad004e2594462491d81ae11bc02f8479000a38e448289631bc602646bb80f91b9e04b448e897112d61f042b28e4092c7017c4828d7701f204b402f89051aee0214344805100ee00440c7819303720c5c06c8f9d1112258a364c05101ae11bc02f8479087e00147218d1d0d9224146bf8de1180237aa6f0c4a9004e021407c8a5712ca149429588491bae028c01881a7100d295e07c80850952259452b46c9825a01dc01886610d1208743648dcc91fb248435348fb827200ac2958e2900a223f447d8eeb104e06cc460840b02f6190c069820a9ba700ac04284a9158d36b61368e2e9a3b38e410e8e249803021401384a9158e02646eb4ac7827214ac4108a57918a101a4b2c78f1042036409b896493fb1eb46b549eb8a5a169a4ebc1b9062e257a4c3c56312d525ce2428e3292b3166c4b5494f836214940b3494d8c6e25b24a3c603097d24de25284a7018209b472e49358372036248ec5551c7e14b44b448eb810a009c68e408381b6020c20348859c5a35d472b8e249053386c7098e571ae505760ae81488f5b009c4a644f98f261f146db83271fd50d16333840a82eb18dc27a40d781ae27e20aac63107ba071a06bc0d7000a055470b8c010ce23cf20aac9d71e9225ca06fc7cf0d69035e06f80d7000a0d140ba808101e61e6c09084f9009e20a422081550f9e170c0ed836d06d60c5c3d68d771c2602146ff88558d2609fc7cf47ad85ba3ee433880eb1eda0c4c1bc834682ab001406f834502ea035c04080f30f36048427c88290882013c0aa8dfd1bfe35c47dc867101d602147068f4f1b92149409c802505de0566005815882ab001406f834502ea035c04080f30f36048427c88290882055479282151c250556027879b1f7203ac18888551c2238846e587ad05de276c3e1815490ab013c13f82151aea37340428139004a3b7406d41558d2638846e58e2302720552414c04f010204843cd80f3000a380470a8d7904fe02146d687cf0b8618d4414885501b520a625284a90ebe38ca27ccde51dca37746ef8d6f00a61d7c13f8085094a036c10a878f1bc223943e789fd09f11d7e01a867108390fa633187ed0e5d05d61a280df01ae00144a383e9009e23ac48d808101e624d44f58121025a22144c38a67010a09fc10c80db1f3a2354444842b041615a40ba8e6910521f1c012875f123924d6040812d126d246e34486931c8d23ae700844b1c0d22166bf844b1af10d1606b800500be0d1478c89fb087a1a04442804f00fa020401a802f01e6256452b808511d60a1c7bd8e6908ae3902475ce6508ae38f2442c8851db1037e00280df129e36bc70b84491b55037e002893501ae374c7b1891b158e19c4027808101e61e6c0908f211c1602147b688eb08923814730869304fe15a406d80df085523ae3388f6d009e380413f88eb1c9a3dee1938f9e9edb1a5c3e286b291d71a0434886b30f8a393242ac4f910aa23aa6e9c0051ec61e6c6e94f63926a3d2601a8fa09e8b19c43378de31bde00ac7e14f3d9202138279ccde11bba08546ef4df19bd215846f84f319bba37ac10c8dde9e4b389c2208e249e4338642248e149e3b24dc7168dfd04323842784c5311579347668e894c9e0b190c2044ee59bca11046f14edd9f3a20a276ccdeb08ae378a76bcfe108513b4e2958abc9cb3127c2604e57804e253472ac6871ef9394e013894d09ea286e46388c8926b24d402f8f19143638dc22b8e5a9ca335bc2b18d7c9c9f02144134e4b8cee0cca721ce2b1cb6087470249138a9a244a71acde91c5318dc2d34e1780be3c62705cd79089235f26e9cdd31b5a112470c82151c09380e31981c69bcf18943204dd39c4e11247154ac79bd211246f2490397ee2fe42f443e99bd6112c6f240d7800a01747d58011003600d401783e9031e06e404080f301ae1e6c4818d651b5212a46d18a7990ca274e46a88c709ed240e5fe885180a635c46ff8a89010a03644288f9d1dd62354153c9030811035e04080f31f56004402e818f0372064c1538f19005e04b470a8dab1af2021418b8e011b5a014413f833901ae39347ce8691158d189e3188f8a87d301741538f191f5600c401780350022001449a818f0102189c09681d1039e170c3e787c90622001453c84411c4a373c7098e3f07d20bbc4e94a79862200146bc8e331ba2389c70a8e4b09520fa41778f8b14f136b67008e27042a3852313c5d70b9a189c2e185bd1af71f242ab4c019b5611046d4495381fe03e46b942a7854e00147d58011006a00bc4a9801b180236c46d58d651b5225344628f4310ca368a68ec8211189300604080f300ba3eac008818f03720a9c0028035005e254c00d812d14ce014c5fe8d711bfe381c042894d17ff020c06c4bfd80a6219446a8f9d01b20374042827f1ae5299e7238e0104323852153c0051f56004401a802f12a601744fd818f032602041ee8631025a138c153849f14ce36c46d18bfb84323692533cbfb1512382c6fd828314cd2fee5fe821904fe38e45fd8d7e97fb387c7098d73050e2fee2548a6692a701744b98a57128e03e4042843d0d022564028818f032602040dc8317025a03644a98f9d04fe2b1e444820a951335c42548dfe928f251c72384571c65) (ReplayFast.packedGroup 6 0x1a4c15588fb1baa00ac09c84071066149c2978089019a032c105890f063a08d42b388911161257e002893712e225ac4b386ab0d52138448b8f8b093e15a431884bf1cc2257c35e898e9c8703e40514e35800a035c21f848f12da04b443288d71e0223544638f9d11a6212c3498051090e39240ba80f91c6a00c403b8013002a001447d8e511a3938d600280d7087e21944b6848f0d263924721800482eb04b400280d708f6123c21f80a31c6a00c403b80131cd206c405f84a502e939a60028e51133138d606b848f087e38d40024e679b8e00ac2958407094a129c0ca826d1bd9392609688db04d2014402e88b71c7a0044018818f03260c5c105827d129a03e40d98d6a929b0b3c0e9894c9c87219446b8f011c6b38d42b18d1c9c6b371c2958e34928b35bc4a28dc69bc314ac203496d81ae10fc002886511ae3c0446a8f9d00a2121c2478e37126a03e46bb88b71bc6158c2d286371c6d24d606b8487091e38dc096800508f624d46f18563133124d602e88b71c7a35dc0088085126a063a48dc563209506ce46b8f0111a63bac015852b0b4e13bc20341718d2e1ef435740d9825a035c04c847b090e38cc2478e45000a036401788b71bca2414009801512da05c4713892507f238cc722843f02f623ec6e8417b827214ac0158051158e101c06588c5119606cc778817b06b60c5c174836682e33914719843f000a23ec0b88dd091f706c405e8165017e09b43048627893e12fa0b8c31d11f5036606b809908f6123c72280051af203e44b6409981ae10fc00280990c4e03645c28b871b4636c46d78dab1236121425b8da90cc204b480787ad1aca22dc3538d9f123e23047a1821d1f5a369c6db83f90f8e0dac0b8836c93fb0f7c1cb40d98c4e026406b843f000a04b472184911bc2014c4fe891b10ca036446988db01f23bac1348e491c7235fc01788b7120a37ac00980151cae398c1368195017a12940d88dd7005604e420488270cce0334733820b062e0c7471683f90f9a0daa72bc4a70cca101420485250056401c6eb4e49825a014c4fe88651e86247c48d8e411cae087472483f917fe38ec13682d09caf014c4fe88651e86247c07c891b17fe35da4fece071bfe1a1c48ec6611fd103666f08053025a10fc48d886511a6235446d884b1f3a231c13489fd123a38e46f580a31afe03644ebc0dd13ae082a06cc27d1cae398c25384f68147021401384a901b2028c27a81b9034e300631a81de923b10fc6f088651e86247c46a8f9d1236014c096821d1c920fe448e8c009c9338945ffc6610d4d27f643288db04d223547ce88d31236014c096805d116e27f45ff80dd04fa087481088849bc304b421f8e471c0238cc3448051043a198471383f91c9203e46bc88b70d4e379448f8e4d1bc1392621f8e011c8e38cc10e8e2707f204b47348de5123a3922726c317064e0dac3e38e4c9c931984028868902e635e43538921123e3bac3c780dd01b209f400182c71e7e09b42538e48923b06e40f285bb12e105ce028891d11d605cc4b54e699c6638040288e4700ba22dc732c9631af1390e096843f006a12147028e5b1c8a246c02888651c8623547a183f9104a3e7448f80131c8239747e58d7d01f202147e680da9caf09b41654bff9dd601440dc818f03223e0c09b83170416034c4138bff1aee00ac6b54bff8f5a00946e74925894a129c0ca826d1c9123ae02888ea923b02145ff87ac8c4f026406b843f0b22124401a891d1b4636c46d5891b096e04b471e8d9f043a369c49283f91b56158c21488d71e02189c0024925930e36aa48ec0d7013216442488035087e00144928e071c02014c34384271e86247c7208e09025a38f46ee891d01f235c413684bd032924767008563123938f602e8076924b035c04c8591092200d421f8005123638f44928e4710ca235c780812d07f2209402e8deb0ac62664313c5a50c6a13bc31381e49333164448b863713ee26624fec05d120a35fc04280d90372063c7c181371bae00944194925806a035c096882500260174492493d8c0a1fca492c43f000a25b407c8e651cae27f46bc8fcb1c9219743538923124a231c78084f30b4e129429280bf084206c433d893d1ba1395e6f28e5710ca19747eb4e658c6e0012313c6271405395e6b78fcb1bd925b600286370b2225b448b89f69bb3149421086770cf637642968e6a9ca714942104e3d80a2026448d80d70b22124401a843f1c7a38b4723886511ae236c7c98269025a01dc02e8deb0ac6214e18e896b10a6082a71ec0d7013216442488035025a01dc009891b087e001410e8e2710ca23547a188c7123e38f407c8d751f9638bc720c65d0d4d38f621f80051c5318dc27d4dd38cee108268ec6370b4927f6432856311ae3c042d2409981ae10fc002847900be11bc04c8da31c0e3814364c9051ae203e431b8dff1ae22a24729409981ae11bc02f843f000a02646d88da90d1219844828d6504f61eb204cc0d708de017c23c800500a21b2404c8e5b1c6e24146be80f9010a1eb40138963118a37a43c7882101b205cc48ec12d12d5026606b805f087e001448e8d1d0132017c482805113fa37ac6eb8dd31afd27f6344866104f615244fe4d1d80be026468e4e0b860e153a68ec05f120a01444b286891a3a03cc07c80771ad60fe400885490326231418b8de19182)))) (q (q (q (ReplayFast.packedGroup 6 0xd42b1843f10ca3d0c48f88d71e021a4c7208e1d0cee18dc0ba85a1094a394a0d9c86511a6014c02e88b712a62ff46b981b9010a3e0c0c78dcb026e250a04cc09901b9032e04480d7087e00140658dfb1c0203fc23d805f08de381c7c78dff151235c40bec4f714361eb20bdc665010a009c126816d814a3bd420440cb800a035c04480cb14ce121c7198e1501fe10fc06c8d79024225ba06cc27f01fe014406c40cb887e11e423d805f08de3e3c0658e5b04323862065c9530196086413f80511c7235fc06cc0850952036c3c788e509ed032e70d8e131ae61a243da8e1b0f5a3bac4908bfe814718d40f04099837224a4105408d8d2a4002044c0d7087e001404480991b4605b46d584b7011a36bc24784851b6236a406584a901463592046c0d702da36ac349812d170e2e143c9843f000a1ee46d383f906da0ba406c84871b5206cc6cf85630852234c7758f0f06b63674018808d00ee359400a84f482db11e423d8daf01b31ed46d840cb8cc21e4c27988648147048c25284a7032a09b46d9409981ae10fc0028099091e11ec24380a31c0238146ff8053025a03646ee8563084a234c46a88d71dd6212c7ce88c71f26390c6b8802f120a004c00a896b019637240d8905902ca02f4252852504da10143328e08819704e4015817d0196209a051c0d70132121c23d848f011210fc0028051025a028c7228e370d26219446988d511b63bac4258f9d118e09a47218d7d005e241445b8013002a37a449b8a7902da149c6ea416d9dd6014409c802b104e102406686650416397418e826d09aa38aa051c12d01ae121c2478793087e00140bd869310ca234c46b88db1dd63e4c13480a301f2159c364852f006201dc009801510ca236c13488d71f26234c775869300a21e4c3ae816d0362416405e8165094a09b42928609080a12fc33285e70bca37b404688531c5d05b60288b5916ae35bc429816d1ae91d763c985970ac639446f890590d2e1294357865b080914be3c9869310ca234c77588db04d203e436488d71f2604b4028852f0eba399c42981731b9a2e9c5d2816d87f20dac0b6836c8ebb03e443288d31dd625140b98d6a8d9304b4028805d116e38f4008801b03263f0c18b8d85041619bc1438f471b05159e349812d00a22fd45f98d77116e378c2b188531c4a0fe4046836b1b9e0c5c82540a380a205ec00280d7087e21944698eeb11aa231c7ce884b025a11ec24789350146159c4ac8175094a39a401789050d92004c82c46c9825a035c23d848f0f2610fc002852f1331159e096805100ba38f4008818f0372037413e894c8a5f158c6f88dc70d2e3d14357417b825a035c243847b091e1e4c21f80051c661ee4713852f07f22fe45fb812d01f235e449288b7011a37940bd8dd08a5f1e4c4cc859712d2138448b89411e8e19bc2a741738d26014409c802b104e032c487409981121e4c06b843f000a04b40b980530a5e2fa45f58e070d0e109c46988d511ae212c7ce88c71f26026470284851bfe19847218d710f6e1e742798dfd1c1e12941fc836b20aa0652219cdc906631494015840a8133381c21187930b221e8c3d780990922383c70683f906d610cc19883171b92246c6ee452f80a60014096879301ae10fc43288d311aa3bac4258f9d118e14bc2b38e5b090a38e47218d7f005e241400980151cae398c1368195017a12940d88dd70056101c29285bf03b20b422b3c43f000a219446d82690d26014c09687930ace0fe43ae44f391aa231c4698eeb080a13cc29286350b7d159e21f886511a63bac029812d043a38ac24288851c4a00bc4828661002a159c79f8405005614948038dcc8acf12942538dad032914be06b843f000a219446d826911ae3e4c3498053084604b43c98591092200d471e87b5181630246f5856310a638b41fc836b13320c5c07c904b1afe02346eb4173800a035c21f81731c0e380442e805f08de1b220b9c00501ae0224458856702e6391c23c8e5a82e714bc0968793087e23ec23c8bf717f237943db8e2707f239344758dd1011a05cc6bc48eb8d12014409c802b11d635e44928f3f118a23244608821118e082c06684f691f737a4722805f120a35f40b9c0f902e5159e45b856701f235f423c8d789163014409680d7087e00143da8e4700be11bc48280771c7235fc4b2801b006202142548deb158e375a04cce0701323812448c4a71e7d159e2b3885d9c0211e470245678a5e0174028856708f23994723456780a2396c4b18d7c8a5f14bc23c89728a5f39142378e3681331eec6fe408981ae10fc0028099091e11ec24380891b4636bc6d58da90366367c2b18a1889f313e43e58db489eb009c2548fc3080e21746da41b3825a22dc71e8d65003600c42548d9d0a56403c203417590ca3d5c27a408981ae0264243847b091e10fc00280891c0238146ff8053025a03646ee8563084a234c46a88d710963e744638f0102ea390c6b8802f120a004c00a8dff1c0a00140d988fb1b91036602e88b71c7a35c4008801b01f2063c0dc88508113035c04c848708f6123c351843f00d2001402880d910ca234c46a884b1f3a231c096896d1c6a390c6be802f120a22dc00980151bd202244af45278362059405e852504da10143328e5c81130014028886511a6212c46a8f9d118e390c6be8937180e300c46d82691dd6) (ReplayFast.packedGroup 6 0x3afc07f842511aa236c7ce82691d12013c0e48e9504fe1a4c4eb44f581ae366c01784f48b47134475f44c9805e01e206bc0810b46371402d80931bf23b0c264882901ae3af2414cec31bf2168c6e2805b0992108c2b1858b1052207e40f8ec49053024c243848d1d723afc25b84a91325207e0e487b39d2a1d8610c8e88899310fc0e48e95020a3afc23a84c9091a2a8c75e8eb91d8a376c02b8563004e1a1c76b88688b4702040e48e9501ee37e476185a31d7a162c4c3475d8cfe080a2d1c09301af11bc23a8eb91d7e12dc06b44f9855a25820e4c1c91d11132601a848100f50b1e33f8200839304b42d18ec3058e07246ed84c91d8a13e402e84fb1d7200ac2958081091a11ec75f8ebd10ca234c775840b080e196c33584a91cda366c01985a584ca080227cc4c91d8a37e427c87611d7913e60e48ddb0b463b0c09c82c709f23714028869306da158c46b890f1f263c040dc904b062e0c7475683f903ca0dac31a85a48993168c76182c70392376c344821d04263ab47368f2b00663b243d7852d09923af471e8df90e530db42b186c9905a235a2dfc139010a00942df44c980be13222dfc93b06d9168e16381c91bb61e6c24284790916123c75c8ebd1d7e3b14015886511a63bac79f87ad094a366c091819504ca084c7364559806607f2180c1310101002e015813900160d6a163c43f0f3507261638ebd00be07247618479025a1562163c12d1d1202040e48ec3090a3ae42478ec509163afc27c8dc500a61a1c21f842711a63bac3d68d9b0062087475682131cda099418181fc839300c416381c91bf10b1e018812d1d120b1c75e805f00f211ec2648ec4858f3a2409684f91b8a013c0b785630d26168c1fc8081087e0db446b88db1e0209a47e783170b7e0d9c0f281e706020c0c04481b1070a0f8413c82c68b7f18d4040843f062e0dac2d2c7930b49168e2c8816f0846162c2b18e891d5a0d0c18e89e08b4311ec03d44f980b6045c2d084f91d71168602d88251d121ca421f801b006600c47368ddb0cd6084c762848f08f63b0c75e85678a56403c205454d80b6045c297c03300ed149e02d807889f700d4243807a89f300d403b44f580b601da279c10f00ed132610c82131d2a39b4261c033104912de26185d1099110ce0158de086db015c3d943318e621962153c7a71f8909063858fc30ec623344654083810a12a404141b3804e12a40bac4f711ce23947758f43054d05ce029841b0506090206ec1490031035e2548966819717742f384de8133153421040898c62071a001c0d70112000c6d18da50132000c0448da5000a03740828d65116e367c6d180d7019636ac34984b7087e158c21488d511ae236c4ae88cd04d205cc6d882151b4e13e415982bd04160c5c1938db70d2e1e2c7ca87fd0c6e36d43d5881e82e7000c6d1808917f503760018da301ae02246d280dd013336bc247809881bb000c6d1800501ae02240658dab087e18dc4a840cb9b4a11ec04cc2191b61000e04480d7087e00140658053000637ec07f80991c0a123c2428e071bfe1a1c330842711a623547a18eeb118e247c06e84fb09ee1a9c01781211f1e18d42528793002616fc82c843281bb03fc54484f68133035c21f80cb000a014c00180891bf602646ee8563084a235446380ff1c51026607f843f00ba22dc06e84870132381a06ecd7100a637fc013885103723e0c6e4852b14ad026607f80530d0e109c46a88c71c51000e0658053000a035c21f869310ca235446d8f9d04d20cc4247817301fe09fc06d80dd0416026404280031bd213cc6be40038196014c06b843f000a219446d82690d2605cc13f820b062e03fc46a8f9d01b6021404c80dd118e108c001879302ea05e4193896b1396048427087070f16361a0bac0ff1ade04844ac84fa8007032c02980d7087e001443288db04d21a4c0b9827f041603fc46a8f9d01ba235c780800302f23472001c0cb00a6035c21f800510ca236c134869302e609fc105831701fe23547ce80db010a000c04c8331090e123c4698eeb0846022479c8de31ade3f0c0908def0cde1f2c4cd897f1be21384387891082e7035c1988487091e10fc065800510ca236c13488d71f26234c775869300a602240d98e191c26377c2b1817501e6254c0b98853005e3e3c6e58e11002600540d8905902c6059425283070a4a3884333840482eb032c044800501ae10fc0d98ddf0662123c70c8563090e384c43288d31dd613d40ba836d1ae505d601384a902ea167c20344f58196022400280d7087e06cc6ef8331091e38642b1886511ae3c0468e433181ae10fc065800510ca236c13488d51f3a1a4c0298089066203fc13f80db01ba082c04c8219010a3cc46bf84f382f20db6090896a8663035c21f80cb000a21947a1891f11b609a446b8f0111a63bac34980530112386c0d98f31043a384419880f312a600bc7c7801306da38642428e130cc22ffc3c984f3094a416405f8dcb005604e420588270a4a03342df820b03b2414a1b6ce1b084610fc2c8856309221ed47208e1d097a41646ec85a28663022406b843f019600144328e1b00a63d0c48f88d5118e234c775869306da38642428e131052198401781211f1e004c5ff879309e613ec252863520b216fc1988dca86db022406b843f0196001470d842303663cc42c884910f6a)) (q (ReplayFast.packedGroup 6 0x1d640e0832d128722ac43d493b8d363cb249bc2111ce923d643a88f4926b09c4494c6790405249621a86589237081c195485b85aa081c42d889f0515244e388874e92230e14139453d8a7a17a2487c2d501212416138823f0dd107f601e81fc91ff028436788fb9a0e36041138d9291d719cc0ff410b813e034415781bf0216216443e48e587b60aa2024c04911ca016402b8d1091cb012469680551a250126024804b009a37da466c52b00563b9c205488b8ce61e3e01982008b4711ec70b44d58e9e1d2416e888a868b189440241c98a620d12095c67f08fa01fa06bc0d71ac63a241088e6d0256072406b8d630436087c10b8ead1d8a3a54339829d09aa3d1c2d1820306ca41022d1c7cb1d9223046ed87cf1d8614b43c9812b0392010475c88cd11963c042d386370b4504ae06b8d631d1204ac108878f007a39b2466c0d71ac6008c3e787cb1d863f0c764478f82563a2406b8d630422086c10f8e6d1d5a1e3c762412b9d12035c6b1812b04363ab200fc01f08ba3eea428c67d03fd211633f8041040104ae06b8d631bb63a24095821f1d8920a633f885082573a2406b8d6302560844736412b83921a5406b8d63003e3714023867310523a5426a8f470f261f3c3e58ec31d9214b40958071108221147758f011f86169c75c86370d1a3afa095c0d71ac603d407e8d9b1d7e099409548c1807a1e3a389c71305cd22c6317880482d700dc0b548858cfe010421048698d860912429c3df10090c2601e830902e52146020841e8aeb15d42b785e890930fe40f3466b8cd63eea2dec63f0b792086338847f00fd207e01f891280ff00ec03f478f8ce61d8618182028e4b111c213468d88fe1ac2131c69908da3e9a0e4cec701ae358c0e488491d8a1a341318d9b00721d82346c00d0022003c392868d1d711c9606b8d630ce23c4c26a8e6d044e3ab2346c43f0d6a035c6b1844708ba3af476186990f9e1ac47568673044e39b2131c0d71ac6098c4108e9487db1224359426390923b1400d80d71ac63a24108868d043639b47568041007a19cc75c8ddb07da3af41318e890ce60fb475e868d01ae358c025881e85331f3c24486b484c7035c6b182111cda010475c867304363ab4025801b002233c467780f3020603d475f8dc507f20b3c168827d053208ec0fa8263072e1c9432a82e7062e3efa392c0d71ac6012c35886af09121f2c7618ec91f862314460820b062e0d9a1f6c0d71ac60fb408180f51d7e133c6e243ed81ae358c02583ed00e110ce34c87cf0e490fb634c8841107e3bac3c783ed1b8a133c75f84a908663b0c20dc7cf0d5d0fb606b8d630096021414380da83933b1c06b8d630836366c0e4885107da39b406b8d630ce61354756821b1d11135621f84d501be3b0a26ac43f01ae358c228902f1d790fb606b84d51ac5072606b8d63003a072475e83ed1b8a011c07a80711082212c42880d71ac603d404287610d32035c6b1801d0ce6080412380a5094a214c75c84a91d7e217623986b090a711b420e43ed81ae358c00e88491d8a0fb475f81031d120844025821b1cda01c47568673108221141018eeb1e020c0c1828ddb1d92214c3c987cf1d8618dc4f548538d321acc81384771d723f0c761484981ae21246b141c981ae358c3458ebf039237141f688519d8a212610f8e88905b09641cb43ed81ae358c6788cef10523a5408f8e890422086c7368ead0ce6080c100826304b20be41cb829907da0b3a414c0d71ac6208610b8e888393007407a81c88d171a2c026801d0206207e06c84268837035c6b1841b0ec339b426ac2111d11072602381c8825704ac26a441b81ae358c744821f042e3a5476282650ebd072620d80d99eaa01c206bc0d701b2072474a848f0ec1036606c81210101036606b80d91d7e1ece2458175825e020206cc1c91d2a035c3d98ead01b21214744821901be3b1206cc1c91d2a366c082881f1bf23ae401384a902ea20a46e28085009e208402f8ebd1d12110406c4821903e37e46cd81c91d2a0fcc03e8ddb006604e47368249104221240524829822a02020bac0d7087e11e475e805702e9207e6cd80d703923a544e48eb9103e10fc245848f1d7e3b1408284a902f9207e0e48e951f5600cc4148e6c8f67072474a82151d11159e2ad842a82e719f4101416d8b9a162206bc81f01ae017c0b68e6d006611ec03e406b806601aa06bc1c901ae1ecc76240d78ace3af40b68e6d01ae3b0c0b9844308923ae475f85011e1905ce06b885102da39b433985671d7a035c07981c902423a546cd808502e62404763475f8ce608022b3c0d7105a3af43af816d1cda00cc0e48e9509d212443398e890406159c10a8eac8acf1d7c75c843f02da39b47618f2b06063b246ed86670056159a428c1151b891d7e0e48e95090e1d82212c51711fd05b606b812110a205b40f48ec303923a546cd827504921d7c0e48e9502da121c212475f9d7e26f423084491d8a3af4338875f0b1a1824199416d9d7200b433580d701e63b0c0e48e95022a04bc0908dc51d7e366c22a8249095202140b64851825e035a416c12f1d7d035e06b81c91d2a20a473680331c7920a61068e88884b089476240d7884a3af402f80d71b3613d60178076884b13d476184230b1602040e48e95084a1d863b08ec4884b10fc6fc85631b8a013c0e48e95091a) (ReplayFast.packedGroup 6 0x28c404b8019007a2ef48148eeb104e053c203476596ea2cec65f8cab1a3a26fc026844d003a179c0d1819f0baa06941118c091e26130424a8c931462293c00c803d03ea2ef453e815300e21d9420349bf8346069425489bf192529b65fd8b1f10ba2ccc5868d6b0d32092c33680750bce0e440d183870baa178c0d28215158e2c9c78988c1086613045958b150aa22cdc254852b194e0a8c5a1828114d9329e336838d0bc61af404686590f961f1438d4bfb849635ac336885d00ea179c0d185d50bc6069410b822d158e2d6c6118c171e26230421984c1183615445d48c27095214ac5004a8b8e621fda42ec075188621746b149bf9e262fea42ecca7137e179c2ee885d0d32139a42ecca7137e092c336885d151535be336837f0baa1ac435a86530f921fdc3744b65803a008c5b24ca7834a0e444df83870342047415180f09517179c2ee84e6937f092c4df8d6b0cda2a2c8014b5796ae11442238c8e96af322422e8ca685df0dfc2ea82ee8043008400e8b569ad7310c03a8d639ad62cea4dfcc4300ea26fc6b18d6b842e30aa6b1c69504961af42ee83871ac620141c883870e1213441504d638d2a092c1bf839104e219e4357869504961af41bf839104e219e40d281a31e26179c0cf83870baa06843e287bd07f61fdc37486b11dee142c0f14a8b8d2a2a2a4dfc0751886092c1bf839104e219e46b181a503463c4c5958b3b0d2a133459789bf166e006401e8b150d5e14ac3c98b1f00b235ac59b8b2f0d922d2a6b5c7c51acb085459349bf8d2a19e44df4d63834a068c789843f099a34b44808b3a9a5b10fc6968447120232aa696c43f1202324a68ec10702022db2689c5e70bba1372683c55b031d33c61128b1c8de700fc3794c4380ea08c46214cbb8346067c01e81649887086458f4abd8346067c2ea85e302ca382c0b14a03813a280a03ac07518a6310c53c807518a600cc55e4c5f833e0684079810317fa312a621cb23043e304a5d3c67708fa107625a841c957b2fb41098c1280eb068c0d28075003126fe24486b085df3ea43fb424f8e761fda03ac24b16be0e441c3801b174e310c03a8b2305de313c22e89bf157a1a5434c869718260a8c6238c630096093c06c88ae957b2c8c6218c4f08ba19b40cf81a10d621abc2398c47009a2af403880f30a06077a55ec45d108220fc7758f431ff222bc62f87bd18c52a2e27e86b0937f2e9c62182ef16be312c7a084a91896313c2ee85d50c8218dc57242ef80ea2c8c5d38c4316be0bbc625810308b226fc23b8c47009a06ca4dfc0751646092c1778ffd1323179c2ee86950d321372177c299187e086c6094075974e092c336803100ea313c24786b10d6a1a541774075988600cc0188bad06fe0e441388b5f033e17542f185910a5615445458c4b1e8212a422a89bf146a2af404d807513212a2e2c8866d0bba178c24686b10d321a5c6238c630b0a110c2b08ac287db19b41f642ef98b62eb4621837f0bba0e1c2ea838d0bc61f243e187cf18be155c77f8c63187e0c3c29887ff05de2a2a4d6cbed135a2c8a651c7f70ddd093e0d281a101e603d40788b8a849729e4125824f18862e9e01a8b2300822fb44d6c2111825093e1258b5f18ae29e400d837f072209dc2f3819f0baa178c1fe8665095a131c5d3824f17da00cc01e8b23175a26b4627855108ba007c29588cf146a211c65d49ad80662c8c00d8ca3135a117c4758c52994700cc591803d06fe0e340fd8cf108be111c6298c470d3210cc651830e99e300cc591801b135b10244678847033e26b465dc09b00e2012c6094ca3887e11747d48c4e974f17542f383fd098e092c5af8c5706fe0e4413b8ba6980f0324065424b849629e46038b3f006630341068c2e98172ffc6614c078496300e10b8c2e97ff067c0d0812f17fb18fc0ef4bfb84463022231cbfb1946118c6534bfb889a114465d417b895a05ea5fcc92f1e1610225fac47f09b909361268041006a2c72126cb2b00662fca125c24b049a2b1a125c24d04962d5c1068b5a823306940d08118849717542f38a79006a131c1bf839104ee0934125803517ea2e9c5f94bf5806a08344df84ad183509362ea85e7034a068c78984c714f200cc1bf839104ee09345f5cb0d170f085c5ad424d849a2e1c5d3c4ad14a92e1e5958b85842e306a125cb8504962de25c2c249049a30325acc20d00092b1e563820d04462c7a563cbe9042e2c72544ca89044a08645f44a89981208346154119823203c253cc1a3034a0062125c24b16ad23a630583b711d11b262b086c91fd9299e18281fe94af02840d7416182c21d042aa4a1b8306061c00c49eb8b16163c28b85c48e6f1cdc3a2865893af1954326874e86e317cc4e44257857201bc086425384ae0dc412949c9874e026c0d749bd9d6635742238eba9337183439d8999877a1fda4afc61312bd263e1cd82ad131d264e3b8862b100901ce3b88072931f08e412a49878c4a0f8c77f497f8c0a3bb24b9c72305e925c628f814892db0ec4776496b8cf2080232bc6550cad25a638a852292cb18bc79a49638cf207fa450c87f1141258633e86790ff5257e1de8eec92bb1cf43fb495989460384781482f905e22d2059c605077618941ef8eed100a3bfc36e893a815302cc054801892a713044a8c677083d25361dd86050fed25161e5861d02f2))) (q (q (ReplayFast.packedGroup 6 0x7418a8b7890870364606801d16f213a42f385d51086315c0898975111e12fc18acf6f185e00bc18a4975803a2de44218c570226036460684e911b6016c0be8b3e91b7179c2ee81a5034203c414e84dc911f00745bc803b00c629e2421c0d9003a2de4274839106fe0aac1398111104f179c0cf85d5034a030c05e803b097d168610b8b3e81b300745bc81a50072068c00c80d909d2179c2ee84df003a2de401c819f034a168462b811304ca02f22d0c05b18062cfa163c4e9180d036602f8b3f185e00745bc84e901b2099410b8c5681b300e42f3819f0baa069406282c7097d007661780d9167e086c10b8c7b18ae00745cf83f911b50c561088b3e82fb084461740d9803a2e7c27485e70baa024c26285dd00b6223c125829d022e30bc26e8827192e12a406c8c0d0426336c18a8ccf08aa16846678827192e17542f18031178205f42a88ed282fb11ec1098cda803b210c27485e7003a2cfc2ee80c909be209c64b84a901f210fc23d817d19b5210e27485e70baa024c262801d167e177406484df104e325c254805f09c630bc0d1837f071a178c0d28019006200cc5e08c0d0426336c480866f19d60c4c2ab82f10a622a0a413c05f104d036e79382030606154a00ecc2f003a011c07c8085019213a42f385dd0436239c10b821118f6315c606867312ea036c7ce884309c61a54358843f00e125d6274837f0bba0e1c2ea828719ce3d1c3e287cf1dda19044028ccf0c6e24fe1fc8f329213187c0df48e7985e087c66d488f834a068402d888f0495236e0cf81a10236077242ecc5b042e30ca42ac45f08ce323a425c19f0342078a2b3c19f0342077220ec41d182608c4615441d842e087c62942ef80be137a0acc22d182d0466003800d164605641bf8391083a056400381191622018c030866d163e2c8c1c88387042a2c9c2158b4305460a040d982ee88c71f14357442b8d2a329a0accb1f02b22c8a177cb19163e2cbc2ee8387071a178c5a583470b1e15a41938a6282332c8c58f811902b3086459d41199646001c08c8b2f00ca0e442318b19161a0214022800d06fe10ac33682ef04e2056410144639aca2c7a0acc2e9086623041828b37162a2d1c2968139004b00940ac442b9646001c1c8800d06fe107613b82ef8ebe2b1a124c19f0342077a08cc423161a02140648b23012e001c02281a1163e019c13f869310aa036c18b8f9d032223542b34097812e046412480f701f62c32124c119012e2fac08c809701e6001c022837f033e0e1c0d0810502022ccc588806300c22cbc58f8b190d2607740ef863f07f62cdc2b182ef11b609a4159824904160c9c5a542ef963e1a4c215424982322c7c04b8ac704322cec33981b38f8a407208cc097000e017402f805b036609245ff811916d203dc5c9424984922d3c0828b94849303dc07f8b6c83672d5407b8b808233025c003805b0366158c003805d0bba178c02f8587023106ce5b880f7173104661c3800700b60e4415080970566272a04bc0f3000e0e441bf819f0bba0e1c2f181a116be025c5c580f501f22c8c625805d00be2ffc5e982a1188e313c2c3856303be0464515809b013a28ec5228277096a3bea08cc0d11395025e02d806300c22c8c0818c4b17a6311c079819f0bba178c0d081df18be313c2c38563121226bc2848a0280eb19dc01a84810839001e00381190066025c54480748233001c03b8021025e001a04bc021000e092c2f383910bba0e1c336848d0d621a5434c82a30232139a010c46305de0dfc1c881b304e2008403a884b012e2da4124810512f5212e2318115000d09262f385dd0baa178c5b482491205118e0038463104f068c0d280350031118e03a839106fe06cc138824b0bce17742ea84c1151224fc27142ef884606cc03a8d1305de2a22209c98b12ea02844bc42ef84961af41bf8391036609c400385d50cda264449f8f410dd600d42438951049e1ab20d9c00701b3068c0d280d88043001c0d181a500420366019801880430084611409787220e1c0d281a101e2136c151402196b201d2003c85d000e2ccc03a82171845001e12580751886217453680970cda179c1c881a306fe17740d28007094a036468e802109ba24fc1388f131a5a06cc2548b8483672da48058b5a8043068c0d280211e262d9206cc007094a01d4621885d14da025c12585e70722068c1bf85dd034a2c342548b2b1e2609c44134007849601d4621885d14da025c2f381a30baa069406c8b0d165e04141778b1d1e2613045958d13127e091c220802709ee06cc473800710960292177ca6d10ba179c2ee84dd06fe0e440f4827100ea092c621885d14da025c33681a3034a1a5449f8f410d62104c00c40d9849601d4621885d14da025c336839103460dfc0d280d9087e113422c846319123c4c13889bf19661af434a82ef0dd526fe2f385dd0dea137206cc075170e01d4111801d00ea217468e8a6d0bce17742ea85e313a6240c02680d9137d274e03a8a6d13a6085c60f49d390ba01d468e89d310ba01d468e804d034a068c789801d149e21942138f051835293e02690229463326c3b28c7f0392299c67949bf8bce17742ea85e3120621945f44827927e13723b2cc0f18fe23045e140978bce068c0cf85d5034a2dd459d8cbf1956007468e844d009a26fc3b2824918123c4c26084951926) (ReplayFast.packedGroup 6 0x272a06ccc7317622f642ee85d50bc6121c23d855118ce161c06c8c6a812b2f6402a8c73176217742f1807b00b6017c5c7858718d6158c349809500ea0bec6378b63089216fa04acc73176217542f1855118ce14ac2218ac2801700842ea85e3001a00d40178007025a1e9c2a8800b17b22ec46338c1718e601542958095062a3ff435a8c6b0d2e1e4c22186c9190902560178b63006a319c2f385d5091a130463784a91401002e2f185d5006a1544017837f071a0084019830b00d20e1c19e800b180a2f2c5d28be9049a14ac18e89de8017178c2ea8551033e06841078bcd1752306c5ad82eb184e14ac53a8983145a28f40bb809500151e9e01780350bce17545ff848f098235ba387c0210acf159c63b870f0cd630241078c2a8e1f008463b8c53042a30aa2b3c0210ace1c3c609821d187d1c3e1178219182d159e010866b0ace08a41098c168acf2fc410e8be88043179c2ee80210ace1c3c02d805f00ba2f345e9821917be10ac273470f8ace3e3c003466b8066092a2b3c19f034204b47db44638cda1bb218ac66d205d008618a8021005e00342b383f9000d0c56010800d005e04b400340218042067c0d08fb7025a008618a8463062a01dc090802088c7179c2ee82ee883f179c2ee800705df016c1774315825e01d40b785dd0baa178c0408077087e122c2468475008a016c2c38abd0aa205f418a867904960804137841f19262ef465580d91995107e344821917162d7c6278c470b7e2eb218ac5e30baa15442ee816f0b0e0c5420f846301b230141098cca88c732ac1098bf6883f2fcc1098c92862b2ef41098ba48497099c4b5417d8bc617542a885dd02de161c6138c1f18362ea406cc5630a56283200ec01d198603640be8c0d04962cfc246866b19b5063619c818c8497092c0be8c0d003a330c111813318ad092e0be8c0d033e06841138c7b04463edc62b417d81b20074661831500662cfc0be8caf08e6239a0bec0d9003a330c0be8ccf0912336c421831482fb0c540198b3f009a003401c824b0036036421f801d1986067c0d0817d00e203cc61785030436078c1fc8c7a82fb0c5406c8033084605f42c884970ce6325c01e8bc10a562cfc026801b087e210441f8eeb1e8607244578ceb19de118c80e4315883e0c2406c843f062a336c00e8cc30912333c2398caf091a2cfc026841f178205f464b852b08c6178c2ea85510ce60dfc101830518f61a34677870f1dda1d22346c7a70d91118e3c987bd0d92035a20fc01d1986036418a8cdb091a2cfc2398caf02fa325c2448ccf0ce610fc1bf838d19d63fe44628f43115e33bc34b841f0406118c187441f81b20074661848902fa178c2ea854f19750c560be80d9003a330c2ea85e3062a2cfc245841f0a9e32ec00e8cc301b20c5459f848b199e05f464b8475195e1a1c330843f034606945e0802b1f7623147a1836d17c6017400c441f862a2cfc7958c7b043a30ba18ac6a311cd05f600e8cc301b2120459f847f11cd036600e8cc302fa003418a8c97083e30bc3468b9f00c6016c06c468d985e107c18a8c9702fa003400e8cc30d1a2f8c02e806501b32cfc657845308a2336c6678fe701b203ac338837f071a080c14c830e8d1b0074661868d02de05f4064806900ce0c5464b903111cd107e00e8cc3083e1a360ba8b3e883f0c5464b817d003a330c2ee8387071a178c20f8cdb104219c44ba8b7901ea1a345cf86990d2e01846178caf01ae0d1c2c78be30ad20c9c54c441f862a325c0be800d003a330c0cf85d50bc6068411582330462303463d8c570cfe080c79383f90266107c18181e30c7e154a4bac315192e05f4006801d198620844ba8133131925d61c8837f18ae09dc111875f1819168609484c6862b25d462b8c2f0b4230bc4ba8c57062a05f400e8cc3072217741c385e300b6017c02e8bff173e0a846578be3199e161c13f856314d125d618a817d003a330c2ee85e312ea2cfc02f805d17fe32bc5f18ccf0b0e3eba4bacc2f12ea007466181a10266067c7db4975843631ea447c1a10266067c5fe4315862a2cfc22f844719b632bc61780d90d323c7a18ac17d00be32bc2218ccf003a302a0bec17d19b60c54421cc2f043e084c59f803318190c5618a817d19b630bc10f8079167d19ae1098c2e862b0c540be8cdb14f200bc01c8b3f0456303227dc39106fe067c0d280bf018600e41394413809a23147a18724862b092c00e8133198505f600e8cc302fa0c540628b3e862b05f46178211181a09e601c8a7882fb05f4657801d1986133c5cf8b79062a2cfc07a86991e36092c2f3839106fe175481a86b50d62131c64b867304f204cc00e8cc3033e144420985b108ba333a18ac301049505f600e8cc3049630bc0be886511a604cc775801d19861ad418a8b3f00f613ec5ff8aa3003600cc64b8ccf178219ac60643158346069410d821118f630343e787cb1e26333c6758ff9192d05f6617801d1986092c0be8301167d05f60d181a5088e325c78980d984223032062c125099100762f385dd09d2210c26f817d003a2de406c84e907220dfc06282730242209a062c0c5003a2de401d817d08de017c0918078818b036427485d50bce12fc00e8b79062a03140bec17d167d03161c8837f033e0694017812304e603120bec0d902fa303218ac4e90baa179c25f80d9181a)) (q (ReplayFast.packedGroup 6 0x69400f866d0052015400d86f5101201c421980d9023e1f2c35786990b0a056c1088903027230420adc3870bba1bd44048c3b183e04e62b087ff20b5047e0d2802900e203641c385dd00aa006c37a88090bce17542f1811f0d021a642c281390422240c60884510ac21ffc3cf8acd0d522bfa09ccc371876307c38587990ffe4134457411f834a00a4038800b08660e1c2ee805500361bd4404837f033e17540d08ffd0fee047c17d81390c6a0fe409981e282730fe42ea837f0fee067c0d08f330a1e077208fc0d90bba175427486370c8224fa06ccc2704223012038c38700aa006c37a866d07220dfc2ea824b04ce00f401c817103fe01c406c81390d5e0d9416882c90fee0aa4377811f1e8104e6336837f0baa194c3fb86ea80e319b413381ff049605c401c80710ca61bac376873d1e8213f435a40718cda099c0ff824b02e200e47fe86af0e7a1bbc27e8f4080ab19b4005869703661abc21987bd049600f406c401b8cda002c2f3837f0bba0e1c2ea801b0d7a1a540468ffd00aa10cc3e588050fee1c2437486eb053a13f413684df08da396202ac6950d7a19b41bf838d0496099c01e81ff0dd6329c39b830e803700a433681a5186616fc6698cf70422086c125826702e231fc3b2801b03fe326c53382e908ba33cc518870b0f32159a014c00b034a2cdc33683870baa0e342f18b1f00e22c640ad8b1500522c9c219833d041e0c741258171049a154429589de80532c6458a8139166e2c7c02a86a30556067c2ee8387071a178c0d08349036616241a38b4b0d220c9c2b28a2f02fe28fc431886707f2223454a820b073a0f141f5827d117e0b3c449811b024e08d45888b0d0052393a0adc00b00e22c6458f81a5166e19b42ee8387071a178c0b28433036616241a38b4b064e1594550407180162c7c0ad80710866059601e824a80e3002c0d28b370cda068c2ee85e3034206cc4608b4b163a1a440c6831702ca2cac55e8071005a00340c7855b0b0a1a6435787930f9609045a34165862e002c33681b316961a444608b1d166e068c0cf803f02ee05940b18b471eca149417486690e161cb449c903906c21d8c8138561165d06362ee85e303423bf40c880650b09056e00581a5166e0dfc2ea838d0bc62c540ad817108662c740bb8313168e154c29682f1150d05de2f385dd0f96098c35a808d17e905c6020824a82b7002c58a81a5166e19b42ea85e30aa22cac295807102b605dc219824b001a05c45938b1f03460e1c1c681a1067e2d2c0cb831f0d22156c153417780162cdc33685dd070e178c0d987cb16961abc04686991686202459785850ac21ffc578415b80e2002c0d28b37162a14ac0158b1f0cda2d1c3338fc3118a232c7af80d903662d2c3488f650e162614393882305e21fac35c82c716390366005837f071a10cc187826711d501c600581a5166e10fc2218315165d007e00e81a50016068c0d081770e1e07a433c824b04ce00f401c8a67001a006c02081ff05d2007c1268b3b166e2c545a3866108b63eec3d788cb1de23d7c1ad898516321c2c0c68b4a803f15540e280d9089230ac5de8b7519c2324c025852b0cce117400f88cb119e3bc4423815b00e2026c4e044498346068410f8855175230dc5e68c1b1ff21ebc4658f011a0e0a520e2cccb043e309a06cc0d9177a338464986670389036610f8855175230dc60d80d91ff1107e7af872c838b007c06ccef306b5025606c8095083d036659380d9167505de0058176834b002c2f3837f0baa0e3444781a5089219e41258267007a00e402081ff09820c3c0bb84630f9207120bbc17716762c7c10e8b2688930694005843388922c7458f820f164d06960d2819f03423eda0d2c88f034a19b4219842b1a2506960d2800d04961c3a2dfcc330422303a17dc0050422308a0d2c88f03460dfc2ea81a505f61e6c12582671e26299c2df8ca28f370bec447800b06fe175438787cf0d6a1abc24186550ca629e42df86ed0dd209b402183350fed1c3e005827e85f7002c336867904ff0bec13f8b3a8b7f179c2ea80b50981159e4188984858f099c375417782ee0b1a23dc4890f921ad2224c449044e086c5f44449982e08445f8441f98ee08ac5f840958466025217dc2fb1856084460442fb843e08ac5f442c798ee087c60b427f963e084c58e41778466086c61540d9845208cc58e40959676089c60440218cf209bc100400b8016017401088b7000d00860bb870e801700842b3800b02ee03645ff848f012a020206cc031004209fc03e808100b6017c09780d918de0b1c5c7427f833e068c018816302ca17542f1848d090e11ec2a78741011a344a0bbc19f0bba17540d0812d0f36077c246848f0c81002e387800b17fe123c040879b012b048420f400b8016008404a827f090e11ec2ee85e30b0e00841c3838d067a05dc0be8215063a083c17d84490ac62782224c5e70bba17542f18c470cd6240a17dcc4f0cd6301213fc0210016025433685e70bba036403d805b00be24042734177979a08541078bd30cd62f2a06cc5dd070e0e342f1812d025e0484003805f067a161c0bb827f01b22f3410a8bd284ff313c10a8c2682ef307c10a8c4681b3158c4f089f5063a1124611409581b22f6463983910bba0e1c2f18c17012a04b40908115187e0a840038b8f04fe017c2c38c6b0ac6) (ReplayFast.packedGroup 6 0x24461d689108f371f9c3cd4869876e2572359c6b31569023e0478868935b26b44e580f501fa363a54ac613152a257a55ec60f10c21b6c49d4aa58e3e208a550c51f0bd1249627184e10942249254ac0c70d7a24ea544c30b0cfa0c3a1eec2dd07b920c61868679106129f61fd83d703bd215616583fa84ab215412a408b8076022a53ccf77001a022a53ac09d1ad929b630484be94d325e44b24a6790aa094209ac87910fa20ac44f813494c708a473a4a579a5234541148d32949f1f5c3a445518bc2174c2a848098d2a2022522c75914631454120c61d048125e637e8a30929313d40178948926f25e470d89371a7d25e6522821f045637ea491c92b124524ee0e2893b018d24461ea83fa860f24441fd42fd83be0afc1ea897883031f8c1d98613063a257c18382fd030206da446ce3d111a01da522cd170426349a51fc3d5057e0fea51ec73d063a077a51dc62f1dfe201437e866894631c0c39b4a2f87661d1437187f4835702740d54a2d87560592515c22d0462085c73e4a0387563b52399c51d0ed61ccc41f49ff888a35624fac2dd067925e611d897893c3350c3f68d4093a7210c04449cb9a16359c0818dbe938326bc594822f167926fe2e685d109cd26be5928c41046631524d6cd0b1a0203e469d4999893e139a4c8c5e509cd262e6208c1504362c92404c6971011261679d8f7704ed1d9610383551cdd098e1d9876504ca0c0c13145698c1a15a24c1c88f0cb1215e29185e8821306cc42b810892ff18bc0cb81771dfd25ee34d86570f1125e607782a092eb1d4c400496b80c23cea02ec05d00b6071a4a4c013017d24fe3b981c492073e6471e468b8c1a1a2a446c05b01111b664a08586827b0b74446813c8d671acc58146d787160c4a322c6d90c8a1b5a473c813160104f616e813d07b61fa428748bf8e7a0c72121c2430d89095e2768256916f0e740b24893885a13823f5c4ed07fe12ba383c7070fd5223e3f4823f072d22361d981f70e7e0c32144c19b1d9a227414480908efb187c3be48838ee622c23cfc0bb0f3d20e641c887c908703b44214867879a06fa431c707018d18c606883cd0c6121764c78855913221c236acee90da9214e44e886a90970ed47bc48478d7a09ca421c0e9003121061c5837d061920fe170871a8acf159c0e44831861a0c3c01e8200905b0b843998f229043131c23e84c48fd70f8c11d80ef05511b1625086c48f4f0b7c00c428985120c8c0dd479f8c2206da334c7810cd11d7e01c875e8f370b841cb477d81a206fa3bbc6510c9a1e32373c3b30dcd1db676783ea8ecb0ecc17c882c8ec700ec2104725802e064a387c7150cb11c361ba828a8dcf09cc35cc2f9072d1ace40c8b008d2318cc1f288088d17057c0db46698efa196225ac6cf096918c630e81be87bb0f741cb45a5807216922eec1790b7f18740de456d8bbe12fa2b4c3b302be02ec0db45658bfe272229fc845040200cc24d450f867e12ee3b687770cb112d604f8254896718a4271410b879a042a06cc46701b111ce22e8882853b127c14e42358c2a08d2236c6831c81118e026872482f703dc0bd4449889a1a2a0cec02b1f7504ee0ce813a88671f7c3864315874e0c52163c623058d0936311824c836b0edc0da41b3875606ca0cbc62f032d0636301818c818b017c062442b8cfa299a20dc45d1ff1072601581c887db015c7d642a78c620a9a04cc67b01310d6e1d8897e863b184c4cc431987b23cd44a48804862b17f452b42fb8bfa152c52b42f18c4a214a163c49f09fe138a0b2c5fd02c90a9e1f080ef038d0a7672584c084c7174c0db415583120552126c60309fe1902120c56d037900960428024846b164c76d41c58c660f9440241b58e7a1fd20d9c5ff035d065e381876f1005063624f84ff098905fe01f853f12a105f6373886082ef1bf432c416b8c6a07920b2c09d035d056e3b7904282b30f94701413986ea0f041f5813586320a2208fc4b3097617a208cc037036a3f040b540d98cc23fe43d7827a818b11d40624099807e0262038c6970f861aca033c06700e208c410f8db880e3370410b8dba80cf342468582191a1d018e27e8f8a80ab016c26f40298bba0e1c402401f88d2006e25a8f0c8017007400d801f083a007c005811916462cec0108cf0803f002c00f802102320154014866d036500a6031801f0042002c08c802918c6085c61d40638016007c010811900aa10ac00380650bce177403084e68053002c00f8021023200a45e98217179900a600f8021001604642f385dd00521a6434a805500c60a6426e40638baa178c00f800b004204640148055118219b4003800d04060c142a983870bba1a54404885d0d320dfc3fb87ff00c625445ab89fe80c71a5434c86530cda067c0d086e91a26142428581de8053007c0108007001a1d7c3368203001604642ee83870baa0e342f180290b1201c4460842b060a20142a9871b0cb21b7c7fe86af110a0d841b2885d0ffe019c031817d042e0c9c62385691549019e00385dd0baa019c2398641026a212a038c01f0042002c08c805580aa05646094055842e086c61f4029803e0084003800d0cda080c2f385dd0052023435983ed08ee1372014c02906fe0e343e4830f1ffa16e465d40298cda106a010c0390041007e0058ac71359006e00e800b0bce17741c385d50bc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c660784b1142123ee56b8771159512c62aa814b0ea623ec61989f912de28642cc8a1f13c213a40ec81d3136226d42ff83ab035a187443588711d9a255c42c85dd0c62278c4e68773144a0f4448487ed100203246928d4f0dea12c4110824d185e0432619c96f17d701bc4fc48fb8ee2145c2a78601143e203451241638ce219cc35587c50f7a1f0c47d8a110aaa00c403e8015006204b40ea8beb02c5308e16183fa8ba3177c2e8854e98272a4c3918af693c318042a785d70c8126564f0898d09d626524f0c4f109de2afa111c7bd0f8a1aac339866d0ce2088c33686730f8a308c47dc6ab0101088e4f088fb060e088c0ed812f182627645f5c3ad17d60fea47dc9e1058a04b40ea812711f630be50289c3014226c2609ca1f140a270c4fc81eb09d600124f0cc1313c1308e6118c2f044e086c7044c2f9c5e084473f4c2b9422287c2ce89f893c330ac111c9e1185e3a3c1118e2e985f08b41138e1c93c3348c6a6822113c130ae0978121096d30362868c0c984f0b141834c239a4635341078d34864b14a41924c0f9836307c1138c0e983f1fb472f4c1b8fda3aa260bc7ed1d0d0c1e1d78306982704cc09384b698233adc3f68eb4981f357c3f68d6091f323e431c4c0d8c063f543204c0b87621fd25f8c6010b523b425d4c49f0c6606843f18ba9018e071437086db0e061c3a599c373038a1b6c59947438dc21d0c3fd4b558b62077a270cbf109c106ae2fe81aa91cf205447349638776258a172c2e516a9090e380824298130e4400586c706fe09da42dc3c910b5020e07c808285f70e9c17d4bc1844a08347414a2b978228aa5fac57917e9207e186881f0615301e69d82111ce130162ed84de9807151c5364bff8a8a0c3a433c0d110cd03fe4d680fb01ee03fc6814bfd8bb617942714bfb8c52161a5fbc107020a33f25fac06508792fce009800d01792fc6259843c8ec712f43b14beb87060de41864be9841a088c6974be38c261fea2dcc5b909312f7e49b82ff18aa270659289b9843e30524d7c9b9135d1a2e2ed85e509b90ed61da868a82bb146c0ae40438cee010a1eec1a107b926e64e0822d046231e242bc85713712f6633c86f097a71a645e14bcd8be617bc2f68a3497970e9c15b82fa978717345e14a2b9c3239cc1088d3c90af28ac42b8219045e34a242bca2b1a6608546a542df85be0e3c170885697832f04698820d1a3d2f0611182171c0928de05a801882bb0b7c0ae478f8cf21e3a2a0c5f10be617bc51b400f801e0034078453d8a8214f23b1c6770ec5295e02f803300f5292e43b81bc8d7300cc29342ff85fe1ae24fec7e505ba27f2115ca4b17962f04109822b14ad2f2e5258233043a295a5e0cd19043e37f2525ca4b1782083c1138a56978339f41088d4a949738b4703821b1a4126e64dc8e6f1cea08cc69349b9937234fc10e8d389373087c10d8e8c8daf10f432a8522806f19cc3378f7304ea09cc01b86d692fb19cc7b644f989f225f23d3c7a7072d25f65e08a4b057225f227cc9b909f12f0e2e884dc92370f2448d49778be217bc2f68ae089f313e415b897693730ad415d89b88e4b004c3924bc1856626225d8c5cf0e352eb64a18ffb0bb90a161e6819b05092ea6305862f1e5e1fcc776873506f21c0c77f43738c160dca5d2c1970c5e2e9436d8f2e974b0cc45998379100925fe0d0897f038d2e7e33a86ec829b17540a6800a9733182c39a87f6972b3d1c34a8f7e86531c8458f42859d9a22a404881bb050a0ca25c9c6131e5922c61ec88b08e9719f43a54a95893e13f425f497f86760e5a38bc3bd15290cee19d8716840705cc10186790fe91da63b4897e971f005c00a80f08e1f1c3c2f449638dc61ce43fa485190a2258c3f9432d87960d3416a832c8e2f050c38b82e697170b545c3c3cb06591c3610383550e1a246a3cfc3b90f3d2e160db830904e11df61e7877c970321444b187f496f32a8c018801502d12dd61d88b4387a62d0a5b8c2d5163d2db61d8824e831306247fb4b698ed614742c2460d8c1a10925b2c69f1e951fbe1d287ee959b2c0c52ecacd14b92a2e1dd8a8a96c70d2c3b64b5f87760e5a5adc6790dd12c7e1d18b1f12852d667fd863092773bb436e893a96af024c138490f8792243a4b9c3a312863b844b9451f8e32147c17342f385aa0bca2afc5cd0abd2d56290871a90e70e3443942f78e3a0bda0bec3bb02f92d3e1eb8b4b86d20fea5a1c36307f5093e305824e963f054c58f4b3f805e02fa59bc64d0e112cce0ad88838c1e220a597c4d50fe90536363896c8277053409d4b2b87621fda441c6e10e721fca198c60f10c21fdc36d86e1066120ce34c865886e71cec3f9429f87be220a047c29f011d05460a6815110650a463398202851b0a441b9828c92e7054c4b94943874617e40a981ac8bbb0f2c2ee475d80821d72196c1790c3a0cb44a181bc964f07ac52e4b238cde1d2a58fcee105e92c76008801500ed1cbe06881088e5700e40b946478e5e191c3954b198d7e139a58acd311a92083c68f4b11876e20c43fd4a89900e2a22586c30f007a0c3257fc8310fe92bc630f83d1037924261e8890895cb2d243f68b40959b1b3c572499989c6266427e84e48db310b431486d8958f250c1944a8986162a2410046eb8cf21baa287c2dd0e7e143a561c7e91eb1272e38087050cb1) (ReplayFast.packedGroup 6 0x2966414854717fd29563f387e50f8e2942521c7e70fc6290a528c69f0aee1e1a095c04107260e04095474b8fce1f8c18287cd0e95290e182874a825704ac5d3827690671fa43f38832947300e4132811382263dd2519c7e90bca0e542ed85d319422d94645495d843a30c22bec453009615f247dcbff1051233e25684089187309460e8c21003e30c2375c7e90fc6099c3754835899a2d123e1c5770f211d7e229845f19151cbe666845316711cae5a68cb9088e3282349cb211842111c60e444388862ce465484471921110e2218b2d08a2322a221c44308ba2cc22ccc7b70f3a321a14bc05b052d157663680591831155661280591949150e3f487e70cfe1962202c6630a52129c20244e58d0e1a2461044b1995a32542238b3c88ab198432f8c9e865720a42848884864b0c0c7c64285878a0e6416a83eb050a22ea183c3b70c0a257217ac3d910090bb624f8ee283e7008c332840a83db0c14395416384ca21120b0c2650ebd055e3498f60823312b40138bf90a8503167188e250a5238aa03dcadd036a2a02016c7c30f7a1f1435586730cda19c40b18119144600b44f4835113c61dcc0f6402d82ae1f0c3de87c50d5619cc336867102c604645118a390e5e01ec016844308ba07cc5588161018a1fb46a68fa11d3907ce39783ff14aa2aba03dc6ab13f100b63e187bd0f8a19b435586730ce2058c08c8a23147207cc2ca802d02ae0c44407807b1d3615742588ae30b3107ce0ab87bd0f8a19cc18886710f8619b4016807b1d3615742588ade83db203c512402d8f8619c40ab81610f7a1f14339831102be149433686ab02c604645118a3902960ba432d81ed1d3638c4407802d0886117474f8fa11a9d00b6016839f1466102c56b88cf0ee6280c41a8a9b10da07cc1e088bd056e0faa0f6c1570f7a1f1433983110d5601ec4fc41578f861ef43e286ab0ce619b433881630232288c0ab8a7b05da07b43e187bd0ce20bd42aa86ab02ae29fc0b1807b14f50bd60ab816314f61f0c3de87c50d5619cc33686710232288c54382f5060e28e42948a42860f0d4453b8773101e304a17ac6ab02ae058c53d87c30f7a1f14339866d0ce2046451181ed05db0d4453b8773101e2a4a0f6c6ab02ae29fc0b18a7b0ce219b43e287bd0f86157474d84b11509055e3e187bd0f8a1aac339866d0ce2058c08c8a230cb61d4c1d28307155a0d5c51c8157158a1c8c74d8e310a56203c56b88fb0ee61dc454d83c105aa0bd445188a911860cac2b182111d3e168c2d0415786ae28e43c9852505da3a6c71881ed1036055c20542ed8fda0bb41ab8a390f2638bc40d81ed06490c1e0b1830708aa27a2176ca4305da1fb471d40c58ba228e42ae8e9b155e110c22e860914da3a7c6a780c5098d11563e187bd0f8a1aac339866d0ce2058c08c8a2306ae28e422a855d1d3612c4221845d101e3a7c6a78aeb0ee2168a22ac7c30f7a19c41ab855500f71f0c3de87c50cda1aac339867102c604645118a390fda206c4078e9908aa110c22e8ea31d3a353402f85a3006201ec3b88507160912c63e187bd0f8a19b435586730ce2058c08c8a231472110c22e8a50860f13943e187bd0f8a1aac339866d0ce2058c08c8a23060e2ac43918a55069a2a5c3bc8ab30b2a397c2588ec094ab28e42ce824d15690c1e3e187bd0f8a19b433881630d5619cc08c8a23060e13941ab8a390886117452887ed1d3a353440785a30ee2304a528c7c30f7a1f1435586730cda19c40b1811914463a7c6a7881b0b461dc41268f32860f0c1c55883570e5f290c74d44e58f861ef43e286ab0ce619b433881630232288c2728ab115be0d5c2ae8a390e5e290e3f68e989473306c753472f8f861ef43e2866d0ce21574355867302c60464511844308ba1fb474e8d4d101e168c3b885988abb3aac7548e9b08aa110c22e84ad1d4a3a7c6a780c51b291396391830707fe2abc1ab880f1d5216642ca8ae2860f1c8c6088e9b0b2a0d5c1a68ab30ef22a5a08cc95f036a0dcc4b187f511061fcc3028119156a2abc53d8a4d155a2ac41ff81eb0b3a38da08cc307146629fc5628a51157e0d5c0a981eb0142373408c8d74860f0c1c1ab8351151e29dc3b9855c860f0c1c1e084e514721cbc521859d150d28e67188e250a5228e452c8bcb15bd139674b8e2b09ca07ac52c83ff14a9139654383ff15090c1e1838e971c5613943b98599102a290e5938a8e8b332bac1ff8af689cb2a7c1ff8a9c860f0c1c54f859d154d0c1e3bc84e5060e1cbc5468599151d1cbe0f58b270b3a2962272c37906f6139419e45a19a8a14a46a741638cda1ef4605816314450c1e71284431c4d088e1078d2e82c719cc35587c50f7a1f0c11181630a4a0c1c0ed8c2b1836307c258c20f182d0c1e3e187bd0f8a1aac339866d0ce2088c0b18081181e0c1c4fc859d049a287a183cc0f0e5e12c42d08a1f060e0ffc502472f8fda355c71f82271d350c1e55f86cf14a20c1c15582bf14d626340ec81d3186628cc521809d0e5d16862ce8593101a23ea258cc0f184e12c40ed8a5d0b3a2b2a258cc0f0a4a30346154163844619c433686730d561f143de87c302c612c45088c271816168452d81db1599296e2d08c27181e203452d86cf157e2bac2cc8ae38ee22b8a2d0c5d10c1216845364a5b94a229842cc877114b52b2e55f86cf14a1)) (q (ReplayFast.packedGroup 6 0x1963398065087a1bac27e8b250ce6007c1c9838912022d14590812585460a045354065824a01945a041258ce6108c2f285db091a222c480806b0d72139a03dc5db084619cc480899080d70e4c1c0812480cb19cc21185db0ba61784596866500ca2d2403586b50d5e122434b854f167216145a680718a521e642b08aee80d719cc3f487e700d62d3434b865880d72d245968673003e1c2c0358b17007a230414882e90ea61f943ea8ae5091201ec48087ff168901ae3c98b49039214c44658f5f15ca1c9a032cb2d0ce6007c3f387e3061211ec58b855116721d243c987bd169a1584466401f887e007c03580650ce60584786844300e21cac0fd83fd120210e45a2843d1682107c23d8b48887b1fa43f186e8883f1ffc20f443980d610fc0b08f0d03f6019400f84430ce62404038872b0fd21f8c2238c9d0ffe10e464f86e9083e326221cc06b087e058478681fb00ca007c221847b07f9107e3f187e50fda2c2a1fec3fd089a111c64643fd966a110459641fb80d610fc0b08f0d003e01942218b311916116465286930532107a0b0c065087e17942e981fb10520ff43758161098d0ff6032806b003e10fc0fd88290886092c31f84390f9e1712125c5e50ba6092a0fdc5e50ba60ff40fd824b8982008425f41fb80d6007c1fe844303f6019401e8291071e2304184884b0ce608041c0863f049602dc1328a7d03cd092e035801f07fa07ec032803d118217942e984c7049610e63498439087a2c9410a8b28887b111c10b8c4488732cc420fc21b18d90ff60fd806511820c2421f854301d61a5c3ea86b483f7019421f86b500ca01ac00f85d30bc205243ae8d7b088505261c085d3071e17843a085530f9e0c3a032c14900d6007c21f8381071e12c459e8cad108a1d74786882908a211342b4872f198201942a28547061e05d631f81331091052600f806b03f610fc786817502920ff4598844f0c7e2ce21fec45308ce18fc65441fb8ebe2cc42228b2c8293052400f806b02ea10fc1c0838f07fa2cc42278445167207ec59643fd803e01ac0a48175087e0e041c7845f08a6119c6458ca903f721143ae882900ca15a42a2854703ce0fe41874149803e01ac0ba843f07260e040a48443108a3c3405b801b026609da0bacf53166a114c6524149803e01ac7a9817508a611145968149166905d600f806b1ea62cc4652845f191605260998064824b0494098827680d701ac02d85db003e17940a484de82a3082c7864149887e05d2032c12b1089007e21f801f1f460192027cfab07e6052200fc04f0b7a10fc0a88c950eba3c34616828702e2082c66e801f0cc607ec67142878b7a09a6616821718a9082e2f285d302e2058c262401f82a216f40278c95185a10fc4148f0d0eba007c0fd820b19c507ee18281fa8417178438e8767060607ee10d8c78803f05442de804f192a19fc21f85430d3a337c00f8cdd0d76176c2e987e90bca0e545b28ce510521494340875d05d21514671870b03f61cb4411893883f71e546724151809e10fc23284670d4a0544119821f183a108c3f485e5072a176c2e98041108a19fc3ae85431e1a20a41238b6505d21a7425285251186306461e8c351e52417461c892d0e16107a0a8c15110521e742ed85d30fd217941ca867f16ca33642a287a919f505463c987e70fca324409b8a51194104de3c987a50f2e31a45218c9e815332643758c4480cb16f459e86a5009e2cb433f8b210a861a745a285db0ba61fa42f2839516ca2d34340843f008216f459e80a9166a007c0328b4112561aec459870b16923ca406ec21d165102a621f88290a4a150c340875d05d2118459c854516921e5c385872d1272208c35d8b41043205c459240658a861a745a28f0d094a2114123801f20ba2d02027c7e90fce013c32c84390fce1fa402786590d3a1a042ed85d30bca0e545b2845d08ae116c22f8661087e019459c8b3516422d345a284cf16260a1c05486eb16821aec37d8931207e1c2c5a4821d0e962ca2057cb2101530864592406587260e3c2f0803314ae08047d583f3029200640548958809f117422b845b08be10fc0228fa31669011633e86790cc20e241c784cf009e0114032805f16362c8459c8b4116922c4c34484cd168a1aec14380af169a295419e87c2815f1c2c193864b04d2082a027c64d099e19f433c866107fa17941c085d30bc210f426680af006600f401c81fb16722d045a48b13168a2c5c2ab81b7161e131c5fa85770d061aec29884ad010a2c6c5a68a351506013c38581510c9502be326843d099a133c33e86790cc201f459c8b4116922c4c5a28bf50aee1a0c35d8b1b169a013c3cb870b0c9e04dc32684cf0cf210f403e8bf50712176c0e3867d0fc618fc28880af16aa2b9458340af871e17840d880af01b9193e589804f0d7604a409bcb13072617945878f03004e021400c8137105d11762de845d167a10fc7d145bd8ce620ca22ec45d08b210fc6608ccd14da012c18b8be114aa3394616832707260e2426684cf19be0aa45ce8287138d0c5e52a8389071e0d1a025ca5519ca1d2c671870b0cce0ff4032885f0af227ec34084cf185a337c5ce804b050e16f418b820b110e222481f8f9d0d7633740108b7701ea193a2dec5d30bc23c542ab85bc94db31e452ec21b18591f0e3f387e50d3e1f0a52dc0231121) (ReplayFast.packedGroup 6 0x9ee18285510ea1036602480090d0e09ec36386eb01b210e414dc2191641036611880d918c109ee0248687001209ec6768413168109ee02485910bc2174c2a780650012108c24b807b003e1f8c29487ed159107ce594819d843e30620b9c00901af08cc19c400980921644032801f0066035c33e830907fa3cac0ce817300122ecc10e8baa82e7007c03280490066035c184867d0b220ff479584450339002600f8065009200cc06b83090cfa16441fe817305d206742a488c51e86232c778829b0012213a0cec793192a2efc295812f1c7a2f842b187290c862332000c56100021a3206bc0490b2201942e985e10a9e035c64a8ce3033a09ec5f0419d8a52164421185db0bc205bc2b185871419035e02485910bc2174c2a78033003e1a1c22a81f3193e035c1b68be71c7a30e4098821918c1035e00f88d31dd606745e380d70523101c181844f0cf201ac0fe41f388aa1a1c024801f0f5e07cc7eb836c83e701242c885e10ba6153c01981f30522102c60c822f06423052205c033043a08646208321826238f2148cbcf043a2f6a0f9c0330092007c0f9827b179e016410c8bd70262113c5d18e550a9109ee019812f1c7907ce5ee8c1d1c7a08640988c448153158461e4049809207cc190827b0886122c05481f3009201943f189af0f521bac072829084f7110c24580a903e6197c3438049003e1e4c353891f1e8609ec5948339843a2c8213dc1f3003e013442741fb8fc631f43d484d883e701940248ccd18f230b410d8b3d03e6111a0abca5d167902a602481fb00ca007c3f383890fc61f941c780a9192a333463c8ce319ca19f418487bf177e1d24015852506723374332840b118a3d0c616821b02ae2cf42ad827a86731bac22340a980920ce433080a9045e31a219cc04906720c861908c748673012406b83090cfa01240fd801f0fce1f8c08e8c8718d22ecc3df802b0e92149420588c51e861a1c211801f07121f941c7855d183210a410f855b165209ee3c5841f06790476119821d045e2c840f98c1481af320c10e8c388093019413d874b0092338c61c821f04322d240f98c60809309ec0fd804900ca33943438ca10e96174c3f187e50bc218fc06b8bc90aae14c450b8a15101a283a06bc7b3169a1d2c22a801f080e0c0c0fe8679048e035c65087a90fda1a9c49085d91dd619147ff894f0239012600f806504f61f1c02485d30bc21d2c2ab833908b630745d585310f522bca22dc27b003e0194024833904f61d2c02c84550d0e007c22d884e867332545df81c9118a3d0c4328c2c80931f1c032801f0fce1f94203830303fa196c326867906d21e1c19c855b08c2012464a8b3d19ba30b40118157042e234c62a8eeb04ca10242568b7688c3122c22ec06b0101012634387e50fce1e1c2ad8423009210a422dc8d9124e114213dc1fb00ca108c00f87e70bb61f942f08ccd19223364343845b19ae09ec22e8bbb080e19343c38f710f111176614900f039109ee22d8cd70bc2174c2a78c91199a198400f879308ba2eec13d81c888bb007c3f18407060607f433c8cd10fda2b5424b806b089d116e3e08a4288a31ea4353444f80660c0c58e8168888f31e462a82151859111660e821d18d10c8610e8c2883f701943f187e503f63254666832119ba110c2458b3d14da1d2c0b08ce30fda2c1c58584450b662c0c57d88150eb62ae41b18aa8888b16ec5134443803e1f8c3f28ad715aa203431f8ace887b268c4d0880d13390fb63f68ce28643007c3f487e3004219e437586e916ee1294013832108120fb46164321803e199c671874b18f21e841908be1083e26ba1f6c6eb18aa007c4628f4307da085c5f0841f167907ee0fd843d19aa3274330879d0d1e007c353891f1e860fb45f2841f08c62d1221ec79d0d1e007c268844511b2249c21e86a70cba110a222c01f07da213c026805317362c4c20f8b8288872e8464c8053123910f600f87e90fc61f9401086790dd23bec27e8ad715aa2034567443996821bac59240a98cc21974054441f8066122c7d54407807a1d8214ac7930f2e0ff466b429198fa08cc5a041fb8ffe1f9451241f389160c020b0c79d0f2a338a03dcb49043e30e2038c7e90fce1962032c07b0912019433981fb052205841fe8071083e01ec24481fb052201940b0867307fa01c400f8561115e234c46b8eeb1e0208b40f9879908360a5463488c1176907ce032829100f612243a981fb02c219cc1fe8071045a22bc4698eeb003e327c64181f3118214ac5e341f3804607cc2038439094a10f2038c5e10ba6153c2ed84230ea616146228c5100e2318220fc21718510a460fd8065083e01a414887c5131608b410b8c18883f07ec0328673203a0a466328217187907ee03d848900ca19cc2e987e30bc21bac0fd8f470d5e1a0434b829107fa153c21c86bb0886107c6508cfb19b214a420d8af315ea2a9446244438cca198c64f441f8d76176c21185e10d2e161434087e50886107c66b44438ac222bc57c8afd11b21d5445a44398bc2174c2a785db084616146768c9919a201c406b44138826106a1fec7e70fc60c242a887488523007c64e8cd519d233e40118665115e234c7758fc3033a33d41848bc483f701ec0b0c6730fd21f9c3548658823b328406b84ad16fd01ee0328c33023a01ea032c065025e019424686b900f5))) (q (q (ReplayFast.packedGroup 6 0x174c2f08abf08f23334029867d19c601962a7852915bd014e00f804509d2092c55f82ab0dea0e2429f8c2d0d6e012e1408a6e808b002402980f30d8e01140258065022632b2032c6730b7a2cc4246888b120201ac0928cb48097011402980f30012007c3f487e70096322c65686650ce601944608087176e32dc0e488c50cb2036634086950d2e32d465c86bb0e16208a032c00918da0024032408598da019610d8c20809701142de8a6d00a603cc2de804500ca337c35d8c950cca021c671804b199a106c29488c9119624ac7af87ed0f561b443698647095a091c1748f8d16ed012e2de801f08e229540258ce517c20c5c616832713b901ee10b8c2c80cb13340294045808a014c032800900f60214636821d184101ee03d8085810a20d203dc08701e61974004801f166232dc0fe8eeb12421ecc65487af09ca1a9a032c00907d2011402984cd043e30d2022c0530d460364098807b135e014c06c844300f61a0c0988045043e08cc60c404581e6197400f8b29008a248435387bb023a2ce2022cb2d01e61974363801f1dd63da40328b0f04ca16947c6867d008a0ba45a487bb0a522b94323407b82621a0c079865d003e01ec4908eeb1382021c2278b2d169201940e48b0f064a2c5a227c0871dd603cc32e801f043e307461c806503922d745d5832584ca0c92043c7e70fc619f4184808680f703cc32e801f0d4e1e4c52187a900f5110e098800916620fa610f8c20826303cc32e8009003e02146458c49026204942458ca9088631b43dd846d12423bac7b480650a922dac5db826506123e3465b82e90a520fa2221c0f30012007c79581fd196e10ae77587af124211b2092c0330dea17942ed852709cd036602980d90249011659c847100890db635189ae85230a0459041fd8012322c07986c7003e174c2f08f2b196e07245db82910606153c23081fc824b00241b640f3801203cc6588125195a1bac209cc4906db0864610427b84623122092c6eb189219e40928b31042b085c61041259892007c1c98389091a24046108125196903ce2de80f319ba1bac62a8c2d042e044e0428b3c81e703cc37581131682069e10f8c30822711d40988a5681e7036460a821f010a10e206cc21904622c84042c475025e295a029c009049632942de8cc100a603cc6624053984a002465285bd198203646638053010a32342de8cc10cc2007c08989211dd601945b7826504323132089c6890d4d03660048ca50b7a33043f387e30cfa0c2421480878e9609ea042c009194a16f4660824b003e02145b78113198a021c2098cc6810f323425680d918e21fb43f18ac1010e08cc23c8b3482271fa43f18bd881b3014c6468661095a019477589210fda021c52a8cc90d0a1a9a043c71d191a174c3f185e1197a153c2948ae0810b002465285bd1982323400f80391f1a0804174867d198e014c0428303010e2ee2042c009194a16f4660824b0109021e33081c90ace3bac32488fc80a71e5c3d887af199231c452a8cbc801300241258087042a33040298b6f014a108c2f285db022502166388233045e2cd406c8c4c80a700241258053010e0854660836d01e602146628687003e069c0fe8303085331c410e8c24834f19840328eeb12423c2c2568cc70ba61f8c2f08bb90aae14c45298ae10d9622d438f86a681e7107c05240a78daa0192042c08700120854660808516de0994052cc4d04323092042c087001233141238053042a3304330801f07260e042ed83890126009c256806504ee23244268c25043e087459a8c71006615345cb8085014a029c07981a71c7a071c7db436d984a087c10e836c882719f4100842b006631c41f6c23316690db659a8f2b18e108560048423089e1a2a043c7e90fce115404386730885043e08784f4810f014c04384a70952002412584230bca176c22d8cdd16f6044c263408780a600241258423003e1f8c22d808719ba0db462a8c2d15d22afc10a849518f23cac1f6436d88b63374332801f185a0db451c848916ed021e004824b0846007c2148abf092a00cc04384128853002412580530846007c19084290f5a232446384cf00d2119c27b44cf892a2afa263c009084617942ed84df085312c42638c15046210a459044c7843e0864592842980b610a2258cb6104322d72089c03904ca044c26f4489a01e019223dc79302c21e845218c7888e71e4c61687a90f6e30e45218c1888cf03cc0828b2500b614ba231cb9d171a08645c4445b8fd21f8c5ad405380a6115621180090d15014e0298c95089f19cc222c7e90fce110e34a86588853043c297441380120db621183218bca3012029c009191a092c00f868706da2e4402988d511b2231c49383fd188a107c64c8e4108522d9c2d2867d193e1ec46348413064110a625580f909ed107e3f487e30cf2099c3784413803e19ac7958c99193e1ea4720436d86da102e62283fd843230721b6c54d0641014e029884e832b1a543454117822e137a06cc26502460652032c027119d01267c78b7a801301242c880650846002424b80d9192a2cf41b683090aa211cc5df436d80ca036464a8009167a01242c88423092e007c2e987e30bc2153c6718529159230b410b8c550dd61fb466e43398cfa0ff206cc00901b20c865968173843e307206cc1730092164400487e70fc607cc06c867d0612) (ReplayFast.packedGroup 6 0x22140a8802300ca014402287410fb1011600484e904162214011815102c6019402880530a86011434d805f1602267c034c4ef15cd019636387e3090a151458784ab15ca2ba202fc59908f63392029c00909d2082c4428151004611ac2378b2100a2037459e4023804601a436384e90012150c02f8083050e019424c80528107008c00484e904162214028805f0a8629b42de80658d2a011202fc02300d21b1c27480090a861a8c029842f0931014e004867f0bca174c2f08f0d1052054426289af03da101c3b34051801219fc02085d30bc2036a024c4070aa5008e03484e900121f8c011848308d601240b1820b110a16e42a28051043e30e423980e480a31f8c5bb8ce309561fb457440498012008c241875d004e0024011848304d1009e0348393072a0e244d7823117bd008e03486c709d200243ae8845003e0e4c2f2839507020e242e9838f1e1a20a40a884c51806151405b830f004616f40138bde8047002441485450bca1b1c2748f0d108a174c26280b702a2150c00f80450d2a1a6c01185b7004e2b4c0b08c64808b13a43454027820e2632011c009070220a42a2875d071e179436384e91e1a300c18788450ba6131405b85690046170c1b281e68047002401188450bca174c36384e9098a02c4013882900920e042a2875d071e300c1878bf10b5a02ec05b820b00d2150c1c983950712011434b8050808b002402085db008a27aa024c0090a861d7421d857902ba3c4a013c009108a008c2f285d30d8e13a426280b1016e150c02085db0bc211ac01380490d1501465ef87e30fca041c21e40498d36163c50d80610e0a03c2013c009004616bc2358483108a17942e986c709d2131405d80b1016e150c02085db0bc2009c34d858f008b286c0ef40278bb60e24350857b038e077a011cf0d0b562212004c027001216f40118269043e08c460a4023809200242de8027008a007c0288c950046199425384091192231c27b80090b7a009c02284e9049603f40818b9d14722dda028c02702e601140248009004e13a4125801f094e296c7758921043e08cc60c80871872014472080f30f2e30a452a8c3c80a31a1461e8a5500a5012600485bd004e0114274824b0092107c027c1a719b9012602480090b7a009c4dc8c54809300242de8027008a13a4125823108b63372004c009009232b41f480268093009c0048c8b0046011400f8673009232c433284a708122324495804f048e41742228cb4809f00246458045009232c425380270046007c3328409118a19cc3f487e711d6196406c8c21196e086c1828c6c804f01142748027009719cc2de84450d15012602284e90496116a013c009004e2cc40198049104a011427485e50bb60152024c009082632b2015c05b09e5009e02284e9049600ac02580271682107c057402780be0194053804900ca044c02780a719a21f9c3f48ce90d3a196433e8ced0a52011400f87e5004e1c2426d827d174230c40288082814f0114274824b0fd21f9c33c841f0cb21a7405341138fd21f9c64c8c9d0cf201ae34e865880cb0114274824b00ca326420f840a80cb007c34180450cc2013c03286a712423bac3d6805f09d2092c0248021083e12c2032c04509d2092c3c9833900ca1ebc22d8cec80cb1fa42f283950bb6174c6688cd70cf21e5c5b28cd8809f017c019806a809700ac02284e904961fa41c987e70712337464a80210cf2107c5bb865918aa12a4616869d19be0a8c025402b803e00ac027803300be019464a8077022a2e74096812118aa05ec5bb406580ca017c60e821909863112032c045094e00cc274824b003e1fa43f385d30bc2044c053869d0cb219f408c8c39023a0194614411d9872017c2e985e108f20fcc5d585571e11046602f868904323184079806b18a103ce20287af1dd6248472040a7986a086462e406b88f201f2029cc390ba61f8c2f0854f00d630a2027c02b008a007c3f487e7167a2d14596869d0cb219f45a4804f014e2c3c0298e4112423bac0e48b171642086459282651f1a0c0c06e405380a62cf2053c65d0f5a3bac49086a700a71a24590404f8f2e1ebc3d88b4d16722954594402b808a007c35d802b167a2cb432e8683094e013c5928053161e1eb446288c91dd624ac49086d11c822c8410e882316521c7c0438b4880a7011437a84e9049628e45fe404f808a00ac59684a70dea13a4125839307120aac14882a314dd00ae02284e90496007c019805f009e197402983fd094e046455f8479014e13cc0158b730cfa03cc5be40a785561bd41c98389054a29bc141846280a7007c02284e90496014c33e80a70227017c26140f388561012053c5d30bc2311463084a7157e11e40328c5080a7013c019804509d2092c00f87e90fce1964100802b04ca3114253842f157d00ae0198201048e19740228009003e00ac5198b67026e12ac236892320b900ae0198201048e176c2e987e90bca0e545b286830cba017c022801f094e417449785d91e1624843d688911c822dfc01587a3052a2d4c23c83f2809f00cc02286bb003e325433284a700a6315402782010b4a091c0538b76809f011464a84a700a6315402f803307260e3c2f0867d01e611e40278a570032048c4ac40f399c6011464a84a709d2092c2e987e30bc233342a7806b8a521fb45704053992a0114274824b003e)) (q (ReplayFast.packedGroup 6 0xcf2027c6051bcd012e112820d1d0901261ea8f50808b18ac2f440418c1e1fda015c45f13fd008e32686530dd90086112801f04523a2a00fcea104423a4200dc6bd166e1ba2004c605165500060048021000200ac638801f0a4a22141058c4d003608bc660401f800200840158c71004632f40048543003e010466085bd0d2e32942aa868d199101060108001085200ae0118021000200243ae867f0ba6178418284070aa62214105801b014a330200dc04b000300243ae867f0fce1f8c00d8309060a010400087930e9200ac022804e8057002400d800100821d7418280488003014c00080d7005501363ba858480030024422804d0056002400080511051000601580090eba006c3a0800100a311fc0ab40018002007c3f187e500a100ae02080090eba006c1828543003e014c594802b18f216f434b847f010a321c2ae88290a4a1b22029c009108a0136240807508b900ae00d80090eba0c140f94001808200243ae801b060a0c242a1801f0656149427f8f0d090211fc234845b00a6000463e8c79165231b402686c90056321a000c5250c6a0ba40ab8233162e2cc45a080010b4e2d34470869b124e11b45a2405380121d7400d8305008213fc786804988fe12043dc8048809f1ee43da8c78808300243ae801b060a0c24011801f18ea013c3a08053008214240228ccd0f6e2b4a029c01b00121d74027874100460c1463a8543003e014c020c01b004600243ae830518ea010478640538fc61f9420780510f421edc66c8697199901465688adb101a2b62027c02300121d7400d830518ea20a4020c48108fe2ce41198ccc804f1ea4072401b8012008c00d867f080e174c2f0855300823c4200dc0090036010433f8f108037002400d848108fe009c024cb29033a31e2015c69b190230642be846c804f002400d847f0902035c0ab401b80120e04011867f108a007c1c9801b00fe09dc180802b004e0124004884500360e4c1c0867f00fe09dc18082ab1e1a1294119804e80930c040138c830fb207ea015c0090702211400d83930cfe01fc13b83010a4a008c2a18681003e16f434a869700562ca46368c7d18ea320464386bb115e234c64186630e1640fa015c38f07121a5c19f802b0bb617842c28b21169a2cc459c831f0ac22a62015c697010a086c0268c290d1a30f2013c15718f1008e004875d07020e3c011802708fa2962013c02b0042009c660402b804600243ae8381071e120c07588fa804f00840158027198d00ae011802118e200247dc83ec804f1a8c01180090eba19fc1c0838f0e3a0c3c2a388851e9e082c4d740238042002442280230256009c660848301bd009e0108009108a008c09580a4804700243ae8305055600ac013802308fa3c3425280490602013e00485430d022114123801f08722d243f6865d08a2248c3224049801200ac0138171034e00243ae83050056009c011847d003e01243f18c390fda2b52024c02b043e009a015c00909060a640a8402780121d741ca8389108a098c01081751981008e0048021184a0544242821f1669008600480410bca176c274802700421214177807c804300ac010802300120154024817100bd0126618821d18f900ae0158027001219fc2e985e11e560122015c4e9001219fc013858d0d1613a40048885041619fc0138f4f004200ac6288219185100ae004867f0a861a6c274888504160084015805100a6101c02a805e8057176c004867f004e16347a785e10a861a6c2c284e9110a082c010875d05d2007c0278f2b0056017a028c0090cfe009c7a784e9110a082c01086a30fce1f8c29680511e56293a02fcc41043a305202ac219045e3062029cbaf04322eaa028cc61043230e2027c04f00563182027c65f0f5e00ac6248c1518ca01643858fed1ed61cb2015caed043202a46104021804e008c27480090a8619fc2ed85d30bc200ac0278487090a33746568ccd004205c45bb8c55020a0144795840719c6154c5df852d00a61a6c1908ce50b0a158408a899680a730b462a839307120a8c66f828114e101460138009009e121c0118cdd02e2111a027c4e90012009c01580410bca176c02a807c808b052435a402b801211bc7d1402780460024015804f004e01142de828702e23372022c009196205c410a8c48804f013c004802b0046009c658817104f5009e02284e90012009c0a8820b08d60144442402780121a8c013804f801200ac0118b41166205c40294045805601140278b3100a716f402f404f808a00ac0278287189208b4636404f86da01160158023001205c46588c7d0b7a257466e402b8046002401581711682011463e821b18610116011800902e213a4105888502a20144241804e8057008c0048543005601140298c5918aa008434a8b6108923172029c0090a8600ac02280530d2a01ea029c023042e30c461a802108922d72022c42309d2065459e4027804e1d72015c6a300121d7401380ae8047008c02280530056017e592829b167900ae00488450d8e0e4c1c0804504ee13a402f8009008217942ed802b09bd017e004884508de295c05b8f0c80a7002427480530a85011627480090a860114029c5bd0329011600484e9041622140b18151004617942ed8053008a019408b8498808b0024274820b110a05442ed85d3008a16d4320404580121d740b184e90416) (ReplayFast.packedGroup 6 0x139655b8817157105ae0b589e888bf2aec4088ab687730ee418e895f01fe1b7439b445392c6114c22f416b82d6206c40a881d0c6a079c2728b070e2e2c22272c0211449138e2e7856c89c33e6440344dd826e06d20cec20b03390ca61948f2c894f0eec2e7851d0fee129c77644d389a615d226cc1a31541133e24f84dd053a05c20a0c3bb0e720502110c34b0441131e39c89ca82ff13bc50240bb8f3e067c30880bb093e05fa262c2b513990ee630983b912f21c0c1ca813702620d3a261c6130eea0522254c4a91c7905b62e7816c896b1b9436f865882ff13040bf84c4814f26f401580a71d5d061e0c38a1b1ece3c0a255c65709561c22259cf170062125a258c6a90d561962256c4350eea162a255c2e7111d12a605c803100f502b60b48019015a01ea23ec0ad08f9129e371874e894b28a42cf8a1687b70f6c14d435586aa246a250ca49102e291a24dc9a3101a2682246ca25091320345114015802a00340b4408b8116189a240c3bb049d11fe35f84e288fb02e400c41f183de07c4417447b8c26117a0a2c715028a148a09bc6e3026d0bb6559881d15f1040e3f2863305da146c1e583e502050fd6040822a851308e41448894831f0fd40c744758bee1c8c3f7431f855e08e418f44738c0614242dd8de688e320e448444458cda1112237c5bb02ed11b616a891a88c30afc23041238f36048a195c2b3065511a61d482390269119e36383ec88cb258c231c62f0ed22012230c3651221117e0cb814888bb02ec0c6445b8c5e0bba22ac6fd0605114e0f68bb102e1113e3ba876b0cb10d3e28e883e86531afc77641b385aa0d3c19441418dc61fea081c417083205c422789d303661a42060c62d1436071a03ec3bd02320cc435e817a802f18bc30987e3033e2e9418e895f032e052401f87310e72101c0b881ed0bd2200c29187bd002e004400a814100f6030403e81110242040c270440f881e142c2e884c088a3134c2c740998c260262227c2ed0a36210a177c60b05dd1086319820c813318bc177403f877a184c08e807b007e02642108677072911263e687f6888f165429a444590121ab2221c67b0fe510f61c3837f02e510ee1f1817288731c8404142178c06085a215c3df02e508c61d68f5c8097012c118425f84be0bfa214c4ff1265108e36d8658841b0f641d8860f0419107e1b28b6d02cd106e20d8d49042238aa20dc20f0436347a209ce05044e39ea205c9d51356054c4f944098d7a2c62203c6750d7e1962202d0110fed0ff61bd87f10e350a461cc829087e70d5c5e543ed8142217418a43e987620cc2171c2e312e10f2e28c82ec872b0ef45f1438f8cde19b43f94193802200340c94381902a20344f6401f803e0012192c361064908561e582148057115c01542638c02098a119c60104650db60188e3c867f0ebc51f433d8c1e1d0a06cc38101b10ce60008bee826b0f2409a428987920a22195c3c90e1904e61b78138864f0ee45c2432587b6143a190c62912490b7e1c682de8303067c0c0431f875212d212bc09f04ad04f61b0813c85ff000417f4317877624ea187c3df14750c2624f850109650c0e315820b10090c0631582ef87620f6410642a58a2e16ac0f9420d841a3cd2151c75311610a6e3f18b5e85331efc401429593f63e2a148c3c516c61772143c34b05f5042e30c810a85030e8c0b2415d885a057213ec3db068d09ee1ce85fd035909e65ac856484ef14540414269855a0faa10ac1790429098e31085a90c81092e3e381c48353026c0d4407b8c2601ea119c5b502ed08c670282191cb508be10d8dfa845b1d6c5c3422185aa25ca10fc6010b6e190210ec7c90455085e284864082030d2c5c540ff8efe067205fc9ad01fe2fdc68681011ad1004e009800d017d018e314842d00c508562cb8a44832b0f1c1e1819515550836098880484171dfc3bd86588403188c2c58589099a173c32041fd8c32219a0fdc09b04aa0dc20f9c42d17f507b63b8873102e206720e4c5930a2a18e448c85368367127c4cc41a78c4a0bd20cec62b1005065677c8a6482f7184c4af831d02922e7a0bbc50313ed05d621684de82e71894302880502623bfa041c5f902a6020a0b8c70302ed058e30089e10c82175c37985528197236c06541618fee17340ad880482bb25047c841578e7a2bfa0a8c8450f1e12da0a4c3bb1516258c77681378dba1962098c69b1e6e3bb2095c77305e101ae35e806a804b280c01281b2825318645258638824b18bc25086fd09c5048e3c689fd0f0d047601d8763084219ec3fd41198c561dc440141178d6a1a5c01686b0822707ac12940ab815628da083c279000d04160088f968207141424d40fd8c4a200a079c6331e69035e1ec80d681e30f5415f86b681bf3c7406f8221044a083473e40df81be083c53140d987260362075c44b08ca3542072c00517d2301a06fce6f04263a3206ecd8b0426365a06dc0b71df50366000827281af0ec41fd40b1907206fa024c2bf0091021e1d68086815f23e44a140a9879605e451840a788a6354a010c3e51325007e010801e814b21dc31c408786ca0fea042c1eb056e3842041c94311ea14da03fc3d9132501f6309812900f70ef40db407584020c42029c3ad00a50196307886880bf1cf41db830e80ab0b541a78759170d014e16e835f061d014616e835f07a6)))) (q (q (q (ReplayFast.packedGroup 6 0x19c1f7825e80cf005431a806902d60ebc0608a7d06d200bc28884cd00ce24dc51082b3102229ca033c629075e0f6440286fd0606077c51781c7017215ec24b403b8c6a01a40b583af018229f400a81df07de05545a7818303ea019c49b80fb027d00be31a806902d60ebc0608a7d0c52005401d8081005e077c0a183ef038e15ec0c181c50066062400280dd017e089407b8dc2817f39c41098e90807701a4060863502d60ebc53e80bf012e004c026801503be2d3c1f7825f02da10b40a68223092a16ac01d416d932a0392062c23f108d01e61ec8454805f004c3148b3f005e128c0ba80788183030406286950e121af40e140c58182195c7c0816b00d218a404b8015075e18d406282310fc60c744af861304de01ac130813102da060406f416d87a6135428b816d0b1d06061b483ef030108c6060848c818b030432b8f810c5201a400a816b075e031418e895f0c2601ec035832702620e141fd8181066a1d343a7406980d2086600a820f9442204451241c392be1232034c62900d205ac00a83af0c6a1f941ec88050dfa082c06081c303e728bc10d41c392fe077a060c6fd0c5205ac1ec88050e0600541d78b93043501a612c823d070a0e2c0b58015075e18d403481c31f02195c7a380c103be05ac12c825d04b60e2c00a83af076a257c3a483f90619030606083f9061600c411541c3847e0e141818a2f018b005410d406984ba08fc0b58015075e01a4384848d1dda1fd430589d680d3096412e823f07260e441c280150c6a1e0c18183690462077c4af820f018a164410c863500d2070c15285110d6a05a20e1c069094225dc05289ce818b00540b5838507220e4c12d8259047e0c0c1188635075e1e0c1b481df04ba257c1078629100a1dec0e1822b0d6a19c459182a5018a0a6a0e1c08103e60a942e781c2841f18a4402877b0f060da4481857b0456083c3388b2309960314306829b84322bca118c16b002a1e0c314825b046e0aac37a81cb04360bbc118826d93b226c44f181b3142108c60b389cf1366281c50989e513b606641d1809d02a62d4442d421b9442086640b8a22812f002c04b81878d8e13ea08ec7e30c161092022c7e5008900ee08e803a830702240c180c10946061a0e1cb79036d06c6551852f0621057624c84930ce23d1a0a1c6d902860572030c1c300c100ee442803b1ba63dca030c00f075e241c4b58061046226147bb893483171e141a1418989de01a40c2c81115d505b60c5804c829b10b448b404d82aa077c23e81b1030a0b8a00ac16b0c6a005417e804d0b66147c0be816b0c6a0ebc2888963029a1f2435887f70d2a2f4a0a6c16d0a3e258c0a681b50e7a1b7422787d2829b01342d9851f02d618d41d7801502da29f4040814d0456080c133825916aa0fc400887f505360624389416d809a16cc0b580150b5a147c0be83af06ca1f3420f87cf0fea0fe44ca86350a220204072826f0a4601bc4f8840b14ea26aa09fc0f7043101360b5813f075e0b9c00a863503be147c0b583af043604fc5a1801506ca0d240be8b6d00fe18d41eb804d0a2209b43e8871d136205264f18a1116e22762025c04b1c3239cc1098e92809b068402681490642070c0b6421b8ed6086a190c629038e157c0c184aa809b18a425684350386250402642e78c6a005453e422795aa203456b42238922126401a888c843b173c2e6804c84371dd43e0821c841f083c31b80050436351c1088e788437089c111420f962a106c20940f59b1a03d46de40c5818a086c58a82e7041e34ac2948d3685cf34942948d1a8437089c10d8e0d1c0a14a46ff40c5818a0b9c20d82110b410b9e7408e7b0a5239da136c6ab0d523e442f184f282d300140b48229041e3a0a0b4cea1042639e209fc13f002a300209fc16b075e068431683d709ee04fc0b4851e843b04dc3fa4169885a2da40b486a9029204dc2e787f50f7a13f20b4c9630fae1f643bc8775089e1cf444784f3067607ca0a1ce3d0b060cda09fc16b07ae0ebc27b86350a3e05f42888963027e045c3588321038612b209fc9630fc618b40d087d70fb2252c3bc8775089e1cf409b823f111e13cc4bf86c50676136c5fd40b980763dcc33b8526807700ec20a801e815b05540ef401f920a09d200ac16b0a3e2db40be831d0c2600fc4af84c30e62052436e80150b6612c421884970952162a00ac16b0a3e0054309831d12be05f41d786350a22265405687cd0f920fec1c2832704de007a056c16b0a3e0ebc00a8b43063a1cc4261895f02fa22fc0e5819f015a08ec1ea829b09ea0b9c31481430b1102b604089950c6a144405c892901c9005628f816b12be1b743098149063a1cc40be88bf16da1f8c0cf83f1122a09b403d8015027e02b40b485b3096210c4259416982d6147c45f8b6d12be09b403d817d063a2de40e582bf02d2099c1fc84c30c6a144410e832083fb17c42f78a08814b186405281fc8433341410c8cfe8a4f102437445239a7634bc10c8d5c8a3f05ac28cc07f091913f63ea87d70cde13f2190c7d50fae057433786b10d2a1954190450f889e1f5a27ec6290fae16147c884350d6105a65c7800f02d113de1fc816a89eb178428f839689e7147428f8982817302e400780be815f17cc2ce80ae89cf20744cf445393260e0c08c877108a51396272881d10362c1a07fc70301fd) (ReplayFast.packedGroup 6 0x5842d8877113261ccc01e84e1070605c43e88673062505b60eb89b082c316c43b882010ee203f20a6ca2501e727a44078a22809b1f941db83dd01e60d7c0e286c30f0219a439b804d0cf2210200bc3bd12be0c7412786750e6218bc00b81710531048e1cd83c304d103d643588f7046903961eb8464817f0ebc05f8b42811f048c04782450e4a0562046c49d011903661d9873d036a258c36e8160817f0b140ef402181b22aba00fca050042007c05f807300d502fe77c803a8043008427784e9017e18b400f81cf132a03bc77c842d029a224c00a849b1282137c38285b307620ca42c24021817e0394010401b803608aa072c0bf003e03bc31681cf00020f8408a81cb02d201fc4e18b6d018625bc5128c2f136202b4508861710e221b415c885911322374486810d04ae03944fc8591085a2da40b686c70046102412984af0cb20844294873901e905b64b68c0b098e26fa0b4cef9041d04de526881d14bd02fe05f89b4822b12344c9821a817f007c77c8a25017e000431a8815091a083c0b589c312de27a41d8809f147a27645c082b903d600142388511019218a421681df063a257c39c84090dd902fe512819b003e1f7440a83d1091a083c4f483b116da0f541618b431422075404389e31362276416a83a3128621ac7668091121208dc06482a0815b270c18a89b080ef0ae4089406994c2204452f4043948e2074520403b8c6a117c473881d1611007e4e68069003e17ac2f785f100760c04574403b803e17b42f780690076010c5b68a008087007c2f781850bde281a01dc1fd003f01a401d862b1e6a1e0c03f801f12de010c18082ef0c2601dc4d882af047203dc3638c0b144225e413640778002270a021c069007601fc10d401f940a007c03481cf1369007e034803b015a0c0430989b100d200ec056801f09d213ac02189f8803f186431582ef00fe02fc00f81690c72243443683151385007e31583d9100a1dfc3bd83010baa0b1403b8137047e007a05fc6190c560bbc03f80bf142205a431c890d10da250c18a89ba817f0f643c1807f07620b145a5403b80762892057c16d052502b60348519043501e618a80a104a900ee502806900f2122400082cb015a072c061803b16ea25bc4f18c2f022902b603c800112de26d408589c280f3185c3fe8069007612245b680790b66073c0ea8505085a02b450889b51362276405f886b128501e6034803b09122db41e7861701ae18a40e781d5142227e44da89b109d604a431c80af02de24344ec886d0e6621a418a85cf138601e426e41158566081c6c441118a822db45e640d78c6a30aa03cc4350eea163a036c2af14c1010e180814d00f20384071811b0c563cd403f878307b205d404783010baa0ec406b811502220da43f1804d05fe1e9c036804282eb0b14517836901ad05b6191837682d713bc4b741699422167c510415d8a2e129a0aac609081d03ee30a80fa8063195c018407980f22592081c1a10205050e3f383ca827f1394359410f8002286202dc05b021d04761a5828481f717b40e440f7874e07ea072c5f30c7103763058ba881b3207457340c18782065205fc3d1085a18a47668957037e06f4064816f1126250437a89750b1d02e61db87370fed02b60da8869043a3e245e14069939a27a403480979036288a034c81d00d228844c98379023228140cb8453012e1bf40bd89c30fea119c4d840978e7207b2046c403080220ba03bca2f04150086010806b93d201a640a8a2480cf0ab44e14021804201864f4805d903a2882026c3b70e8a1fd201ec7330e7e196201cc205007a00e403d40378c52047448940319f0201aa017c00b030e302200dc05d036100564d18811133d004e177821a800325bc0008ef90431003e77c848c80030054000817d043500060b5800112ca0862000c0010026134400a816b075e006c02d810f00ee14bc007803104ea09c41c583af005e02340c48033800a2f0405f402f8f0601e45a786750625006e000801502d6006c01780130002136c2688015172a057424a85ab110a0624072402f875e0f643c1807907f607cc1b4401b8026000404b84d709a200540b583af0c6a00dc00d83fb14fa0e241e9860d005d006e00984d109b6000401b80970c5200540b586350cae00cc02687e300360362026c3ef075e01844f587851f0e08fc3844037802a05ac1d783d90f0601e41fd8369132a07dc072402f920e136c01985c50a3a2fea000c16b075e0054000808d1e8e19bc3fa821a800313dc00984d10002016c297817f02d1000627b801309b613440008499092a16ac442822a800318d400984d109b6135c0b5802f1f0209241f8865709ee00541d78995006605a4000826704b23c340538227023a2cba019c4db0c523b7c48389ea805f13dc009816b09b6134403c802f092a19fc115402f82d60ebc00a899502d207e40fb82030435007e06c83af0dce0fea009c069002a05ac1d78635018229f405683690026023401b8f46802703040098949005e020424584cd0c6a01a40b583af14fa00541b4801f006607dc71e807912f6162a00fc0150c6a01a40b583af018229f41b4802f00260204245862904e209d41c5838503be071c1b683130cea01e400f88e90096129401dc8111441004e31a80c10076004c026803b0c6a01a40b583af018229f404b801506d2)) (q (ReplayFast.packedGroup 6 0x2842073c593142d024638b81e680bb024402e40d5847203da048c81b07ce27644e68a23076e1cf403581b5063a0f9455e80d90d8e26c450283ed138500be30f87dd079a08e41d0831510d63b344ab809115e2242416982d905ae05bc1a0875310021be437b8283005d00de1e2803681a70b5410385dd02f22b1a03cc4170c4d014e1af82dd00a62c344038050805f08e41d08079005e242436681ef01aa034c417408982de039c044410d893e183c28084be81e30d9416e83b102ad02ce28080b281431064260408d893e1364314850106123e2c018843701410116315860f0fc6127c280802909b2038c0558333053a1b6c046819c805318ac30787e3093e140480d8f8b09b2049421b80ab053a05c4105851d00520112061c8a1051d02ce19e862f0c1e406c0928703026205c439a8873028502be2218626815b1b6c3708668814302ac199409f8b9a071a01cc3bd0c26258401c4037873a00da04ec6790cda08aa046c6fd12f205c4105834e810714542cb843880fb0eac1d489a480cf019c4f440739ff6219a024c723010500fe16a822c806f250c1ab854a805f02845338314803b287c00e80370ff200fc01781d9140a28944d889cd009228841838b6d13b228444a1886b1d9a074c0ed89b50efa25ba02bcbad136901263fc8a25079e17f40cc87dd06b61b74004871d0d8e18140e981db136a25bc30f877d013a21e443d887f110221b446888ef106e256c14081ab02ca27641b788e901722844340814f0fd627e40bb85af0b2228643ab85150ad6200451885330866172c02b86f7011900be004835b0cea0ec430287e303b60f5415f823b005e10144e580f0807f0d6c3638a05138600fc4e6823903b226c41d38079055e076c4b7403f8ff228944e18a0506b6002433a86ed0d820ec430283d503b625bc04f81d9015a21ac4388ecd10b2188c0e989b512120324150803f055613a42818beb021900de00e8037140a27a44e18049015e0c1c09589d913c60f041a5807d136202b417d886b05760ab4766896f139a074403989b50bba286203ec0af0256278c18389d913860ef40e6895f087626d4011807d139a28641568290815f270c502860514423be44e682ad078602bc4d883ed05f61b1c1ac8eed076e2762057ca211df227344e18a05077a257c21586c713c60d4c09188bd112e263c04f80b28093270c4f48a05144a02bc02489b1060e27641e383f280930c1c4ec89c3140a18143f1819f13360c744af8a110e3a1cc43638023080e0124059c1d712dd01262fa83c70736027c15d862308de17a44fc851309da0ffc25788df11c623c441e889b0a720fac1758252807f1fdc77686750dda1af423f4037803a00fc4f489cd07860ac401b8307129a1cec4ec8a1106ae0e641f588bb117a3b3443689431362075c0e6847b12de26d43be8a24806f28844f489cd140a00dc4f48a2106ba273415883c313620e741f588bd10da22dc13d896f029604644f48a2106ba273415883c313620e741f588bb1d9a0eec3028eed016605cc18b89e306d60e0c4da85dd0eca2864133813304c60c2c13640378232075c4b782b514420f0c302862501660c7438b89e3136a0d4c068803710fa3b3444f88bb02720fac4a2839914320ee44ec40378e2e26d406883bb1dda1b7433a819f0c6206ec50c816f04160ee4401803702ba114201fc01d0776181421d823b022628144f48a2512de0f1c15e80c3060e05044a68a8b0e762764508835707320fac45d88bd1d9a21b445b89b1039a00fc4da8909019211bc4e589f9010201bc1ff80491a8904664098a24822700741dd86051dda1b1c00587f70e3a075c11d89e91362030c183824f13b228441ab8b1f02920b4c1ed40c3877610ec057ca2513d2204c510404991ca0d9a01ec4490b761f241fa401d943e281401e80490dde288c0ed89c312de076406189b1015a21c444c831f139a090c77c8a251016288415c896f063e27341ea809f0d9e00741d48d9100f2094c1fb83f9046e07a46c988ff022608a404089d91b321e6c2584049940a076405881db12de288c4d88a2d10d622a444e8ecd10760eac3ed80af144a1df448489cd01920122057c9b1033225bc2e381a71df21bd43a989cd079a034431881bb14321e0c3b889e3144202bc1ba83548163074c4da403d829a287c51189e910322814510803d136a07344d881d112de22dc43888990162270c18f81019df22732058c12b039a26c450281d112de22dc43688bd13c60f041cf8707098a05ea01ec12b13c628141cf87db007a270c36780b112de3be404f82bb139a263c06882888163270c09580b100e627341f6816c8163278c50c85dd10f221b40eb80ac807b04ac4f183c1140a17ec1cf87db020225bc77c84c5139a034401e8a190c3a1774148887913b221b447783b3116e26c4303846f13f213b40588093036e0ed40a58181142100f60cb812b13c60f0408c81610b621dc437e816f0376047476689d9117600f41f583490fa904060dc812b13c628142fd839f03ae26c408089cd0306177450c81191326141c37e837902ea098c4ec82211421060e1e08ecd11760d4415883ea8203075c4d8812b13c618941f1823b058201cc4c386ff100a28640ad87530bba040443c89d910da0ecc0fb8b57035d060628a83ff088d05ee1a883ea82eb065c09582630232) (ReplayFast.packedGroup 6 0x273401489e28067009403f8a190066278c31782f50ea60cb44da4033853e0092017c01312dd00960128635027e00bc38b801303cd00be31a802500260792012c02504361084017801f143100be012821b0c660bbc0e58015136100a61e482d5074606641b8809b04720abc4358871121e227444c85c90fbe1f84022828b04a2032406680cf041205640f8816f0275009610d809900263002010c34d08d9004e010820f005e009400983010c1e007a012c21b0043004c02b802f0096007c0198029001e01341d88b6d07d205f4307801b170221843fb80d700421f240124033805e004c00f804b00ae0d9402683b116da05f43078b810fee11243e5803307f200ba025c02f00c22db4009801f0096006c06b83b10052183c3fb82e902fa220c0ff886107d200843e4805080431dd43eb869914562604010404b80c200bc1d88013003e183c3fb87cd0f9600a4174817d110607fc5b680338026007c02586370066142c06b4029805e0184009801f0586046c0144061891a015e017807f002500be030806b002600ec5d2801e80272864017820f0026015c1ea82c3010e276403a801300ae073c161802f00d22db42464069936201a45ba848c80d328444da8bad13c5015e035802f9df2004a00aca2101062842009c069041e00544ec801300fa2db41d8806900ea015c1e9836316ea073c16289b1002a273451280f7142226d413b802f0e3a010202bc01300fa2db403a89b10026278c50881cf00ad01f62468069802a2764009806900fa01d44d88a210106116c508407d843601a614f8069002a2762034c9cd00d2278c03e89b480d3073c009c03b00ea27a44d8806100d60a7c03484810146004c0608b33139a278c03389c3050e2812034c08500d226d2042c013038a0f943a98a11011203d44a1407d869a0f3406940498a2a012203ac1d500d601d400b806080eb075401d4069801e27644f189b1175a2842017ca050336276401789c280cb17b4034402380460072021c60900850056174801480bf18bc267401b87620fa444188610db61aa400d405d874207ac1a682f28033140400c405386fe050c0b884170dc20432023c3570109010e0d1851b0119003e1748015001e010c02382e9002a18d40298ef900d5014e1db836507aa308c51e405180a2048442b405190ae037c3d98150808f0ba400a8043008e11841f0806b01b200ea023c04705d20054474800e808f0ba400a8047039e218c035404780860ba400a8047117e072c01d40479df218d4246873d076e0a9c07783e10342079c1b28ef9036a011c02e805105c2014c154866d1395017639e837d071620c41ca8b11008e027a028c36105ba04f40f383ad15860c94023805080a71f643e9857b013a064c4038074808f2c345444021825e04844a980b5025e0082021c2e902d20052011c16b02fe259a010c0350981005601089cd0026019400a80530c6a123445f809700a612341b289b50086008c1c1805f029622fc4d8811113c6177443c886d035a0dbc43d88ab02f20f34103832f0eb62892011c635147a21a40da80870266046c16280231f12157a00ac63500262734032802100a6023c2ad829f03220f640438365136a066c1e680a103aa046c09682c500ba149451187db00fa26c44f189c30bba05e411c820710f234444158da110da011c00a405d81ee0f340cd805d0fb601f44f18a11138617740bc8239040e21e4518882b063637d202ec3cd142a01744f340a18c6a014c4da829f07b2021c1b281df01421d041da815f0622099416540a181ee0f344f1805d1421023e0478a3c80a7083c05083ad043623a40ea8053136a28844f182151421028631a81df0132086a04ec6510c9a1e4204bc0bf01e1023e1ec8087025a20b41b28869036a173404e831880a729a402940198c12127c07180e10156028400c408d8fca18bc2c040658076004c31a81e10c2621a403040219432008400f80430c52007c1ec820d0229010e021848c808b0abc147404380ca083a010c0211432007c032803b812e27a2010c9cd00260bb4010801f0c6a04fc022803a804318d40f18001026e010c01d8635027e184c4af808d0042139a046c635027e257c3098001026e00ec4c480218216008436d80ff017101b605b8274805318a43f1860f00520232034c59d00d901760bc82a31461004e4e6801313b10136549880d1521009606f855910ad006e2d9850e802b0b6c012401380ba004c0e789e8802725bc0478069002a004c026893f0435004e319801b0026043c0e5801b1442166c089817f0c2a2f3431c890b113a22a406381c513c61bd43a9832a803718cc1f2836505ea118c39f802d03ee006a047c01500d203541d68633018e071437e811906be023c073801e8233005403483e5075a2152089c63301cf083410d40d5875a0f941b28854811f1a6c1f281a1011d01a602e89e8802b005403481cb136101a602e8015135227bc1c088bf08bd005600a81cf00d5005600a896f091a23a400f85f302fe083c035873d036a0f5c1b286c7010e0aac06a80e70c2e281450c89c301ee01a2073c01f0be6282c50e89c50c2a039c034c2670c720c44486814b10da06aa00ac069102212341db860f02fa21844348a5f0d8e005415780d480db13c431c4069891a0edc307817d10c221a4363801500d201b406a40f78b26))) (q (q (ReplayFast.packedGroup 6 0x278c4da8a190152284200bc12b003a005c0ed801b136a2734033819100ca278c00f8a188037005c31280010a1a087c239801b016e00bc36f86e502b60d141bc838504e220a406d40178c4a000423986030fca005c12684ff017607741ec81a7075e118c04081170f8e0a741fd82650455005e000801707b207642e3862508e6180c00e846309fe0a7453c8bf30529005e4e189cd003a286409581910c4a000427c82cd12de008407e8eff0ede0de41df833113d208e41cd8029002e26d40bc89e2802f0e6c5e889e3136a16fc0688057002d00a64f389b702f2066c30e80d1002e2f5409a81c080431bd401d89b4801b28940098001093e00341f2847308c613fc0e88345049a1b940168947049619fc1fa400d80260f941a2800103a2031c2398603003a073423184ff007e0a74016867717e600844fd802a800b01cc4e4400380d227640008003002601841d8800900d2183c0be8851007a0012001c001002627a401a80450006004c000817d05a227a40eb80650a1a01a401a8367006e220c30787e3127a0104014837b06fe12ec00285bb008e0ff417285df024e046c777807f001a0144214404780260004001806502fa0b4428681d700d20d9c01b87e304fa15cc00c4037910601a41b9824f0b6e1cec0b186db06f612ec13e403580260004001817d05a2074415581d7024e00d42db873b02aa013201ac9b5136200dc508400380260004034817d110607fc01a89e913b200040be89c303d60adc0014035806a000400480458f9a093201ac069006a2db45ba81d913c627645088045136100d6000888300d205f40ff89e913b2011c4e140298db624f2001c003000b00e40094003806a000c2458052800700a449b80291c3600d423c8e150d0e004c2d78003090a384c002805b1ae61eb44628f431bf6016403b4035806a014e0148936806b1ecc0148e1b000a01d40378e131e923852014c0831c2a014c68b848f002601c4002806d1c2600a401a85a9052e000a038c63f0025014e00980850106385403880130b7618f4043866d0cde0e3c0298a22810f3d1c3578e1f0d2e388c07e840c810711dc0418d170d6a1f3c1178e10810b18fc00240838026168c5f683390ade0064000407f8b6e16ec4a8407d820a2fcc0c740638b5e10b4031407b8b76085a018c711006101de21f842680eb115c4fc4071889a27e2037c44b13f101b622089f8805f006c017403b855e00ea007c7f9001d001e06580068097012c05c406b8afe0512014c671005101a61838012803b007400940658592006c16740638a06245c0bb406183b6004a015c495005627e2007c49f049a003c06e8060808714ec271403f89fe010c199803f058d018621e86250fca14f418e81dc80bb20a440f40578fb611a2029ce1d0fda3882025c60500250066301849f003100c6370842280370004009860303ae04cc096811b024e0b041628429058e188c77d801b053a00c4818825d04ce09ac36f8171009609fc0a1404b806205c4818849f0c46180c025838708c61904181846b0b81012e34e80710c06047c38787110a3a1c6429083971eb60f7c189864106ce11ac3e985c08057012c053802b01d501462ba86d6809b1f5408b87d88097029c02584590882356a025cd55089a3ac2022c1b3008a28645d680b0808b004c510801d803a0002021c4ff0c06022c0c6403f97e627ec214403b879a03440618630804f002c36385d506fe1fec20e8b3b004e2d1a01cc24d000100ce27f8000800f001c083839106fe002c3638273104d00be05b84b7105201b2014c4871e99009606883cd1392214c0224023874e06a200ec5b104990006000801c803f081c0bc8df2803702dc0c640198c4617a200bc2b507861db431840138002287a007c62f0a02010c007801900a6406a007c043003202ca000c00f13b2005c035801b0066012c01d8017002600bc02689c30bda00040be81cb143200a401189b5003e164c4e68639067e242c1b18ecd0bba278a00fc5ed0026007c01189b5004a286200dc04d0bda00bc025803312be1b1c18e871d002e004c00d801f00462864014859301f618e40a5890d00f6225c0498076803700cc0e589b5002e289430b804d005e012c019831d0e3a00ec00d834906c6278c02e803f1146229c50c8ecd1172242403280c900c627e200dc017144a0f44025803b07d207ac02685ed005e0ba401982470072257c363831d0e3a2db4009805100f6052c5bc80571432006c06b89f909e201bc0948d1902de062c1a689e280af17b42c9851501f614dc47688f31d9a226448480f900ed01461f481eb0d8e024c25c84bd00ee001444a84f11d9a27e4484801b0d5210bc0648003092900ce019804b002e004c4d885f3009a250c436890d13860004087817d0052164c0118638809b00ec0258b6d142100ce1d0802f0076012c5b689b101360dc4438886f1132229415c803302a62842025c017091900ee00b820e806707ac03b82510d8e0dd417b8c0a8053185430b8a1c804b164c052402197e6132200bc0290042009400986350122004c31a801703c500a601d8021804a00cc0e5893f0052039401783af018e1bd40e2863307b21f9451187db074a3be43a982e9139a26c44f182b3040e00840cc88ad10b6227c11b828d019225fa014cef90066031c37a8025127e072c01789b11386) (ReplayFast.packedGroup 5 0x270c003823300f6284400a8a21042a14542fc89d90eae278c120800505ba0d7c0b78f851399001e01589b5002600040ed896f03b2002c4e180210ffa007450c89b10c0600fc3638007144609e42b2801f139a21ac43a85b707aa3b344aa8a1115e2177423a816f13c627641b189f4800f004c0ec802b0002076c005801d0c0626d401f84ff093e28643f1800300120ec436d8a210b82151429e8b990e8e3bec1c6838713b22fcc03e8055000e278c34f83468043004c0e9801303b226c451287f9144617fc012401d802607644d8801d144a1fe451185ff004d007600981d9136200043fe81db005600844b7801d136a052c4e1802310d63b343be8909139a032421482c709fe093421a870104c616c40b3804b003d00860108a1100521ff400981d9136217e4000860303b625bc01589b50016187c1e889c3000a27244e6886b1d9a255c48480c908520b1c031824d086a1c0437a85b11002288400f879d0fc6002402584d31f5227640a98bbc8057074c0094029802607644d885f9144a009e0e980258026171c37a81db12de07644d889b50016270c01281008043004c2d48038802f288c4f487fd001a206451040118c4a1f9430181a1093e17a406381c50ae2136c34d87150f1a07443128603039a13fc18780e901da017c00b85b5082225a454a8011096a02f200bc3e50b823c1c0818043088a00aa005c01d0c4a1f94000860303ba0f642e381a7075e1a6c00582170b6a16bc50c8017093e17a401087150969008628486250fca180c2f4894712d21c5420881471305005e0008625042e16bc2da8591034e1d4c1d783d90ffa003400b83fb1362006c00a835f13b1005e2f380010c4a085c284860307f20694410894704ca12142418094801700740ee85c7034e1a6c3fe86250002180c00b86c70dbe1b9424f800b1e950076512800102fa180c07981d9075e007c237824d0b2216dc2d88021144a2864000849f0c46007c07981d90c0600744e689b512de288c4d88a1101a20acc5f580490212276404982df00ba3bea00eca1901e60d8c1b2801c804300040be8a190b22007c51280f3067e11841b1801d803a1d6c00d401f944a28844058a22802f289431280010c06003400b8783006619042e08079061d005e000801708ba077200bca2507b20ebc00b83fb001a1ad40408001045609940c64017944a171c1d780010c4a180c00683f9002e00cc320801f00423b2a00fc1a70c0618943208081075e0f644be82f9060a009c447801e804303141c8801f8b8e069c34d86250c06127c0468f4b0ae21dda00bc369001b289400680131df2005a00ec9a713be279c02489d08037)) (q (ReplayFast.packedGroup 2 0x4c31180050c06289400b843d000e0d1407e83790e063bb40188040800f00040098a25000a005c00387e5087a006427f804f0b22003c00687530ae201ac00d801102b1001e27f860305e202b4057830e800b004c000824d002618ec2c88021005626d41e8801d1432186c00981d9136200040ed896f0016) (ReplayFast.packedGroup 0 0x3000200140794003800200144f4881300062882000c001093e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29695 : (runProg 6 (evenMask 217) (s29695,get4 s29695 0) p29695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h76 h80 h83 h84 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have good : Claims4 f s29695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3237,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5022 u12 12) u76 76),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1729,Z6372,Z1729,Z1729⟩,⟨(R u109 Z2356 109),(R Z7492 u83 83),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3467,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1155,Z5616,Z1155,Z1155⟩,⟨Z1857,Z6520,Z1857,Z1857⟩,⟨Z2575,(R Z7585 u83 83),Z2575,Z2575⟩⟩,⟨⟨Z365,Z3730,Z365,Z365⟩,⟨Z1345,(R (R Z5863 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u103 Z2060 103),Z6719,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z537 u12 12),Z4828,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1488 93),Z6106,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2233,Z6954,Z2233,Z2233⟩,Z3043⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1000 20),(R (R (R (R Z5051 u12 12) u56 56) u76 76) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1763 u97 97),(R Z6416 u83 83),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u109 Z2409 109),Z7509,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z267,Z3542,Z267,Z267⟩,⟨(R Z1195 u83 83),(R (R Z5694 u56 56) u120 120),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6564,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2626 u83 83),Z7706,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨(R u80 Z390 80),Z3794,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1370,(R Z5980 u83 83),Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z6800,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2962⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4899 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z6152,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2263,(R Z7055 u83 83),Z2263,Z2263⟩,(R u64 Z3059 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z6452,Z1819,Z1819⟩,⟨(R Z2482 u128 128),Z7529,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z296,Z3619,Z296,Z296⟩,⟨Z1230,Z5759,Z1230,Z1230⟩,⟨Z1972,Z6608,Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z7824,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3850,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,Z6012,Z1409,Z1409⟩,⟨Z2174,Z6824,Z2174,Z2174⟩,Z2988⟩,⟨⟨Z750,(R (R Z4959 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1554 29),Z6214,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2292 u76 76),Z7112,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3082⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3422,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,(R (R Z5505 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1835,Z6484,Z1835,Z1835⟩,⟨(R u49 Z2525 49),Z7550,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3675,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1287 93),Z5800,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2026 103),Z6662,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2777⟩,⟨⟨Z505,(R (R Z4736 u12 12) u76 76),Z505,Z505⟩,⟨Z1443,Z6056,Z1443,Z1443⟩,⟨Z2197,Z6866,Z2197,Z2197⟩,Z3022⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4996 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1593 93),Z6272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2323 109),Z7309,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3263,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z954,(R (R Z5027 u12 12) u76 76),Z954,Z954⟩,⟨(R Z1735 u33 33),Z6378,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u109 Z2360 109),(R Z7496 u83 83),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3501,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1169,Z5635,Z1169,Z1169⟩,⟨Z1861,Z6534,Z1861,Z1861⟩,⟨(R u49 Z2579 49),(R Z7625 u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3756,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1353,(R (R Z5870 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2067,(R Z6735 u83 83),Z2067,Z2067⟩,(R Z2835 u120 120)⟩,⟨⟨Z557,(R (R Z4855 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1492 93),(R Z6120 u83 83),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2238,(R Z6959 u83 83),Z2238,Z2238⟩,Z3047⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1004 20),(R (R Z5055 u12 12) u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1789 u33 33),(R Z6424 u83 83),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7514,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z276,Z3572,Z276,Z276⟩,⟨(R Z1200 u83 83),(R (R Z5703 u56 56) u120 120),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z1937,Z6576,Z1937,Z1937⟩,⟨Z2662,Z7715,Z2662,Z2662⟩⟩,⟨⟨(R u80 Z394 80),Z3811,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1381,Z5988,Z1381,Z1381⟩,⟨Z2150,(R Z6807 u83 83),Z2150,Z2150⟩,Z2968⟩,⟨⟨(R Z692 u16 16),(R (R Z4910 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),(R Z6182 u83 83),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2269,Z7085,Z2269,Z2269⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3372,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,(R (R Z5308 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1823,Z6460,Z1823,Z1823⟩,⟨(R u49 Z2496 49),Z7534,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨(R (R Z1249 u84 84) u120 120),Z5772,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1976,Z6624,Z1976,Z1976⟩,⟨Z2742,Z7846,Z2742,Z2742⟩⟩,⟨⟨Z455,Z3856,Z455,Z455⟩,⟨Z1413,Z6020,Z1413,Z1413⟩,⟨Z2178,Z6832,Z2178,Z2178⟩,Z2993⟩,⟨⟨(R u80 Z805 80),(R (R Z4972 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1564 29),Z6228,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2307 45),(R Z7202 u83 83),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3092⟩⟩,⟨⟨⟨Z141,Z3430,Z141,Z141⟩,⟨Z1135,Z5545,Z1135,Z1135⟩,⟨Z1845,Z6496,Z1845,Z1845⟩,⟨(R u49 Z2531 49),Z7555,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3691,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1307,(R (R Z5812 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2030,Z6676,Z2030,Z2030⟩,(R Z2781 u120 120)⟩,⟨⟨(R Z509 u76 76),(R (R Z4744 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6066,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2209,Z6893,Z2209,Z2209⟩,Z3026⟩,⟨⟨Z883,(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),Z883,Z883⟩,⟨(R u64 Z1624 64),(R Z6350 u83 83),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2328 109),Z7313,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3270 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z992 20),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1750,Z6394,Z1750,Z1750⟩,⟨(R u109 Z2364 109),Z7501,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z244,Z3510,Z244,Z244⟩,⟨Z1173,(R (R Z5648 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1865,Z6544,Z1865,Z1865⟩,⟨(R u49 Z2590 49),Z7661,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3763,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1357,Z5958,Z1357,Z1357⟩,⟨(R Z2082 u120 120),(R Z6766 u83 83),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z561 u76 76),Z4869,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),Z6132,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2242,Z6977,Z2242,Z2242⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1008 20),Z5148,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1799,(R Z6432 u83 83),Z1799,Z1799⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7519,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z283,Z3591,Z283,Z283⟩,⟨(R u20 Z1206 20),(R (R Z5734 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1950,Z6584,Z1950,Z1950⟩,⟨(R (R Z2677 u84 84) u120 120),Z7735,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z398,Z3820,Z398,Z398⟩,⟨Z1389,Z5996,Z1389,Z1389⟩,⟨Z2156,(R Z6811 u83 83),Z2156,Z2156⟩,Z2973⟩,⟨⟨(R u80 Z708 80),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),Z6190,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2274,Z7089,Z2274,Z2274⟩,Z3067⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1116,(R (R Z5469 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1827,Z6468,Z1827,Z1827⟩,⟨(R u113 Z2508 113),Z7540,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z3642,Z308,Z308⟩,⟨(R (R Z1253 u84 84) u120 120),Z5780,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u103 Z2013 103),Z6636,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2755 u56 56)⟩,⟨⟨Z476,Z3868,Z476,Z476⟩,⟨(R u20 Z1418 20),Z6035,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2184,Z6839,Z2184,Z2184⟩,Z2997⟩,⟨⟨(R u80 Z812 80),(R (R Z4979 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1569 29),Z6245,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2315 109),Z7206,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3455,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1142,(R (R Z5568 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1849,Z6504,Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z7570 u83 83),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z347,Z3710,Z347,Z347⟩,⟨Z1327,Z5842,Z1327,Z1327⟩,⟨Z2048,Z6684,Z2048,Z2048⟩,Z2785⟩,⟨⟨Z524,(R (R Z4748 u12 12) u76 76),Z524,Z524⟩,⟨(R u29 Z1470 29),Z6074,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2218,(R Z6946 u83 83),Z2218,Z2218⟩,Z3031⟩,⟨⟨Z901,(R (R Z5012 u12 12) u76 76),Z901,Z901⟩,⟨(R u80 Z1640 80),Z6358,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2332 45),Z7318,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u64 Z3277 64),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z996 20),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1756,(R Z6408 u83 83),Z1756,Z1756⟩,⟨(R u45 Z2386 45),Z7505,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z256,Z3531,Z256,Z256⟩,⟨Z1182,Z5666,Z1182,Z1182⟩,⟨Z1869,Z6552,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z7692,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z3771,Z386,Z386⟩,⟨Z1362,Z5966,Z1362,Z1362⟩,⟨(R u109 Z2115 109),Z6795,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4889,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z6142,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2247,Z7022,Z2247,Z2247⟩,Z3055⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1810 103),(R Z6440 u83 83),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2457 u16 16),Z7525,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z290,Z3613,Z290,Z290⟩,⟨(R u20 Z1213 20),(R (R Z5748 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1966,Z6596,Z1966,Z1966⟩,⟨Z2681,Z7761,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z408 1),Z3842,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,Z6004,Z1396,Z1396⟩,⟨Z2161,Z6818,Z2161,Z2161⟩,Z2983⟩,⟨⟨Z724,(R (R Z4952 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1534 93),Z6204,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2282,(R Z7095 u83 83),Z2282,Z2282⟩,(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1122,(R (R Z5490 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1831,Z6476,Z1831,Z1831⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7544,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3649,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1261 29),Z5786,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2021 103),Z6648,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2760 u56 56)⟩,⟨⟨(R Z483 u12 12),Z3881,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1426,Z6048,Z1426,Z1426⟩,⟨Z2188,Z6848,Z2188,Z2188⟩,Z3009⟩,⟨⟨(R u80 Z819 80),(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1583 93),Z6250,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2319 109),Z7210,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3462,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1146,Z5599,Z1146,Z1146⟩,⟨Z1853,Z6512,Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z7580 u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z357,Z3719,Z357,Z357⟩,⟨Z1335,(R (R Z5857 u56 56) u120 120),Z1335,Z1335⟩,⟨(R (R Z2054 u39 39) u56 56),Z6696,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,Z2805⟩,⟨⟨Z531,Z4803,Z531,Z531⟩,⟨(R u93 Z1484 93),Z6082,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2224,Z6950,Z2224,Z2224⟩,Z3035⟩,⟨⟨Z928,(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),Z928,Z928⟩,⟨(R u80 Z1649 80),Z6368,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2336 45),Z7390,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3258 u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5023 u12 12) u76 76),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1730,Z6373,Z1730,Z1730⟩,⟨(R u109 Z2357 109),(R Z7493 u83 83),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z194,Z3496,Z194,Z194⟩,⟨Z1158,Z5618,Z1158,Z1158⟩,⟨Z1858,Z6524,Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R Z7606 u83 83),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,Z3732,Z366,Z366⟩,⟨Z1347,(R (R Z5864 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u103 Z2061 103),Z6723,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u103 Z2830 103)⟩,⟨⟨Z551,Z4831,Z551,Z551⟩,⟨(R u93 Z1489 93),Z6108,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2235,Z6955,Z2235,Z2235⟩,Z3044⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1001 20),(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1765,(R Z6418 u83 83),Z1765,Z1765⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7510,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z269,Z3563,Z269,Z269⟩,⟨(R Z1196 u83 83),Z5695,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6570,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,Z7707,Z2628,Z2628⟩⟩,⟨⟨Z391,Z3795,Z391,Z391⟩,⟨Z1374,Z5982,Z1374,Z1374⟩,⟨(R Z2133 u97 97),Z6801,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2965⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4900 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z6172,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2266 u12 12),(R Z7082 u83 83),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3060⟩⟩,⟨⟨⟨Z87,Z3353,Z87,Z87⟩,⟨(R u93 Z1083 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,Z6454,Z1820,Z1820⟩,⟨(R u49 Z2490 49),Z7531,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z297,Z3620,Z297,Z297⟩,⟨Z1235,Z5768,Z1235,Z1235⟩,⟨Z1973,Z6610,Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z7825,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3852,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1410 u83 83),Z6014,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2175,Z6826,Z2175,Z2175⟩,Z2989⟩,⟨⟨(R u80 Z755 80),(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),Z6218,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2293 u76 76),Z7146,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3086⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3424,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,Z5526,Z1132,Z1132⟩,⟨Z1836,Z6486,Z1836,Z1836⟩,⟨(R u49 Z2527 49),Z7552,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3679,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1292 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),Z6664,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2778⟩,⟨⟨(R Z506 u76 76),(R (R Z4739 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1446,Z6058,Z1446,Z1446⟩,⟨Z2198,Z6876,Z2198,Z2198⟩,Z3023⟩,⟨⟨(R u80 Z827 80),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1594 93),Z6274,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2324 109),Z7310,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u64 Z3265 64),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z962 u17 17),(R (R Z5028 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1736 u33 33),Z6380,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2361 109),(R Z7497 u83 83),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3503,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1170,Z5637,Z1170,Z1170⟩,⟨Z1862,Z6536,Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z7635,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3758,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1354,(R (R Z5871 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2069,Z6736,Z2069,Z2069⟩,(R u49 Z2895 49)⟩,⟨⟨Z558,Z4859,Z558,Z558⟩,⟨(R u93 Z1493 93),Z6122,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2239,(R Z6963 u83 83),Z2239,Z2239⟩,Z3048⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3323,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),Z5067,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6426 u83 83),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u109 Z2420 109),Z7515,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z277,Z3575,Z277,Z277⟩,⟨Z1201,(R (R Z5704 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1940,Z6578,Z1940,Z1940⟩,⟨Z2668,Z7724,Z2668,Z2668⟩⟩,⟨⟨Z395,Z3813,Z395,Z395⟩,⟨Z1382,Z5990,Z1382,Z1382⟩,⟨Z2151,(R Z6808 u83 83),Z2151,Z2151⟩,Z2969⟩,⟨⟨(R Z693 u16 16),(R (R Z4911 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),(R Z6184 u83 83),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2270,Z7086,Z2270,Z2270⟩,(R u64 Z3064 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,Z5420,Z1108,Z1108⟩,⟨Z1824,Z6462,Z1824,Z1824⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7536,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z302,Z3637,Z302,Z302⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5775 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2006 103),Z6630,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2743⟩,⟨⟨Z459,Z3857,Z459,Z459⟩,⟨Z1414,Z6022,Z1414,Z1414⟩,⟨Z2180,Z6833,Z2180,Z2180⟩,Z2994⟩,⟨⟨(R u80 Z806 80),(R (R Z4973 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1565 29),Z6238,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2312 45),Z7203,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3093⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3451,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1136,(R (R Z5547 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1846,Z6498,Z1846,Z1846⟩,⟨(R u49 Z2532 49),Z7558,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z343,Z3696,Z343,Z343⟩,⟨Z1321,(R (R Z5813 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2041,Z6678,Z2041,Z2041⟩,(R Z2782 u120 120)⟩,⟨⟨Z510,(R (R Z4745 u12 12) u76 76),Z510,Z510⟩,⟨(R (R Z1464 u76 76) u84 84),Z6068,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2210,Z6903,Z2210,Z2210⟩,Z3028⟩,⟨⟨(R u20 Z894 20),(R (R Z5009 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1627 u16 16),(R Z6352 u83 83),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2329,Z7314,Z2329,Z2329⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3271 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z993 20),(R (R Z5039 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1751,(R Z6402 u83 83),Z1751,Z1751⟩,⟨(R u109 Z2365 109),Z7502,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z247,Z3512,Z247,Z247⟩,⟨Z1174,(R (R Z5649 u56 56) u120 120),Z1174,Z1174⟩,⟨Z1866,Z6546,Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z7667,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z382,Z3765,Z382,Z382⟩,⟨Z1358,Z5960,Z1358,Z1358⟩,⟨Z2083,Z6770,Z2083,Z2083⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z562 u76 76),Z4870,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),Z6134,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2243,Z6987,Z2243,Z2243⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1009 20),(R (R Z5153 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1800,(R Z6434 u83 83),Z1800,Z1800⟩,⟨(R u109 Z2424 109),Z7522,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z285,Z3594,Z285,Z285⟩,⟨(R u20 Z1207 20),(R (R Z5739 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1956,Z6586,Z1956,Z1956⟩,⟨(R Z2678 u84 84),Z7742,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u80 Z399 80),Z3823,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1390,Z5998,Z1390,Z1390⟩,⟨Z2157,(R Z6812 u83 83),Z2157,Z2157⟩,Z2976⟩,⟨⟨(R u80 Z710 80),(R (R Z4918 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1531 93),Z6192,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2276,Z7090,Z2276,Z2276⟩,Z3068⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1118,Z5474,Z1118,Z1118⟩,⟨Z1828,Z6470,Z1828,Z1828⟩,⟨(R u113 Z2511 113),Z7541,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,Z3644,Z314,Z314⟩,⟨Z1254,(R (R Z5783 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u103 Z2015 103),Z6638,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2756 u56 56)⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,⟨Z1420,Z6036,Z1420,Z1420⟩,⟨Z2185,Z6840,Z2185,Z2185⟩,Z2999⟩,⟨⟨(R u80 Z813 80),(R (R Z4980 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1580 93),Z6246,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2316 109),Z7207,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨Z174,Z3456,Z174,Z174⟩,⟨Z1143,(R (R Z5583 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1850,Z6506,Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z7571 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z3712,Z353,Z353⟩,⟨Z1329,(R (R Z5847 u56 56) u120 120),Z1329,Z1329⟩,⟨(R (R Z2051 u39 39) u56 56),Z6690,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R Z2786 u120 120)⟩,⟨⟨Z525,(R (R Z4749 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 Z1474 29),Z6076,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2219,Z6947,Z2219,Z2219⟩,Z3032⟩,⟨⟨(R Z908 u17 17),(R (R Z5014 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1643,Z6362,Z1643,Z1643⟩,⟨(R u45 Z2333 45),(R Z7320 u83 83),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3280 64),Z35,Z35⟩,⟨(R u20 Z997 20),(R (R Z5044 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1759 u97 97),(R Z6410 u83 83),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u45 Z2394 45),Z7506,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z261,Z3534,Z261,Z261⟩,⟨Z1183,(R (R Z5668 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1870,Z6554,Z1870,Z1870⟩,⟨(R u113 Z2612 113),Z7694,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3773,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1364,Z5968,Z1364,Z1364⟩,⟨(R u109 Z2116 109),Z6796,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2942⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4891,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z6144,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2248,Z7029,Z2248,Z2248⟩,Z3056⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z5216,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1811,(R Z6442 u83 83),Z1811,Z1811⟩,⟨(R u80 Z2468 80),Z7526,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z293,Z3614,Z293,Z293⟩,⟨Z1215,(R (R Z5749 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1967,Z6602,Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z7770,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z429,Z3843,Z429,Z429⟩,⟨Z1402,Z6006,Z1402,Z1402⟩,⟨Z2164,Z6821,Z2164,Z2164⟩,Z2984⟩,⟨⟨(R Z745 u16 16),(R (R Z4953 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),Z6208,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2285,(R Z7101 u83 83),Z2285,Z2285⟩,Z3072⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3401,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1124,(R (R Z5495 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1832,Z6478,Z1832,Z1832⟩,⟨Z2522,Z7546,Z2522,Z2522⟩⟩,⟨⟨(R Z323 u39 39),Z3651,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1266 29),Z5787,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2022 103),Z6654,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2768⟩,⟨⟨(R Z485 u12 12),Z3885,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u20 Z1428 20),(R Z6050 u83 83),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2189,Z6850,Z2189,Z2189⟩,Z3018⟩,⟨⟨(R u80 Z823 80),(R (R Z4988 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1590 93),Z6252,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2320 109),Z7285,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3463,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1147,(R (R Z5604 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1854,Z6514,Z1854,Z1854⟩,⟨(R u113 Z2556 113),(R Z7581 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z359,Z3725,Z359,Z359⟩,⟨Z1336,(R (R Z5858 u56 56) u120 120),Z1336,Z1336⟩,⟨(R (R Z2055 u39 39) u56 56),Z6704,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R Z533 u12 12),(R (R Z4809 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1485 93),Z6084,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2225,Z6951,Z2225,Z2225⟩,Z3037⟩,⟨⟨Z929,(R (R Z5018 u12 12) u76 76),Z929,Z929⟩,⟨(R Z1654 u128 128),Z6369,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2337 45),(R Z7489 u83 83),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3260 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z934 u81 81),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1733 u33 33),Z6374,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u109 Z2358 109),(R Z7494 u83 83),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3498,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,(R (R Z5621 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1859,Z6526,Z1859,Z1859⟩,⟨(R u49 Z2577 49),(R Z7612 u83 83),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z369,Z3737,Z369,Z369⟩,⟨Z1348,(R (R Z5865 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u103 Z2063 103),Z6725,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u103 Z2832 103)⟩,⟨⟨Z554,Z4839,Z554,Z554⟩,⟨(R u93 Z1490 93),Z6114,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2236,Z6956,Z2236,Z2236⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1002 20),(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6420 u83 83),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u109 Z2411 109),Z7512,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z270,Z3566,Z270,Z270⟩,⟨Z1198,Z5697,Z1198,Z1198⟩,⟨Z1924,Z6572,Z1924,Z1924⟩,⟨(R u20 Z2644 20),Z7709,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z392,Z3797,Z392,Z392⟩,⟨Z1377,Z5984,Z1377,Z1377⟩,⟨Z2136,Z6803,Z2136,Z2136⟩,Z2966⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4906 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z6178,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2267 u12 12),Z7083,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3061⟩⟩,⟨⟨⟨Z88,Z3355,Z88,Z88⟩,⟨(R Z1091 u81 81),Z5279,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1821,Z6456,Z1821,Z1821⟩,⟨(R u49 Z2491 49),Z7532,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z298,Z3632,Z298,Z298⟩,⟨Z1241,(R (R Z5770 u56 56) u120 120),Z1241,Z1241⟩,⟨Z1974,Z6612,Z1974,Z1974⟩,⟨Z2731,Z7835,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1411 u83 83),Z6016,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2176,Z6829,Z2176,Z2176⟩,Z2990⟩,⟨⟨(R u80 Z757 80),(R (R Z4965 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1556 29),Z6220,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2294 u76 76),Z7165,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3087⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3427,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,(R (R Z5528 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1837,Z6488,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z7553,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z334,Z3689,Z334,Z334⟩,⟨(R u93 Z1299 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2028 103),Z6668,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2779⟩,⟨⟨(R Z507 u76 76),(R (R Z4741 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1452,Z6062,Z1452,Z1452⟩,⟨Z2199,Z6887,Z2199,Z2199⟩,Z3024⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4999 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1595 93),Z6280,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2325 109),Z7311,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3267 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z990 20),(R (R Z5036 u12 12) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1737 u33 33),Z6382,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2362 109),(R Z7498 u83 83),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3505,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,(R (R Z5639 u56 56) u120 120),Z1171,Z1171⟩,⟨Z1863,Z6540,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z7637,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3759,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1355,Z5954,Z1355,Z1355⟩,⟨Z2071,Z6740,Z2071,Z2071⟩,Z2916⟩,⟨⟨(R Z559 u76 76),(R (R Z4864 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),Z6124,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2240,(R Z6968 u83 83),Z2240,Z2240⟩,Z3049⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3324,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1006 20),Z5120,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 Z1796 103),(R Z6428 u83 83),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2421 109),Z7516,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z281,Z3577,Z281,Z281⟩,⟨Z1203,(R (R Z5713 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1943,Z6580,Z1943,Z1943⟩,⟨(R Z2675 u120 120),Z7725,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u80 Z396 80),Z3814,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1383,Z5992,Z1383,Z1383⟩,⟨Z2152,(R Z6809 u83 83),Z2152,Z2152⟩,Z2970⟩,⟨⟨(R Z694 u16 16),(R (R Z4912 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z6186,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2271,Z7087,Z2271,Z2271⟩,(R u64 Z3065 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,(R (R Z5460 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1825,Z6464,Z1825,Z1825⟩,⟨(R u113 Z2506 113),Z7537,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z303,Z3639,Z303,Z303⟩,⟨(R Z1251 u120 120),Z5778,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2009 103),Z6632,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2753⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,⟨(R u20 Z1415 20),Z6024,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2182,Z6834,Z2182,Z2182⟩,Z2995⟩,⟨⟨(R u80 Z807 80),(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1567 29),(R Z6242 u83 83),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2313 109),Z7204,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3094⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3452,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1137,Z5552,Z1137,Z1137⟩,⟨Z1847,Z6500,Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z7559,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3707,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1322,(R (R Z5839 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2043,Z6680,Z2043,Z2043⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z511 u76 76),(R (R Z4746 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1465 u76 76) u84 84),Z6070,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2212,Z6909,Z2212,Z2212⟩,Z3029⟩,⟨⟨(R u20 Z897 20),(R (R Z5010 u12 12) u76 76),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1637,Z6354,Z1637,Z1637⟩,⟨(R u45 Z2330 45),Z7315,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3274 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z994 20),(R (R Z5040 u12 12) u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1754,(R Z6404 u83 83),Z1754,Z1754⟩,⟨(R u45 Z2383 45),Z7503,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z249,Z3527,Z249,Z249⟩,⟨Z1177,Z5657,Z1177,Z1177⟩,⟨Z1867,Z6548,Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z7680,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3767,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1359,Z5962,Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R Z6793 u83 83),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z563 u76 76),(R (R Z4872 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1498 93),Z6138,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2244,Z6989,Z2244,Z2244⟩,(R u64 Z3053 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1015 20),Z5158,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u103 Z1808 103),(R Z6436 u83 83),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2435,Z7523,Z2435,Z2435⟩⟩,⟨⟨Z286,Z3595,Z286,Z286⟩,⟨Z1209,(R (R Z5743 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1962,Z6588,Z1962,Z1962⟩,⟨(R (R Z2679 u84 84) u120 120),Z7749,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z402,Z3830,Z402,Z402⟩,⟨Z1392,Z6000,Z1392,Z1392⟩,⟨Z2158,(R Z6813 u83 83),Z2158,Z2158⟩,Z2978⟩,⟨⟨Z714,(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),Z714,Z714⟩,⟨(R u93 Z1532 93),Z6196,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2279,Z7092,Z2279,Z2279⟩,(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3390,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1119,(R (R Z5477 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1829,Z6472,Z1829,Z1829⟩,⟨(R u113 Z2512 113),Z7542,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z317,Z3645,Z317,Z317⟩,⟨(R u29 Z1255 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),Z6640,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z480 u12 12),Z3879,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u20 Z1422 20),Z6038,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2186,Z6842,Z2186,Z2186⟩,Z3000⟩,⟨⟨(R u80 Z817 80),(R (R Z4981 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1581 93),Z6247,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2317 109),Z7208,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨Z180,Z3458,Z180,Z180⟩,⟨Z1144,Z5591,Z1144,Z1144⟩,⟨Z1851,Z6508,Z1851,Z1851⟩,⟨(R u113 Z2553 113),(R Z7572 u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,Z3715,Z354,Z354⟩,⟨Z1330,(R (R Z5848 u56 56) u120 120),Z1330,Z1330⟩,⟨(R Z2052 u39 39),Z6692,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2787⟩,⟨⟨Z528,Z4758,Z528,Z528⟩,⟨(R u29 Z1477 29),Z6078,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2220,Z6948,Z2220,Z2220⟩,Z3033⟩,⟨⟨Z926,(R (R Z5015 u12 12) u76 76),Z926,Z926⟩,⟨(R u80 Z1644 80),Z6364,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2334 45),(R Z7321 u83 83),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u64 Z3283 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z998 20),(R (R Z5046 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1761 u97 97),(R Z6412 u83 83),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u45 Z2395 45),Z7507,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z262,Z3536,Z262,Z262⟩,⟨Z1184,(R (R Z5676 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u45 Z1880 45),Z6556,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2613 113),Z7700,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3774,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1368,Z5974,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z6798,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2946⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4894 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),Z6148,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2253,Z7039,Z2253,Z2253⟩,(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z5240,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1815 u97 97),(R Z6444 u83 83),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u80 Z2474 80),Z7527,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z294,Z3615,Z294,Z294⟩,⟨(R u20 Z1218 20),Z5754,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1969,Z6604,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z7789,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1407 u83 83),Z6008,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2165,Z6822,Z2165,Z2165⟩,Z2985⟩,⟨⟨(R Z747 u16 16),(R (R Z4956 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),Z6210,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2290 u76 76),(R Z7104 u83 83),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3413,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1125,(R (R Z5499 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1833,Z6480,Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z7547,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3672,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1281 93),Z5788,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2024 103),Z6656,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2769⟩,⟨⟨Z495,Z3889,Z495,Z495⟩,⟨(R u20 Z1431 20),(R Z6052 u83 83),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2193,Z6857,Z2193,Z2193⟩,Z3020⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4992 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1591 93),Z6256,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2321 109),(R Z7307 u83 83),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3464,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1148,Z5608,Z1148,Z1148⟩,⟨Z1855,Z6516,Z1855,Z1855⟩,⟨(R u113 Z2557 113),(R Z7582 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3726,Z360,Z360⟩,⟨Z1337,(R (R Z5859 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u103 Z2057 103),Z6713,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u103 Z2827 103)⟩,⟨⟨(R Z534 u12 12),Z4815,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1486 93),Z6092,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2230,Z6952,Z2230,Z2230⟩,Z3038⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5019 u12 12) u76 76),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,⟨(R u45 Z2338 45),(R Z7490 u83 83),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3261 u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z941 20),(R (R Z5026 u12 12) u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1734 u33 33),Z6375,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u109 Z2359 109),(R Z7495 u83 83),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3500,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,(R (R Z5634 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1860,Z6528,Z1860,Z1860⟩,⟨(R u49 Z2578 49),(R Z7615 u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z372,Z3741,Z372,Z372⟩,⟨Z1349,(R (R Z5869 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u103 Z2065 103),Z6726,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u103 Z2833 103)⟩,⟨⟨Z556,Z4849,Z556,Z556⟩,⟨(R u93 Z1491 93),Z6116,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2237,Z6957,Z2237,Z2237⟩,Z3046⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1003 20),(R (R Z5054 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6422 u83 83),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u109 Z2412 109),Z7513,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z272,Z3569,Z272,Z272⟩,⟨(R Z1199 u83 83),(R (R Z5698 u56 56) u120 120),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z1936,Z6574,Z1936,Z1936⟩,⟨(R Z2649 u56 56),Z7713,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u80 Z393 80),Z3799,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1380,Z5986,Z1380,Z1380⟩,⟨Z2145,(R Z6806 u83 83),Z2145,Z2145⟩,Z2967⟩,⟨⟨Z671,(R (R Z4909 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1508 29),Z6180,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2268 u12 12),Z7084,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3062⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z5307 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1822,Z6458,Z1822,Z1822⟩,⟨(R u49 Z2492 49),Z7533,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z299,Z3633,Z299,Z299⟩,⟨(R Z1248 u84 84),Z5771,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1975,Z6620,Z1975,Z1975⟩,⟨Z2734,Z7844,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z452 65),Z3855,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1412 u83 83),Z6018,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2177,Z6831,Z2177,Z2177⟩,Z2991⟩,⟨⟨Z776,(R (R Z4967 u12 12) u76 76),Z776,Z776⟩,⟨(R u29 Z1557 29),Z6224,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2299 45),Z7174,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3088⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3428,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1134,Z5542,Z1134,Z1134⟩,⟨Z1838,Z6494,Z1838,Z1838⟩,⟨(R u49 Z2530 49),Z7554,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3690,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1304 u81 81),(R (R Z5811 u56 56) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u103 Z2029 103),Z6674,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2780⟩,⟨⟨(R Z508 u76 76),(R (R Z4742 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6064,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2207,Z6889,Z2207,Z2207⟩,Z3025⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z5000 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1606,Z6284,Z1606,Z1606⟩,⟨(R u109 Z2326 109),Z7312,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3268 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z991 20),(R (R Z5037 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1749,Z6386,Z1749,Z1749⟩,⟨(R u109 Z2363 109),(R Z7499 u83 83),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,(R (R Z5643 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1864,Z6542,Z1864,Z1864⟩,⟨(R u49 Z2589 49),Z7638,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z380,Z3762,Z380,Z380⟩,⟨Z1356,Z5956,Z1356,Z1356⟩,⟨Z2074,Z6742,Z2074,Z2074⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z560 u76 76),Z4865,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),Z6126,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2241,Z6974,Z2241,Z2241⟩,Z3050⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1007 20),Z5132,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 Z1797 103),(R Z6430 u83 83),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7517,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z282,Z3589,Z282,Z282⟩,⟨Z1204,(R (R Z5721 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1947,Z6582,Z1947,Z1947⟩,⟨(R (R Z2676 u84 84) u120 120),Z7733,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z397 80),Z3816,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1386,Z5994,Z1386,Z1386⟩,⟨Z2154,(R Z6810 u83 83),Z2154,Z2154⟩,Z2972⟩,⟨⟨(R Z695 u16 16),(R (R Z4915 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z6188,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2273,Z7088,Z2273,Z2273⟩,Z3066⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z5464,Z1114,Z1114⟩,⟨Z1826,Z6466,Z1826,Z1826⟩,⟨(R u113 Z2507 113),Z7539,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z306,Z3641,Z306,Z306⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5779 u56 56) u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u103 Z2010 103),Z6634,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2754⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,⟨Z1417,Z6030,Z1417,Z1417⟩,⟨Z2183,Z6836,Z2183,Z2183⟩,Z2996⟩,⟨⟨(R u80 Z811 80),(R (R Z4976 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1568 29),(R Z6244 u83 83),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2314 109),Z7205,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3098⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3454,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1140,(R (R Z5555 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1848,Z6502,Z1848,Z1848⟩,⟨(R u113 Z2550 113),(R Z7567 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3708,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1323,Z5840,Z1323,Z1323⟩,⟨Z2045,Z6682,Z2045,Z2045⟩,(R Z2784 u120 120)⟩,⟨⟨Z512,(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),Z512,Z512⟩,⟨(R u29 Z1469 29),Z6072,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2217,Z6918,Z2217,Z2217⟩,Z3030⟩,⟨⟨Z900,(R (R Z5011 u12 12) u76 76),Z900,Z900⟩,⟨(R u80 Z1638 80),Z6356,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2331 45),Z7317,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3276 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z995 20),(R (R Z5041 u12 12) u76 76),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1755,(R Z6406 u83 83),Z1755,Z1755⟩,⟨(R u45 Z2385 45),Z7504,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z255,Z3528,Z255,Z255⟩,⟨Z1178,(R (R Z5659 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1868,Z6550,Z1868,Z1868⟩,⟨(R u113 Z2603 113),Z7690,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z385,Z3769,Z385,Z385⟩,⟨Z1360,Z5964,Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z6794,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z564,Z4883,Z564,Z564⟩,⟨(R u93 Z1499 93),Z6140,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2245,Z7010,Z2245,Z2245⟩,Z3054⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z5163,Z1042,Z1042⟩,⟨(R u103 Z1809 103),(R Z6438 u83 83),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u64 Z2452 64),Z7524,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z289,Z3596,Z289,Z289⟩,⟨(R u20 Z1212 20),(R (R Z5747 u56 56) u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1963,Z6592,Z1963,Z1963⟩,⟨(R (R Z2680 u84 84) u120 120),Z7751,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,⟨Z1393,Z6002,Z1393,Z1393⟩,⟨Z2159,(R Z6815 u83 83),Z2159,Z2159⟩,Z2979⟩,⟨⟨Z722,(R (R Z4935 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1533 93),Z6200,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2280,Z7093,Z2280,Z2280⟩,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3393,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1121,Z5479,Z1121,Z1121⟩,⟨Z1830,Z6474,Z1830,Z1830⟩,⟨(R u113 Z2515 113),Z7543,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z321,Z3647,Z321,Z321⟩,⟨(R u29 Z1260 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2019 103),Z6644,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2758 u56 56)⟩,⟨⟨(R Z481 u12 12),Z3880,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u20 Z1424 20),Z6046,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2187,Z6845,Z2187,Z2187⟩,Z3005⟩,⟨⟨(R u80 Z818 80),(R (R Z4984 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1582 93),Z6248,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2318 109),Z7209,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3460,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1145,(R (R Z5594 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1852,Z6510,Z1852,Z1852⟩,⟨(R u113 Z2554 113),(R Z7578 u83 83),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z356,Z3716,Z356,Z356⟩,⟨Z1332,(R (R Z5849 u56 56) u120 120),Z1332,Z1332⟩,⟨(R (R Z2053 u39 39) u56 56),Z6694,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z2802⟩,⟨⟨Z529,Z4799,Z529,Z529⟩,⟨(R u29 Z1483 29),Z6080,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2223,Z6949,Z2223,Z2223⟩,Z3034⟩,⟨⟨Z927,(R (R Z5016 u12 12) u76 76),Z927,Z927⟩,⟨(R u80 Z1646 80),Z6366,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2335 45),(R Z7323 u83 83),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u64 (R Z3289 u56 56) 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z999 20),(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1762 u97 97),(R Z6414 u83 83),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u45 Z2398 45),Z7508,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z263,Z3540,Z263,Z263⟩,⟨Z1190,(R (R Z5689 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6560,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2615 113),Z7702,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z389,Z3793,Z389,Z389⟩,⟨Z1369,(R Z5978 u83 83),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6799,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2947⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4898 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),Z6150,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2254,Z7054,Z2254,Z2254⟩,(R u64 Z3058 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z5252,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z6450,Z1818,Z1818⟩,⟨(R u80 Z2479 80),Z7528,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z295,Z3617,Z295,Z295⟩,⟨Z1229,(R (R Z5757 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1971,Z6606,Z1971,Z1971⟩,⟨(R u113 Z2713 113),Z7810,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1408 u83 83),Z6010,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2171,Z6823,Z2171,Z2171⟩,Z2987⟩,⟨⟨(R Z748 u16 16),(R (R Z4957 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z6212,Z1553,Z1553⟩,⟨(R Z2291 u76 76),Z7110,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3081⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,(R (R Z5503 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1834,Z6482,Z1834,Z1834⟩,⟨(R u49 Z2524 49),Z7549,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z329,Z3674,Z329,Z329⟩,⟨(R u93 Z1286 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2025 103),Z6660,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2770⟩,⟨⟨Z504,(R (R Z4734 u12 12) u76 76),Z504,Z504⟩,⟨Z1440,Z6054,Z1440,Z1440⟩,⟨Z2196,Z6864,Z2196,Z2196⟩,Z3021⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4995 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1592 93),Z6270,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2322 109),Z7308,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3465,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1154,(R (R Z5613 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1856,Z6518,Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z7583 u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z363,Z3729,Z363,Z363⟩,⟨Z1344,Z5861,Z1344,Z1344⟩,⟨(R u103 Z2058 103),(R Z6718 u83 83),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2828⟩,⟨⟨(R Z536 u12 12),Z4823,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),Z6096,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2231,Z6953,Z2231,Z2231⟩,Z3042⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5020 u12 12) u76 76),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1723,Z6371,Z1723,Z1723⟩,⟨(R u45 Z2339 45),(R Z7491 u83 83),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3216 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29695 ok29695)
