import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310388927) (lf 134153572876356) (lf 57349)) (node (lf 35736342732825) (lf 1474612) (lf 35736342732825) (lf 35736342732825)) (node (lf 2056363) (lf 85221278220296) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 8560226075896518934540) (lf 2056395) (lf 2056395))) (node (node (lf 9740205152083657170950) (lf 3473695) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15637749925) (lf 95667712540696) (lf 15637749925) (lf 15637749925)) (node (lf 46734412161093) (lf 90170355646496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 9445561709443177447444) (lf 1990887) (lf 1990887))) (node (node (lf 14161436819) (lf 3473751) (lf 14161436819) (lf 14161436819)) (node (lf 8781505959233624260750) (lf 6715371534432717832222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 16845946950) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1071957873766367264) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026205551489900678) (lf 1245208) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 117659019165736) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 90169080578056) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 8707745999584586399782) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630585349) (lf 8657838145) (lf 135253218738246) (lf 4630585349)) (node (lf 810742502202318980) (lf 138551887888456) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953559197) (lf 1153059502443986952) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 891790796242812942) (lf 16980386013) (lf 16980386013))) (node (node (lf 9597722763) (lf 3375405) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 7822338305145354944536) (lf 15772000427) (lf 15772000427)) (node (lf 954875284611965060) (lf 828752501791981604) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638241477) (lf 10066591766) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339626131) (lf 3162467) (lf 99516339626131) (lf 99516339626131)) (node (lf 1089971177462849682) (lf 98966650126366) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912724082885) (lf 1130538760359821392) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598572) (lf 1153035862406725664) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101715094462613) (lf 139648446742556) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558569) (lf 9371900847131911159852) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330671253) (lf 101164197019656) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 9003056034351061729318) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 9445795929609149972560) (lf 13221798021)) (node (lf 127005338443943) (lf 7526974227183351070744) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523341879) (lf 891797947900542990) (lf 8523341879) (lf 8523341879)) (node (lf 1040479) (lf 8781541969884674048014) (lf 1040479) (lf 1040479))) (node (node (lf 112711552835723) (lf 3277113) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906218155) (lf 9297870667660967264284) (lf 15906218155) (lf 15906218155)) (node (lf 1646665) (lf 1130517866820010022) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 8560172038198548529174) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573477) (lf 117658348077086) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132620) (lf 1130537662458789992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 8560036937906308562980) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269899) (lf 98967321215016) (lf 1269899) (lf 1269899)) (node (lf 106115288703129) (lf 139650057355316) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116164807) (lf 9445624753240890982408) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072827) (lf 114361557975096) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355786375) (lf 3211535) (lf 140753863966836) (lf 13355786375)) (node (lf 31338833174537) (lf 7084306412609045069848) (lf 31338833174537) (lf 31338833174537)) (node (lf 70922862534689) (lf 1130533258775068692) (lf 70922862534689) (lf 70922862534689)) (node (lf 106390194929471084095471648) (lf 9445804900524521013262) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 96217938911371) (lf 3162439) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328842320922066958) (lf 7822284264148849655836) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455614601) (lf 1044936279022436408) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 8781695096670051434518) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 100615985504407) (lf 3441023) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772698647) (lf 100066832859176) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 6789077433839769534472) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 129753378816036) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664234464075638292494) (lf 138550008840236) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1007679) (lf 138551351017536) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 8781713103371979554824) (lf 778323) (lf 778323)) (node (lf 9445872513900345131196) (lf 8781713129760258621496) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1161938600137375748) (lf 9445881521099197104318) (lf 9445777908613570691140) (lf 1161938600137375748)) (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 1130494775062216712) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 127552744914956) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261111943) (lf 3195173) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524425) (lf 7084360455804573614104) (lf 12416524425) (lf 12416524425)) (node (lf 11953940565910847266820) (lf 138001863180320) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315726437) (lf 9076689878363098628116) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004497941) (lf 3440987) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953428137) (lf 92369580261406) (lf 12953428137) (lf 12953428137)) (node (lf 1679437) (lf 1071965573368102982) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 936857579513495584) (lf 8389500973) (lf 8389500973))) (node (node (lf 13745439023113) (lf 92369446043676) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 7084360466799689891884) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 9445471630853560107016) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 9445624769733565399078) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2483200005) (lf 141304224555201) (lf 9076843028238220197958) (lf 2483200005)) (node (lf 1026919682631049348) (lf 138552156323916) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16980091061) (lf 1130517865075179532) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 1098956382188863502) (lf 14832803997) (lf 14832803997))) (node (node (lf 13624270987) (lf 3506477) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981860438154) (lf 9371864807339775852568) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1630279) (lf 11007123492) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 90170020102166) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339658901) (lf 3211625) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987412501) (lf 9371765731446508404766) (lf 64324987412501) (lf 64324987412501)) (node (lf 112713566560397) (lf 16846258284) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413527748780) (lf 16375513120) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84122707067016) (lf 98966650126366) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953542169) (lf 139649520484396) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098999269653364884) (lf 9076626821371245559816) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323383) (lf 107764488110136) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 129757942218856) (lf 1543577607)) (node (lf 127005875364007) (lf 9371648634557661675544) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 10403037198) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 9002947934765865107470) (lf 17114603743) (lf 17114603743))) (node (node (lf 112711552966797) (lf 3350935) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992677) (lf 7822176177757792567324) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874311) (lf 1130531060959739942) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 9076689879462610255894) (lf 15638257863) (lf 15638257863))) (node (node (lf 17044108140563) (lf 3187075) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025317) (lf 6641602578033813061672) (lf 134702591025317) (lf 134702591025317)) (node (lf 7449747527) (lf 1130537662727225452) (lf 7449747527) (lf 7449747527)) (node (lf 7449976913) (lf 101166076067876) (lf 7449976913) (lf 7449976913))) (node (node (lf 85837127663781805736280084) (lf 112161460944936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 864792845495992488) (lf 112162400469046) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122609976533143) (lf 9002947931467330224136) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 9002947957855609290808) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208417415) (lf 3277079) (lf 9445840982098098176110) (lf 11208417415)) (node (lf 57728185999397) (lf 92369177608216) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806492703664705601568) (lf 747682760361295894) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 141302345474257) (lf 891794094777696276) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95667109314694) (lf 3457357) (lf 95667109314694) (lf 95667109314694)) (node (lf 11745452175) (lf 7822338307344378200092) (lf 11745452175) (lf 11745452175)) (node (lf 128106595131529) (lf 1130537659237564472) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 11006148640) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 105564391079976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794705) (lf 9445408580458776805384) (lf 794705) (lf 794705)) (node (lf 16309182643) (lf 8707908128071660404772) (lf 16309182643) (lf 16309182643))) (node (node (lf 105014031999119) (lf 105564793733166) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548467) (lf 139651399532616) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 936825693675978764) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 8560181070686570725444) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138823) (lf 70927023841377) (lf 8707800060372300988486) (lf 1138823)) (node (lf 10773348927599102173188) (lf 109964048269376) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4094074925) (lf 1130517864806744072) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 8707908114877520871436) (lf 6241820749) (lf 6241820749))) (node (node (lf 756688309476966532) (lf 3326245) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118005452542083208) (lf 7527091320773662916632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713432342661) (lf 2056224) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 129752305074196) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886311080) (lf 7084324430306089467934) (lf 12886311080) (lf 12886311080)) (node (lf 44535388872717) (lf 13959913552) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 1071965570347876384) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31337759301641) (lf 100066027552796) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 100067101294636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 91268592222216) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041811574325428) (lf 9076734924254977064998) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 10000343173) (lf 1157564759124213952) (lf 129756331606096) (lf 10000343173)) (node (lf 56628003266567) (lf 139652204838996) (lf 56628003266567) (lf 56628003266567)) (node (lf 9298023808193998979228) (lf 1130533258238197772) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 8781397854696597929998) (lf 1826911) (lf 1826911))) (node (node (lf 42333143932939) (lf 3506479) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403915789) (lf 123155503644696) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 1130533259848810532) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 7305739397988488773654) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987297813) (lf 7896071241543333707806) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724033677) (lf 16846323828) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 1071984262045827104) (lf 8523735087) (lf 8523735087))) (node (node (lf 101165338624136) (lf 112160789856286) (lf 101165338624136) (lf 101165338624136)) (node (lf 11511056563710483300376) (lf 105564793733166) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1761367) (lf 8707745983091911983112) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365750) (lf 9445615772429915291704) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 140753058660456) (lf 2617368583)) (node (lf 1035927981531660455) (lf 7526983234382605828120) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12819292335) (lf 1071941932995690510) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 130851414065166) (lf 17114587295) (lf 17114587295))) (node (node (lf 918828892453707914) (lf 3506497) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15906349229) (lf 7822194192156302082076) (lf 15906349229) (lf 15906349229)) (node (lf 44535120437257) (lf 1130537658029604902) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 9076734915458884042774) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 7379481348182792060968) (lf 134702322458773) (lf 134702322458773)) (node (lf 5033746447) (lf 1130538762373087342) (lf 5033746447) (lf 5033746447)) (node (lf 7315726417) (lf 7305793448880598712356) (lf 7315726417) (lf 7315726417))) (node (node (lf 121506572181645) (lf 139649252048936) (lf 121506572181645) (lf 121506572181645)) (node (lf 864792845361676440) (lf 139650191573046) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1108007568553951382) (lf 129751499767816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658288700) (lf 129754720993336) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122313) (lf 3391773) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 6715389545532692463640) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744825) (lf 10403102742) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 1153002877057499156) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1543675923) (lf 3457359) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 116558702215196) (lf 16040452263) (lf 16040452263)) (node (lf 8560226109437932765320) (lf 13154607172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 936839987327189024) (lf 1925227) (lf 1925227))) (node (node (lf 100615985488007) (lf 95667712540696) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 9298059825442386935848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556937) (lf 936823494652723208) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415221) (lf 101166210285606) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 999903581552459918) (lf 117659421818926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564851) (lf 139651667968076) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 8560036924712169029644) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186097745982) (lf 8560226106682844512324) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1089541) (lf 70927023611969) (lf 127556637229126) (lf 1089541)) (node (lf 99517145063557) (lf 1572928) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107757) (lf 1130531058946473992) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 6789077437138304417806) (lf 6241755165) (lf 6241755165))) (node (node (lf 900812294652502148) (lf 3260711) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7181033515) (lf 7896071238244798824472) (lf 7181033515) (lf 7181033515)) (node (lf 117111747289221) (lf 140747891277856) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 9003056024455457079316) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371656237060) (lf 3473761) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 100344237589254090412032012) (lf 1130533262801600592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 1044949469739221024) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31338296188937) (lf 116558702215196) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515577) (lf 7822338316140471222316) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 9445480638052814864392) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 135251071254566) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 140751448047696) (lf 11074117765)) (node (lf 10847144912192706764806) (lf 2080894) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362592287) (lf 738675560569667598) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 8781478919489890746382) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887797121270128132100) (lf 3359031) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11068532865973856059404) (lf 6198817663272125448220) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 117661167575174) (lf 1130511269750145062) (lf 117661167575174) (lf 117661167575174)) (node (lf 7047274535) (lf 8781478923887937257494) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283269) (lf 3482023) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 112160789856286) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886822541) (lf 17181925504) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 6789149506826970382372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221195) (lf 138549069316126) (lf 221195) (lf 221195)) (node (lf 106115288719529) (lf 9371765743541136310324) (lf 106115288719529) (lf 106115288719529)) (node (lf 12617996332616565440534) (lf 108860778528776) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9372058511608756486326) (lf 8707755016679445807160) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 140753327095916) (lf 4765048839)) (node (lf 1384489) (lf 9371657641756916432920) (lf 1384489) (lf 1384489)) (node (lf 17114325167) (lf 1130517865612050452) (lf 17114325167) (lf 17114325167)) (node (lf 70925010214945) (lf 8781695092272004923406) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 25840603750407) (lf 3195205) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709974640019669132) (lf 9371729701549977747484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 936849887965347896) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 130851950936086) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87421443301523) (lf 3539325) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 98967321215016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12322920481182422974478) (lf 6789068426640514777096) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1657395038999347280) (lf 8560181053094384680996) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 990895282651873420) (lf 105564659515436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1007677) (lf 116561118134336) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 140746616209416) (lf 778333) (lf 778333)) (node (lf 141304224719037) (lf 140749837434936) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740061028098481635332) (lf 3522845) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168335497) (lf 94568200896536) (lf 101716168335497) (lf 101716168335497)) (node (lf 17248559293) (lf 1130533258909286422) (lf 17248559293) (lf 17248559293)) (node (lf 1892581) (lf 101165002326036) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 3424597) (lf 12013707411) (lf 12013707411)) (node (lf 96218744414351) (lf 123155772080156) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 1130534361507938372) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 936849882931986464) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 112160387203096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 9298077839840896450600) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034097864) (lf 1071931485487104008) (lf 15034097864) (lf 15034097864)) (node (lf 139104664576213) (lf 9076626837863919976486) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 53328528793629) (lf 100067638165556) (lf 53328528793629) (lf 53328528793629)) (node (lf 1466539) (lf 138553498501216) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 8560117989505461846028) (lf 1826971) (lf 1826971)) (node (lf 141304358953151) (lf 9445669822222513602628) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 155653) (lf 9445881521099734106334) (lf 135253084520516) (lf 155653)) (node (lf 53328528777241) (lf 138550545711156) (lf 53328528777241) (lf 53328528777241)) (node (lf 2056347) (lf 738675560167014408) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 8707800028486463782924) (lf 1663131) (lf 1663131))) (node (node (lf 9740205152083657170948) (lf 3490079) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 101716168319113) (lf 9297942723055982067736) (lf 101716168319113) (lf 101716168319113)) (node (lf 55531042086981) (lf 91269867290656) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 107762072190996) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745468585) (lf 7084306415907579953182) (lf 11745468585) (lf 11745468585)) (node (lf 13758980235) (lf 1044943975603830854) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1153022668266995744) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551422750854) (lf 138548666662936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 138549740404776) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309199059) (lf 8560027915313891016712) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 7674737338654227218470) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1409392645) (lf 141304359002337) (lf 140750776959046) (lf 1409392645)) (node (lf 1026919682631073957) (lf 116561923440716) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16980123837) (lf 1130484879725854732) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 936826793187606542) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476770955) (lf 3391789) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 7896125281440327368728) (lf 11745452171) (lf 11745452171)) (node (lf 1026932878649892996) (lf 1130504672546062372) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241445) (lf 1071939182068498454) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525670547) (lf 3195235) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 7896026205547059920926) (lf 1482805) (lf 1482805)) (node (lf 130306155323595) (lf 15570526312) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 15570108448) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462601) (lf 92369580261406) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558553) (lf 117659287601196) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 8560117987306438590472) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421687) (lf 9076870032243798425638) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 9445804936808404729936) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 7895909108658213191704) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 1130512367651176462) (lf 4228243487) (lf 4228243487)) (node (lf 778271) (lf 9445624756539425865742) (lf 778271) (lf 778271))) (node (node (lf 95118293049477) (lf 3359035) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 9371657643955939688476) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 11141341222) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 9076680872263355498518) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957683957892) (lf 3277175) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322573461) (lf 123155906297886) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854107422429315212) (lf 1130538761970434152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017663150) (lf 8707610890496253411364) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1286173) (lf 100066832859176) (lf 1286173) (lf 1286173)) (node (lf 101716973658265) (lf 7527136373262611120182) (lf 101716973658265) (lf 101716973658265)) (node (lf 118211661586583) (lf 114358336749576) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 8560226100085774745656) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134610055) (lf 3244303) (lf 140753998184566) (lf 10134610055)) (node (lf 57728185999399) (lf 7379454317788934766616) (lf 57728185999399) (lf 57728185999399)) (node (lf 11806208975238779568160) (lf 1098959680723705876) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 12987084341976450596896) (lf 6789077440436839301140) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 96217938911367) (lf 3227975) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328850567594852366) (lf 105563585773596) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147913) (lf 1130533261190987832) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 9445795897723312766998) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118208171548823) (lf 3473791) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508519) (lf 9297978760649094119464) (lf 65424767508519) (lf 65424767508519)) (node (lf 663629) (lf 7305586267904576503816) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 130852890460196) (lf 16443662515) (lf 16443662515))) (node (node (lf 86441664369572614550798358) (lf 139649520484396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 417835) (lf 139650862661696) (lf 417835) (lf 417835)) (node (lf 778315) (lf 9076870015751124008968) (lf 778315) (lf 778315)) (node (lf 9445872513900345000124) (lf 9076870042139403075640) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 9445831951809099235396) (lf 1106053)) (node (lf 29140078370853) (lf 1490998) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575917) (lf 828747552714588168) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 129751768203276) (lf 6510321741) (lf 6510321741))) (node (node (lf 92919001325701) (lf 3227941) (lf 92919001325701) (lf 92919001325701)) (node (lf 15637881001) (lf 98966247473176) (lf 15637881001) (lf 15637881001)) (node (lf 11953940565911115702276) (lf 138001997414432) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852597349) (lf 114359142055956) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190542357) (lf 3473755) (lf 46731190542357) (lf 46731190542357)) (node (lf 11678351528) (lf 9297915704756752678942) (lf 11678351528) (lf 11678351528)) (node (lf 59928551710789) (lf 1130534361642156102) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315497005) (lf 13288128544) (lf 7315497005) (lf 7315497005))) (node (node (lf 31337759301653) (lf 94568469331996) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 98967589650476) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 6789149491433807593480) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513849524) (lf 114360350015526) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630683653) (lf 141304291885280) (lf 9445804931310846591046) (lf 4630683653)) (node (lf 30239724216359) (lf 139651667968076) (lf 30239724216359) (lf 30239724216359)) (node (lf 12684992669) (lf 10403020812) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 1152999578522615822) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624500363) (lf 3359023) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 7896161310237346398232) (lf 1417261) (lf 1417261)) (node (lf 5839069255) (lf 16845668388) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 6789149499130388987926) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525703317) (lf 3260777) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638464533) (lf 7379562407478526738462) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886871693) (lf 15973179502) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 16509747232) (lf 1957999) (lf 1957999))) (node (node (lf 101165338640532) (lf 100066161770526) (lf 101165338640532) (lf 101165338640532)) (node (lf 31339638497305) (lf 9372080991117006307372) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098995421161226388) (lf 9445561702846107680776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310192311) (lf 8560172056890246201400) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 130857453863016) (lf 2617319431)) (node (lf 127005338427527) (lf 6198817661073102192664) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575599) (lf 16845488142) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 9445669792535699652622) (lf 15101321375) (lf 15101321375))) (node (node (lf 774704907278172292) (lf 3375425) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11611185293) (lf 92369446043676) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453641) (lf 1130533259983028262) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 114359276273686) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702591025301) (lf 7379472340983537303592) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436399631) (lf 1153059509154873452) (lf 5436399631) (lf 5436399631)) (node (lf 8657952873) (lf 8560118002699601379364) (lf 8657952873) (lf 8657952873))) (node (node (lf 85837127663781805736280076) (lf 116559507521576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 864792845495992472) (lf 116560447045686) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116066455) (lf 9076734907762302648328) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889558125) (lf 9076734934150581715000) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355901063) (lf 3408153) (lf 13355901063) (lf 13355901063)) (node (lf 57727112224777) (lf 9371702677753190219800) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806492703664705568800) (lf 1130494776001740822) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564942032) (lf 9932374036) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95668115988618) (lf 3490125) (lf 95668115988618) (lf 95668115988618)) (node (lf 16040452267) (lf 112160655638556) (lf 16040452267) (lf 16040452267)) (node (lf 128107132035209) (lf 1153059505665212472) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 1044925280483049504) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985488019) (lf 86871619387416) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 7527172394363048755240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5436448841) (lf 738665108095631368) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 9003056033251550101540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 855771350710796430) (lf 109962840309806) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548459) (lf 116561923440716) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 9395503116) (lf 1810643) (lf 1810643)) (node (lf 70927023792239) (lf 9002902928456405270596) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1204359) (lf 70927023841345) (lf 9002947965552190685254) (lf 1204359)) (node (lf 10773348927599370608644) (lf 112163071557696) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4094074909) (lf 10402988040) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 9003074034455920082956) (lf 8389369941) (lf 8389369941))) (node (node (lf 900803497552822404) (lf 3162407) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 127553751547936) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 134150351650836) (lf 7315693637) (lf 7315693637))) (node (node (lf 83417800140907063963435012) (lf 3375457) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 16846028880) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 1098987168514752544) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143619751945) (lf 105563585773596) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 7822284272944942678060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879364) (lf 8560036922513145774088) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 9445669805729839185958) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 141304291655872) (lf 130855843250256) (lf 11074084997)) (node (lf 10846928735012546469894) (lf 1753174) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1564735) (lf 1130537656284774412) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 7674674275065304383502) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957888517) (lf 3522863) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068316684945203691532) (lf 138548666662936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127007083520135) (lf 1071946881670430756) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892455) (lf 7674674279463350894614) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626117) (lf 3375473) (lf 99516339626117) (lf 99516339626117)) (node (lf 93089501971846011145191444) (lf 105563719991326) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306155323533) (lf 16510050422) (lf 130306155323533) (lf 130306155323533)) (node (lf 909359) (lf 1153049056546455584) (lf 909359) (lf 909359))) (node (node (lf 237595) (lf 116558836432926) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 139649654702126) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003847) (lf 9002893888271801679880) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050111280234678) (lf 7674737348549831868472) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 130857722298476) (lf 4764852231)) (node (lf 1035923583082487942) (lf 7895918115857467949080) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12819292319) (lf 1130534357884059662) (lf 12819292319) (lf 12819292319)) (node (lf 1144037465621446814) (lf 135249460641806) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 918828892453707908) (lf 3522881) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218125) (lf 94568469331996) (lf 15906218125) (lf 15906218125)) (node (lf 57729259970569) (lf 1130538757541249062) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 9445669796933746163734) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 7822203205952626606120) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7449665551) (lf 78074452492296) (lf 7449665551) (lf 7449665551)) (node (lf 8657903697) (lf 107763145932836) (lf 8657903697) (lf 8657903697))) (node (node (lf 846763051944411276) (lf 95669054717996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516157) (lf 7822338327135587500096) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 130851011411976) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672121417788) (lf 130854232637496) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 40133852209159) (lf 3440925) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416524455) (lf 7527046284777389129752) (lf 12416524455) (lf 12416524455)) (node (lf 17248559295) (lf 16845553686) (lf 17248559295) (lf 17248559295)) (node (lf 140752589668560) (lf 90169885884436) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 5570224147) (lf 3490127) (lf 5570224147) (lf 5570224147)) (node (lf 12819226767) (lf 9298113862040845713436) (lf 12819226767) (lf 12819226767)) (node (lf 1044945627757707400) (lf 16845930564) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 11140382752) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532423) (lf 98966247473176) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 9371846801737359360040) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159329734856) (lf 9127067656) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329300533) (lf 8560118003799113007142) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8191210140077751713934) (lf 1425454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564843) (lf 138552693194836) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 7231952416195958210572) (lf 1827027) (lf 1827027)) (node (lf 115457101795695841518534718) (lf 8707800059272789360708) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 872488965) (lf 8658067553) (lf 129755660517446) (lf 872488965)) (node (lf 125906229469349) (lf 139650862661696) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107741) (lf 1130533257969762312) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 7674521152677973508110) (lf 8389369885) (lf 8389369885))) (node (node (lf 1138699) (lf 3309863) (lf 1138699) (lf 1138699)) (node (lf 10994736874783114616842) (lf 105563317338136) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 125907840311429) (lf 140754333728800) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 9076843000750429503508) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321931657363) (lf 3490145) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308936883) (lf 9297933719155262193694) (lf 16308936883) (lf 16308936883)) (node (lf 100344827885064449117683724) (lf 1071971070926241872) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 1062963868517138464) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330428900450345598996) (lf 123155772080156) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953558581) (lf 112161729380396) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 7231952413996934955016) (lf 117112149942421) (lf 117112149942421)) (node (lf 65427854778423) (lf 140748629475366) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 13221601413) (lf 3195139) (lf 8707908152260916215888) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 139654889193596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8523358271) (lf 747682759824424974) (lf 8523358271) (lf 8523358271)) (node (lf 778327) (lf 107761669537806) (lf 778327) (lf 778327))) (node (node (lf 81000834017453136196747268) (lf 3424567) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068532865973856010252) (lf 7084261378811794538524) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 126457260597382) (lf 891803996086911014) (lf 126457260597382) (lf 126457260597382)) (node (lf 7449927751) (lf 9076626829067826954262) (lf 7449927751) (lf 7449927751))) (node (node (lf 6641530511650192507012) (lf 3277173) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 9298077834343338311710) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 1130533264412213352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 7231871364596804927524) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286299) (lf 139648580960286) (lf 1286299) (lf 1286299)) (node (lf 106115288719513) (lf 105565196386356) (lf 106115288719513) (lf 106115288719513)) (node (lf 12618104422856248672278) (lf 8560181037701221892104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 8781541992974418231352) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 135255903092846) (lf 9597689991)) (node (lf 31338833174565) (lf 6346436649659320827928) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325151) (lf 10403086356) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450695248) (lf 9445795893325266255886) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 3154239495) (lf 3227973) (lf 3154239495) (lf 3154239495)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 1130517868027969592) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 135249997512726) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834835) (lf 3359103) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 7084369471799921393704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12322920488879407054862) (lf 81372987424776) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7986913395) (lf 9445624768634053771300) (lf 7986913395) (lf 7986913395))) (node (node (lf 8117414155484147122316) (lf 112161729380396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516147) (lf 117660629778496) (lf 516147) (lf 516147)) (node (lf 761939) (lf 8707908112678497615880) (lf 761939) (lf 761939)) (node (lf 141304224653501) (lf 8707908139066776682552) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740205143286557491204) (lf 3359007) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128105521160359) (lf 9297933715856727310360) (lf 128105521160359) (lf 128105521160359)) (node (lf 17248559289) (lf 1071941933532561430) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 8560117993903508357140) (lf 1925349) (lf 1925349))) (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (node (lf 131403384971431) (lf 138548935098396) (lf 131403384971431) (lf 131403384971431)) (node (lf 630859) (lf 1130537660042870852) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 12348489760) (lf 16040943819) (lf 16040943819))) (node (node (lf 7895918115861830975622) (lf 116558433779736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505339063) (lf 9371864816135868874792) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159329734856) (lf 6125057697579801018376) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576181) (lf 7305793449980110340134) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 35736342749209) (lf 105565196386356) (lf 35736342749209) (lf 35736342749209)) (node (lf 1466523) (lf 139653010145376) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 8707691942095406694412) (lf 1728715) (lf 1728715)) (node (lf 141304358887647) (lf 127556503011396) (lf 141304358887647) (lf 141304358887647)))))) (node (node (node (node (node (lf 155655) (lf 9445881521099734106302) (lf 140750642741316) (lf 155655)) (node (lf 53330676293661) (lf 139650057355316) (lf 53330676293661) (lf 53330676293661)) (node (lf 9224227824150015983770) (lf 1130493675550572552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 8781587004781436207116) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001325703) (lf 3522847) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 9371729699350954491928) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734412128261) (lf 137999849668640) (lf 46734412128261) (lf 46734412128261)) (node (lf 133056612319460) (lf 9076680871163843870740) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 12953444525) (lf 7527028273677414498334) (lf 12953444525) (lf 12953444525)) (node (lf 15772246155) (lf 1130531063107223622) (lf 15772246155) (lf 15772246155)) (node (lf 8389501035) (lf 13153894432) (lf 8389501035) (lf 8389501035))) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (node (lf 135801968418983) (lf 139649252048936) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 8707601867903835865096) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 108862791794726) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483134469) (lf 141304359002305) (lf 8707908146763358076998) (lf 2483134469)) (node (lf 1026915284316102788) (lf 123158993305676) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12685058221) (lf 1130494775330652172) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 9529720846) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3440941) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 112160387203096) (lf 15772016811) (lf 15772016811)) (node (lf 1026937276696404100) (lf 891802896575283236) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443613413) (lf 1153003976569126934) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136283283) (lf 3309923) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579237) (lf 100066161770526) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724082829) (lf 16846225512) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930401964) (lf 15838576672) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101715094446217) (lf 94568603549726) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772715033) (lf 123156845821996) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269653364932) (lf 8707691939896383438856) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805995245751) (lf 7305793459875714990136) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1105927) (lf 3350935) (lf 9445831958406169002064) (lf 1105927)) (node (lf 127005875314855) (lf 85772107743256) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341871) (lf 936833944174329870) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 114358739402766) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093893) (lf 3391803) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125925) (lf 6346436651858344083484) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 16845684774) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 108861718052886) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957885309060) (lf 3342711) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 138549069316126) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898083468) (lf 1153059508886437992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017630382) (lf 9002758795676143108132) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 18143888187405) (lf 105564391079976) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288604825) (lf 105565330604086) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804116164759) (lf 8560226073697495678984) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 8707800052675719594040) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208351879) (lf 3391763) (lf 9076870068527682142312) (lf 11208351879)) (node (lf 57727112241161) (lf 7527028270378879615000) (lf 57727112241161) (lf 57727112241161)) (node (lf 11806492703664705601592) (lf 1098959681194197012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976316379168) (lf 82473304375316) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 783713206178758790) (lf 3457353) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142328850567594819598) (lf 9298023790048298139676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107132035269) (lf 1071957876786708536) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 747687700647411744) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615582834823) (lf 3506559) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508503) (lf 7379562412976084877352) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223433) (lf 82472499068936) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 135250937036836) (lf 16577880275) (lf 16577880275))) (node (node (lf 86441664369572614550798350) (lf 98967723868206) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 94905178124558540946620442) (lf 123158724870216) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 9445804897225986129928) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 7674737355146901635140) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 114362497499206) (lf 1138821)) (node (lf 10773348927599370633253) (lf 138550679928886) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 4362575901) (lf 1130511267736879112) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 135249326424076) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187370117) (lf 3260709) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637749897) (lf 9371756720948718764056) (lf 15637749897) (lf 15637749897)) (node (lf 117111747322053) (lf 114359611818016) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 8560226080294565445652) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801155093) (lf 3490139) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886327468) (lf 9371702681051725103134) (lf 12886327468) (lf 12886327468)) (node (lf 42336231399437) (lf 1130537660177088582) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 1044943972181000224) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 18143619768329) (lf 95667980976156) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 9297969755648862617644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1089988771796639890) (lf 7305658325498614562824) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1103514964915290292) (lf 8560226090190170095654) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630814725) (lf 141304291885248) (lf 9445831952908610863174) (lf 4630814725)) (node (lf 25841275035655) (lf 1736788) (lf 25841275035655) (lf 25841275035655)) (node (lf 16980091053) (lf 16845471756) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 90169483231246) (lf 14832738461) (lf 14832738461))) (node (node (lf 7453250302387237781643) (lf 3408175) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 9298122867041077215256) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504451858438) (lf 1044925283906158628) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16443547813) (lf 7305658333195195957270) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190661) (lf 3309929) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 7527136360068471586846) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510062301381) (lf 16846274670) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 17180917792) (lf 7449927727) (lf 7449927727))) (node (node (lf 828746454143238280) (lf 105563719991326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953443865) (lf 98967723868206) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 7674728314962298044424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805189939383) (lf 8707746009480191049784) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 134155988795496) (lf 4764803079)) (node (lf 127005875298439) (lf 6346391613663047041048) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575583) (lf 1044920335231418382) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 127552879132686) (lf 17114587351) (lf 17114587351))) (node (node (lf 918820095354028164) (lf 3408193) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 15906218149) (lf 9297915703657241051164) (lf 15906218149) (lf 15906218149)) (node (lf 57729259986953) (lf 1071947981182058534) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 8560226081394077073430) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830433718291) (lf 3375485) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996881045) (lf 7822194198753371848744) (lf 103915996881045) (lf 103915996881045)) (node (lf 7449747471) (lf 1130537662861443182) (lf 7449747471) (lf 7449747471)) (node (lf 7449944145) (lf 8707691955289546227748) (lf 7449944145) (lf 7449944145))) (node (node (lf 85837127663780156267462668) (lf 1376296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 833265998702641304) (lf 117659958689846) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1108007568553951430) (lf 9445669789237164769288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419804) (lf 9445669815625443835960) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 6420241640352802766872) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806492703664571351072) (lf 891797948437413910) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 123709958095056) (lf 1062930883167911956) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95668115988614) (lf 3359055) (lf 95668115988614) (lf 95668115988614)) (node (lf 12819226791) (lf 9298077833243826683932) (lf 12819226791) (lf 12819226791)) (node (lf 1044949476249747652) (lf 1130512371275055172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108541313192) (lf 1153011673150554144) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 118208171532435) (lf 92369177608216) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 7822320299542938452008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223437) (lf 747672307484590088) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 7305739406784581795878) (lf 2007157) (lf 2007157))) (node (node (lf 999886538786652302) (lf 112161863598126) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548443) (lf 9298113888429124780108) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 1062926485121400844) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634747998) (lf 9445624786226239815748) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204363) (lf 8658083937) (lf 9076734941847163109446) (lf 1204363)) (node (lf 99517413531813) (lf 116561118134336) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107765) (lf 16845438984) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 9076870017950147264524) (lf 6241820701) (lf 6241820701))) (node (node (lf 900812293645844612) (lf 3211559) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154485291) (lf 9297978751853001097240) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 138004279394336) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 135249863294996) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840616371656237074) (lf 3408225) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3691421747) (lf 7822194193255813709854) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 1044949473161969744) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1153030364848504864) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31338296188949) (lf 109961632350236) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651826838) (lf 7896071249239915102252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544200348022960848916) (lf 8707610875103090622472) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826975260759) (lf 127554489745446) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13221568645) (lf 141304157438144) (lf 134154378182736) (lf 13221568645)) (node (lf 10847144912193109426215) (lf 1835104) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4362592311) (lf 698140415144149006) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 101164599672846) (lf 794719) (lf 794719))) (node (node (lf 42334217805837) (lf 3391797) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865973856059428) (lf 139648178307096) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 127008023044231) (lf 828753601303609382) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 101165136543766) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108525670533) (lf 3408241) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593337380) (lf 9298023791147809767454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306960629957) (lf 16846340214) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735143) (lf 1153052355081388064) (lf 8523735143) (lf 8523735143))) (node (node (lf 253979) (lf 123155906297886) (lf 253979) (lf 253979)) (node (lf 101717107974313) (lf 7084369478396991160372) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426780905495) (lf 9445615746041636225032) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 108863999754296) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617434119) (lf 3211529) (lf 134156257230956) (lf 2617434119)) (node (lf 1035927981128999046) (lf 86871619387416) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 17114325175) (lf 1130494775867523092) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 140747018862606) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 9297933718055750565916) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 1130511270958104632) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 127553416003606) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447049751) (lf 3473789) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 6715425583125804515368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12322920488879407054918) (lf 8707502788712033533960) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13577380159482921549904) (lf 9445615761434799013924) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 990878240020267148) (lf 98967589650476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499763) (lf 112163071557696) (lf 499763) (lf 499763)) (node (lf 1108007568553853078) (lf 134149546344456) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852565098911132447113276) (lf 134152767569976) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 40133852209157) (lf 3473693) (lf 40133852209157) (lf 40133852209157)) (node (lf 11342766217) (lf 7822194189957278826520) (lf 11342766217) (lf 11342766217)) (node (lf 12953559225) (lf 1044920335768289302) (lf 12953559225) (lf 12953559225)) (node (lf 140752589652176) (lf 91269397528596) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 82814444134824463330082835) (lf 3539279) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040583343) (lf 9371900838335818137628) (lf 16040583343) (lf 16040583343)) (node (lf 1044949476249747592) (lf 1130531062973005892) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 1044926379994693664) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782210711) (lf 100065759117336) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 7822338313941447966760) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027423944) (lf 1044909887320227848) (lf 14027423944) (lf 14027423944)) (node (lf 68727329169461) (lf 8707691956389057855526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18144022470681) (lf 138550143057966) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564827) (lf 139652204838996) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 7674674273965792755724) (lf 1827019) (lf 1827019)) (node (lf 141304358953199) (lf 9002947964452679057476) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1409359877) (lf 8658067521) (lf 130855172161606) (lf 1409359877)) (node (lf 99517413499013) (lf 112163608428616) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 1130537656016338952) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 82472901722126) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3326247) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 9298023787849274884120) (lf 11745468587) (lf 11745468587)) (node (lf 125908377182341) (lf 747687708499165220) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906709733) (lf 9445840932620074926100) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947084) (lf 1130534362313244752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 1071971067906097184) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330428900450345582600) (lf 1277980) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772813353) (lf 116559775957036) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470319253) (lf 7305739390291907379208) (lf 134704470319253) (lf 134704470319253)) (node (lf 13798700558169410289718) (lf 8707908129171172032550) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 9445777915210640457808) (lf 11074183301)) (node (lf 100617059377319) (lf 5829873772398985314328) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309039) (lf 1130494775464869902) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 9445615749340171108366) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049483) (lf 3178809) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234469) (lf 7822131141761518780444) (lf 11611234469) (lf 11611234469)) (node (lf 1035945575462789254) (lf 1130512369261789222) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927719) (lf 9445561710542689075222) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822122132367603810436) (lf 3309941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025331) (lf 116558836432926) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117504253868195217548) (lf 1071984265065775208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663206) (lf 7305658340891777351716) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1302683) (lf 94569274638376) (lf 1302683) (lf 1302683)) (node (lf 101717107875993) (lf 9298023803242437673012) (lf 101717107875993) (lf 101717107875993)) (node (lf 12618104422856248573974) (lf 8707754990291166740488) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1024123) (lf 9076689898154307928120) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134560903) (lf 3260685) (lf 140753461313646) (lf 10134560903)) (node (lf 22542605918217) (lf 6641584554839210524696) (lf 22542605918217) (lf 22542605918217)) (node (lf 9371810785588483047582) (lf 16845537300) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600452128) (lf 9003083042754686468110) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 3154370575) (lf 3293509) (lf 3154370575) (lf 3154370575)) (node (lf 61026049777679) (lf 100066027552796) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 12349300792) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 140747555733526) (lf 7047028777) (lf 7047028777))) (node (node (lf 118207768879251) (lf 3383707) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 7379517376979811090472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12322920488879407022094) (lf 8707529810309797806088) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7852679251) (lf 114360215797796) (lf 7852679251) (lf 7852679251))) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 516139) (lf 9371909865326282195008) (lf 516139) (lf 516139)) (node (lf 761931) (lf 9003056017858387312648) (lf 761931) (lf 761931)) (node (lf 139104664527037) (lf 8781695115361749106744) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740205152082650513412) (lf 3408159) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416524453) (lf 9371720692151699734552) (lf 12416524453) (lf 12416524453)) (node (lf 1153027620231151800) (lf 1130534358420930582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 8707691946493453205524) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3408215) (lf 12013723795) (lf 12013723795)) (node (lf 131403384971407) (lf 139648446742556) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 1130538759554515012) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1044936275599491104) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551489900690) (lf 117657945423896) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 116559507521576) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 6789140484234552836104) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 7674728331454972461094) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 53328528793625) (lf 112162266251316) (lf 53328528793625) (lf 53328528793625)) (node (lf 2056371) (lf 139654889193596) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 107761535320076) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 129755526299716) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 155659) (lf 9445881521099733975230) (lf 8707908145663846449220) (lf 155659)) (node (lf 53330676293657) (lf 105565330604086) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548349) (lf 747682759421771784) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9445669791436188024844) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3178789) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 6715425574329711493144) (lf 128104447385737) (lf 128104447385737)) (node (lf 11953940561512800755716) (lf 101165472088096) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 108861583835156) (lf 1876069) (lf 1876069))) (node (node (lf 29139004465171) (lf 3391835) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953444521) (lf 7822176178857304195102) (lf 12953444521) (lf 12953444521)) (node (lf 128656552321162) (lf 1130533262130511942) (lf 128656552321162) (lf 128656552321162)) (node (lf 8389501005) (lf 1153029265336860704) (lf 8389501005) (lf 8389501005))) (node (node (lf 18143619768341) (lf 86871887822876) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968418967) (lf 9371729710346070769708) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 9002749773083725561864) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980628) (lf 8560181054193896308774) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630618117) (lf 141304358772929) (lf 9003056051943247773766) (lf 4630618117)) (node (lf 1026919682362613892) (lf 1671244) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12685058205) (lf 1130511268005314572) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 1071934784021987342) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476787339) (lf 3457325) (lf 11476787339) (lf 11476787339)) (node (lf 15771984011) (lf 9298077831044803428376) (lf 15771984011) (lf 15771984011)) (node (lf 1026937276964839556) (lf 1130512369127571492) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676933) (lf 6789140491931134230550) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321931657349) (lf 3178857) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864371) (lf 9297978755151535980574) (lf 64325255864371) (lf 64325255864371)) (node (lf 130305886871749) (lf 15838961772) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 15972810784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 828746454143238280) (lf 95668115193886) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542185) (lf 138550008840236) (lf 35737953542185) (lf 35737953542185)) (node (lf 990909030104334484) (lf 8781478916191355863048) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323415) (lf 7674728341350577111096) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 9445840965605423759440) (lf 1006706695)) (node (lf 100617059360903) (lf 9297861658262689251352) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 1130517865209397262) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 8781587005880947834894) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552835717) (lf 3522875) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 6715371533333206204444) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 1044926383417786406) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 8560181045397803286550) (lf 16577798375) (lf 16577798375))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 139648580960286) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436432455) (lf 1130534364192292972) (lf 5436432455) (lf 5436432455)) (node (lf 7449976937) (lf 7305739405685070168100) (lf 7449976937) (lf 7449976937))) (node (node (lf 85837127537679366701088780) (lf 109962437656616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7084382990303170461848) (lf 9298023804341949300790) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804653068487) (lf 8707800026287440527368) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 8781587028970692018232) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 9445831971600308535400) (lf 13355835527)) (node (lf 31338833158153) (lf 7822176175558769311768) (lf 31338833158153) (lf 31338833158153)) (node (lf 96718788228421268288241696) (lf 1130538756333289492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345490641) (lf 828743699054985236) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 86871016292486) (lf 3391821) (lf 86871016292486) (lf 86871016292486)) (node (lf 11745452199) (lf 109961632350236) (lf 11745452199) (lf 11745452199)) (node (lf 114912455598217) (lf 1130534360702631992) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542568) (lf 828752495148040224) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 118207768879239) (lf 3539327) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633159703) (lf 7527136365566029725736) (lf 65424633159703) (lf 65424633159703)) (node (lf 663625) (lf 8781325793804024987656) (lf 663625) (lf 663625)) (node (lf 16577880243) (lf 140748495257636) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572064459407374) (lf 100067235512366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 138551887888456) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 9445831918823750402056) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 108864805060676) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204357) (lf 8658083965) (lf 8560226107782356140102) (lf 1204357)) (node (lf 10773348923201055662084) (lf 139650191573046) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8389140541) (lf 1130512367248523272) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 140746884644876) (lf 6510321693) (lf 6510321693))) (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160329) (lf 7084369463003828371480) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907840344261) (lf 1269792) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 127553281785876) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004465157) (lf 3539291) (lf 29139004465157) (lf 29139004465157)) (node (lf 12886327464) (lf 6641602572536254922782) (lf 12886327464) (lf 12886327464)) (node (lf 59928820162629) (lf 1130538759688732742) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824868412175078228012) (lf 1062958370958917664) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 31338296188951) (lf 98966515908636) (lf 31338296188951) (lf 31338296188951)) (node (lf 9076653869361651925158) (lf 7084369473998944649260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 7674593206973476683784) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 9002947947960004640806) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 9463472261) (lf 1157564759124213952) (lf 127557308317776) (lf 9463472261)) (node (lf 56628003282983) (lf 138552693194836) (lf 56628003282983) (lf 56628003282983)) (node (lf 16980091037) (lf 1130531059214909452) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 8781388847497343172622) (lf 16980353181) (lf 16980353181))) (node (node (lf 1155085) (lf 3457327) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 9371909843336049639448) (lf 59926403964941) (lf 59926403964941)) (node (lf 127008023060679) (lf 1130531060825522212) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 7674593214670058078230) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235077) (lf 3244397) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864341) (lf 7822284265248361283614) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306155323589) (lf 16375832692) (lf 130306155323589) (lf 130306155323589)) (node (lf 1040495) (lf 1062977062656868384) (lf 1040495) (lf 1040495))) (node (node (lf 101165338640520) (lf 109961766567966) (lf 101165338640520) (lf 101165338640520)) (node (lf 11511025036863824265240) (lf 100067235512366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1098999269653250196) (lf 107761266884616) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1144050111280365782) (lf 9076680890955053170744) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 135255500439656) (lf 1543626759)) (node (lf 819750800968704134) (lf 7084261376612771282968) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 17114341567) (lf 1130531059349127182) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 129751902421006) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828891447050372) (lf 3473729) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12684992653) (lf 6715389547731715719196) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874309) (lf 1130534359494672422) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 8781587010278994346006) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 94569274638376) (lf 134702859460757) (lf 134702859460757)) (node (lf 7449698375) (lf 1108016360619688046) (lf 7449698375) (lf 7449698375)) (node (lf 8657936489) (lf 8781478931584518651940) (lf 8657936489) (lf 8657936489))) (node (node (lf 103914386137229) (lf 138549740404776) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495894168) (lf 138550679928886) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 999917328870719638) (lf 127552476479496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658419772) (lf 127555697705016) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766245) (lf 6641602569237720039448) (lf 11342766245) (lf 11342766245)) (node (lf 12953575609) (lf 1130512368188047382) (lf 12953575609) (lf 12953575609)) (node (lf 140752589668572) (lf 1098959680723746836) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 783713206178758790) (lf 3408207) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11745419407) (lf 9371864809538799108124) (lf 11745419407) (lf 11745419407)) (node (lf 936859236700815496) (lf 1130517868833275972) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108407095464) (lf 828753594659684384) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 118209782145171) (lf 94568200896536) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 109962437656616) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510223433) (lf 828737101985218568) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415253) (lf 7674674288259443916838) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 999903581552459926) (lf 116559910174766) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056381) (lf 138552156323916) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 90169349013516) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186634616894) (lf 114362363281476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 80273610948740) (lf 8658083905) (lf 9445669823322025230406) (lf 80273610948740)) (node (lf 95119098552453) (lf 123158187999296) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094009373) (lf 1044920334828765192) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 8781316789903305113614) (lf 8389369933) (lf 8389369933))) (node (node (lf 900812294652502150) (lf 3227943) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3154468875) (lf 7527136356769936703512) (lf 3154468875) (lf 3154468875)) (node (lf 125908377247941) (lf 130852286480416) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 140747421515796) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840614172431630340) (lf 3440993) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 7895981169550786134046) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947140) (lf 1130531063778312272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 13959299104) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759285257) (lf 112160655638556) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 105564659515436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879316) (lf 9002758780282980319240) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826975260727) (lf 129753513033766) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 135253889826896) (lf 10000375941)) (node (lf 10847144907794660253702) (lf 2064508) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4362592303) (lf 85221680873486) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 8560117990604973473806) (lf 8523620447) (lf 8523620447))) (node (node (lf 9887652997285959254020) (lf 3424565) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11068532857727317475340) (lf 9372080980121890029592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 126458200129735) (lf 1130504672680280102) (lf 126458200129735) (lf 126458200129735)) (node (lf 7047274567) (lf 8560117995003019984918) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 109961766567966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121509793800333) (lf 17181139072) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 1153055653616320544) (lf 8523735087) (lf 8523735087))) (node (node (lf 221203) (lf 1294366) (lf 221203) (lf 221203)) (node (lf 101717107974297) (lf 100067638165556) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104422856248672326) (lf 7674737322161552801800) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1144050110474928310) (lf 8560181064089500958776) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4764917767) (lf 3293449) (lf 135255768875116) (lf 4764917767)) (node (lf 1035927981531652230) (lf 9297870665461944008728) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12819226783) (lf 1130512368053829652) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313297) (lf 8707908115977032499214) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 25840603750411) (lf 3178821) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739076749) (lf 95667980976156) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532530700077006856) (lf 1130512370469748792) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15503777959) (lf 129752439291926) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546404981246148614) (lf 3506557) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 7084360464600666636328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12322848423588385046542) (lf 9445372551661757775880) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1657395038999380048) (lf 108862657576996) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 990895282651873428) (lf 100067101294636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499755) (lf 9298077853035035983936) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 135249057988616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 135252279214136) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 40134926082057) (lf 3490077) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749927) (lf 7895981166252251250712) (lf 15637749927) (lf 15637749927)) (node (lf 141300197728441) (lf 1130531059885998102) (lf 141300197728441) (lf 141300197728441)) (node (lf 1594336947366314084) (lf 8560036929110215540756) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 10134659219) (lf 3391829) (lf 10134659219) (lf 10134659219)) (node (lf 16040452239) (lf 117658213859356) (lf 16040452239) (lf 16040452239)) (node (lf 1044949476249731208) (lf 1130533261996294212) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 1153012772662198304) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145159) (lf 105563317338136) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669491) (lf 112161460944936) (lf 135802102669491) (lf 135802102669491)) (node (lf 15034097868) (lf 1062924286098145288) (lf 15034097868) (lf 15034097868)) (node (lf 13724904574675183108148) (lf 8781478932684030279718) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 35736342749213) (lf 139649654702126) (lf 35736342749213) (lf 35736342749213)) (node (lf 2056383) (lf 9372081013107238862932) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 101164465455116) (lf 2056415) (lf 2056415)) (node (lf 141304358953183) (lf 9076734940747651481668) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 2483101701) (lf 70926889394241) (lf 134153707094086) (lf 2483101701)) (node (lf 125906229502117) (lf 1638472) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559213) (lf 1130538755527983112) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 8781325797102559870990) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885787659) (lf 3162411) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 7822320290746845429784) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276964864197) (lf 1130494776941264932) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443580645) (lf 828744798566613014) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108257235091) (lf 3539297) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308953267) (lf 9371729702649489375262) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114897932) (lf 1130537660848177232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598604) (lf 1098992666072973344) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84122774184073) (lf 138548935098396) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 9298113870836938735660) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206597) (lf 7674674271766769500168) (lf 134705007206597) (lf 134705007206597)) (node (lf 113039213249465437307715638) (lf 8781695105466144456742) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 13221666949) (lf 3260675) (lf 9003074071839315427408) (lf 13221666949)) (node (lf 96218610196615) (lf 7084252369413516525592) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309023) (lf 1130511268139532302) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 108861181181966) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093899) (lf 3211577) (lf 112710479093899) (lf 112710479093899)) (node (lf 11611234445) (lf 86871887822876) (lf 11611234445) (lf 11611234445)) (node (lf 126458200121478) (lf 936839992360697894) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986798663) (lf 107762206408726) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957885309074) (lf 3162487) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 9298113863140357341214) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 1130534363923857512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 91270471270436) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269907) (lf 95668786282536) (lf 1269907) (lf 1269907)) (node (lf 106115288703145) (lf 138550545711156) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038389123694614) (lf 9002902895471056437256) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 9445624779629170049080) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208302727) (lf 3293453) (lf 135256305746036) (lf 11208302727)) (node (lf 57727112241189) (lf 6715371531134182948888) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581121) (lf 1130531059751780372) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695200) (lf 9076870019049658892302) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 9961448981879698046982) (lf 3342661) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567594852390) (lf 7527136358968959959068) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035271) (lf 16845832248) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 8707908120375079010326) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87421443301511) (lf 3408255) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 7527091329569755938856) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 6124994647185017716744) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 127554355527716) (lf 16577896691) (lf 16577896691))) (node (node (lf 18144022421519) (lf 1409068) (lf 18144022421519) (lf 18144022421519)) (node (lf 516123) (lf 123158187999296) (lf 516123) (lf 516123)) (node (lf 1007709) (lf 9445777875628221857800) (lf 1007709) (lf 1007709)) (node (lf 9445872513900345131228) (lf 9445777902016500924472) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79791760605869319544422404) (lf 3440927) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342749833) (lf 7895990173451506008088) (lf 11342749833) (lf 11342749833)) (node (lf 1613893) (lf 1130538756467507222) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9002839851673342902292) (lf 1925351) (lf 1925351))) (node (node (lf 14161207443) (lf 3424599) (lf 14161207443) (lf 14161207443)) (node (lf 131403384938639) (lf 6346436652957855711262) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167996939) (lf 13288824902) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 1062950674377408544) (lf 15772246187) (lf 15772246187))) (node (node (lf 7896026202252887867526) (lf 123155503644696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 9298113868637915480104) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 7305649318299359805448) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 107763280150566) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 53330676293663) (lf 116560312827956) (lf 53330676293663) (lf 53330676293663)) (node (lf 1400987) (lf 2056219) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 108861046964236) (lf 1728667) (lf 1728667)) (node (lf 140204310388959) (lf 130855037943876) (lf 140204310388959) (lf 140204310388959)))))))
set_option maxRecDepth 524288 in
private def p38824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480636687f50f6147fe314846ca3fb141c30251fb8f621ebc1c585cea3f30e042e741d9837607628fbc64b0cd947d605080cca3e7160c3b551f18142039a8f7c33b027547b63fa873ca3d70a7c00b51e992d625a40fc897ea3cf029428351e586c608e28e9c30523a5478e02c84ac92772234498893aa3c30c5c20251df8da21a128eec74510a522264448855929621528edc745124d4766009801501cd23e64a388f8a12b1ef484a51d7806a12928eac6850f8a1d9430251d3860647464c489c5239f07dc4d151cd8d8a1b9a8e5d0ff0425472621b8464a38f245432f51c5881a119a8e1c60d0f9947064a488e08f9f1ef43e751bf80ba024a8dec1c51311398e0c9818d0332398a8ddc96b03ee25da3e6c7bd0f9925f64be897502aa25aa8dcc7bd082a1f3a8dbc6c50dc91d863e28760a36b0cf420251b390b6222a8d8c2c108091d863b08604a35f0cac3478029042146b602a8361046e22f61d78893129222f28d5c7830fc546a607b813ca34f13ec3058518a34b058c32781f281a7194422d880881a3034400680d2a167114c8595195a32a197a8d1c625091a14f28d0c7c30c9a1eac403519f836a10fc0a781e2a33b06d422180dd03c9456e21b915aa3371dfc3bc8684a333106438687d2a32f19848cac4692327246c48e88d083df06f40f747e58f86113c3248827100e1b3421186210fca463637a81448a3f19248c6451b8a36177428f51918c12196a8c7c6170e0e42528c6c7c3104e462e2278808a31316ec8c3c84910fd461631587e4828b1f043f187e50ebe1a94342413f827e003c0a2409980661ab41a48283044d025e04c800b012d460e01f84a0a3031624009883d8ba2173c36984ba9077002441e883aa2ff1bec283517d814a1494067517780d645da8bdc6610fe245e6844891290db251c43651778b9644828bac459101545ce350849ea2e31154402516f89be1bb28b6c5990b3e18128b5c6cb04ee094a8b4c69f0dcd459e18f8404a2cb18942a0516389be458636484bca2bf0c5c1c7515d807e05028adc40f08d122fe8a388bea2b32524493515785560c328aac40b2107205c841480b8f86202a460c9311181454e0208016a2a31604302514f8d4e14d424f493d8d4e14d42534843908624f28a6cc5318a218128a5d1471251452635780410945451e4a58888a28b1d7c3da4a5d873629728a1c6c90975224607c8404908b211444840ad838202b28a0c2ed05ce1012895c0a901cd21ee895887aa27f212c440513d8d521c8a854c01502f123c685488f0a2771bd439e51398f86095c36886d5101544de36b84baa26b1b5412a513381fa05e2898c0f702f144be2b8866c90ef188c43b512d8856075a476c6350c1e155c33088ed225725744895129826a048c00b5127823e04bc00b51258d061e220ebc62903ad448e31285a6a2431b4c25f511fa20a198288ec6d7097d440e0dd9102a2371b5c12b51198c3e15c429e485b9282216a88bcab5078a2e12880c1bb220144564ae88ec90cf24c4433492f928224ba889c75f0f0d444630f853ca21f1f043f2510d92962362885c6d704a9442648988fb92ba23ea883c8711229212e42588f0914725444515105a1262452481c91d1205212642488fea1ef06ec87b51038c5a440621081d8a1ff2374488888ea1fb18ac2a1507d8c5a41f287dc163035d43de31790f6900b1f0c40250f9837a070407350f7885e076287ac6f50e4143ce4998756a1e322dc4a38952a1df1b1c37250ed8d3e1e2434086e4a1d71e24377c6790f611bb637686790ddd43a634086830e79439e33c867b0e79256e42689569267256c4ae8932a1cb430c38489550eae24de4258936a187105c86150e3a1122532870c7bf0c821cbc3f650df872e43761fc8300a1b703140ec50d981aa0c02841c7bf0e5e420a86bc5030c0943563e0842d0e3a1f9a85bc7bd216d434e02d8095001a039a868c85108cd227e466887192a221c241cc85108c90a6e41c889f0535433e07181f0a19b03fc0f750cb919a22d64a888b4a19315fc2dd50c7818e087416c50c58e120ae2861c61b0e121f4a860c317217f0a742128404926b06cc30d81c890a3424c46648478f7a10643848757126624d4428884711da253c3e985d9210942f6213812908d942ee0ec81d5084e050285cc3bd035d42de30d87d0a16b04c40d850b3837a05840f750b18d3e1b92857c6ab094942b644387459292224a3a1d07f08d503b63a1867f0e8903ae075801101d9234e4b38465109f213c46948b3909e22ca490c839124219da855d0a10fe142a649c8962a14f0ef4852c085214705940d750a192c622be49c88aea13f15c450f509d88b2112c41648ab92ba22aa84dc0f7002d42660de81f0a12f16042d450958eae1f4c49a909392a2253a846c7bf21194246465908f92ba21ea846c643036a1cbc22387f103ca422e4b28883923a220a844c95d12b5421e1f4838ea10b17742ad5083887619043f8908188d241fe4ad895d119541f60dd80c910ef10ac0ec484d909a21da83dc9df016a289a83cc5690c6a19820ebc1bb0256075a83bc6830cfe06f40f7816302c21ed2236c1bb03ad11ae23683d308d541d60d9860f081a08140e45073836a18e421c81e2a0e3023c0d8506f8e661d62332c5010a75198e33285d90cc541b61d1843508d541ae38083ff0c09) (ReplayFast.packedGroup 6 0x23a2472c93911c922de4a388b6907f254441f43e592a20f9207ac95101e9239e4a888e6918b257446248b992ba22e2484c931128520de4a488368cef249433b45e7921e179a483c9090bcd241648585e6918b24142f34865921a179a41fc9070bcd0f9646283e481eb219407a4009907e002241bc837001121064208008a4e31f5c3529270a6771a0c39052c783764b1a99cc6cf096d4a0602c9280a3e71f148f9521f8d2a487a8d2c1bd234946163e09184a33b190c8ce51af84d246ba8c5c7c3231521de0dd8876820706fc081476b8f8a1daa401c7c31005201e3e1880690131f0c404507383fe41ca0e9c1bb03a507560dd81d483b706ec0ed47018f8e1c023f1c7c10fc51f863e087e08fbf1f043ef41ed837a07b20f9c1bd03e507ae0de81ea8fcf1f043f350b7883642da89ac06922694b9636992e4a34311548d040d38f86034a88dc06d2235435631590d4a66f14c4251533587f20fcc1c75333838a2672998c5810b994cbe0ac8016a65b09d404a53098d724c2411c532b80be09d41778252a653137425d532780c212fa992c5b109714c8e03093218d9e12ea8acc6f50e3d224e35b889322b248c298fc3d1263b0c3c85f8310a637017404850c188a24302464c05f04f24a5244ec8c911394c663fa87b2a5e7098c97948e18bd61732449c89311c208e4256835f0b6205fa98bc5030a810dce1b98404a62b09d4048531385120242978c6cd25e14c4606e8a54a61f01740bf800f01214c368f58404a2f718dc8bd48ff8bce23fc2dd530b84c64794984d1db0dbd4c1e048800d01d144d61c59134a60b0dfc981c6d504a11ca6316872891ef254447b5301925a215e488885701014bfe3b0860525fb03fc2c652fb85a60c4297cc06d223949d607d8604929f49d43d745a18b42253a97bc2dd046d4bd634586de897b1b5c25e52f38d724ada953c6f9254d4bc63fa87aea41701a41c5920aa51b1a9494652ef80d612e247fc8ff128e2422976c37d22154bae0528604a5d3019c25f529d8ebe1aac94e52958daa4a528f6c6f523d94b9e37b8604a553171c95452e580d6172c25e52e38b6212da92ac05524a94b8631285a8a5bf018425d48e384c2012c36088e2a5bb1a5c2c88776a5b709841b188bd23c94b6632486709187257446183e4a52f1b2494b52d7845627ca96ac75f0f5d4b4e1468096a5a31a0c3a052cf8d2e164424452cd8f962f9a965c36125014b26018809292471b2427184ba91c747943ad85af8f3a248c44e45ab8b5617ac2d7486390c6238a963c62903a94b1633d8740a5871a7c960c6c70dcd4afe2fd92bd8bea173295dc1df136d4ae60178094a56f0d8411c52b586960f42959c34506761012958c37706f60afa957c76708094ab62d887b282af03c40ab52ab85b603a229bc5370a52181294bc6a1252d4aa62e08604a54f0ba416080a705514a960d083cca54705a40d752a18ec610128d8c7d71059252e1c283890809248e464894491bb252c49186768fbb1c7c39187dd2361210e42188dc927f252449f48558d92136c35086ea80f7215403d529f8f962ff294ec5a306961e3294dc04b23cb1b048f252998dea1c8a041d09d08090206040800101054a5e26d86e4a52b0dfc12a529380421222948c6f50e814a0e365869d25054a3e937871ea51b1d7c3eb8786a5171724302528990e221f246cc2a50809215642a88d8a50f1b041b38238a50b1b2c941c2770dcd4a063618238a4ff09dc12a527d8512025a93dc45b0ca207ba15fc2cf057e101293cc7b30f6a1b3428f52778bea14ea93ac6830e7d49ce34486dea4e31c84937c6830f0d49b63ed84048bab1cbc51c45d38ba617cc2ea526b80da44da934c5810ba1499e3af86ab0d0949960248157000601fa931c6bf0b6a12b2930d231009a24b403f925f9222215a1cac6d300c212f21c9c39307e20e5292ec02f242525063c3831b0f15225e06f889710c72504431525b801e002c0bc5259801605ea92bc261046e477403f525581e2062c1b0823902ae2264434c93110d10d7603384ba86b30d741f48358a4a71874928c6470cd9442e036910aa49f058c32785d0a49b04ac31485a8977b139435086e4971b2e345de841917112e36207840908162e32925c02f0122004406752499df606060cb8e6a82fb0604009817ca48f491c9248eeb04ce3bf2924c26b04da3b9a923cd751ade09a46b5524580720882921c4390c724652920c3ab073a0e9c547523f95160eb45dd523d9cd63bec0c58ea0a47703dc09d52398eea2bc23c8c61d0cd91e2e3c8867d0f151ca600a80bf21751c96394867b0e4948de2b8861f0a8948d64aa88a79272229a919c66d0c9220b433952318d6e1b7a917c6af0451253e2cd8604915b0b8c4a78951115948b605080caa4571d7c3c452298ebe1aac3c441f187da0f9c32581f0a44f0dec1bb840484af114c22b8256a44b11441c6522381ee05ea910cfc31f8e1d1c7e250ab85c61efc855521f804a0ac4107521d8ebe480290dc0f70281486609b8356a42f0284074521581420392909c0a1019d48463e187c1105d483e202920d8ece0c823dbc75f0f191ece3d986810f6d43360de90cd0c0947fe09191fea4171b5412b520981d20a7c05082d88ceb187430f84a68ce719d42f48672a40f259c463c3e511aa231a902c36d2407258445dc9471175)) (q (ReplayFast.packedGroup 6 0x178c32d54a784160ad41f18334a94b108423e54a38446528635686a90fcd527e14a82b8a93b1c3430b87d4a93710bc8875499a112516aa4bc6171239525621781d6914b22dc45254938eea43c2a48c4fb0a39522e40b948aa91f191c338548d8d4a4a62a45c43b0e5e190487954898c92202a47cc8f90b2d521e12392248cef210433b548588761fbaa2dc64128b5520e20a87750fa1520648185baa8ff12a42e6547d8c86111ca2d547b874e1192a3cc21506a551de2fa8540a8eb1a9c252486590ca255a121c243071951ce232947190a21f4aa37c72f21e551b631087e28a2f13ec28b546b92661d52a33c62328cd51a632488230cdd519e43b846d006e02f408d8016a1e3105487887d0917722ec43f54658d56128a128c6d104a1518e311846ca8c31b340a2545fa1121fc2a2ec5850205516e39787f0a8b3190c06e81e6a8af1aa41135455878a02140d75453883e2094a28d0f70c5e0b4c887544f842a0d52a26c5810b9d512e3b6835686d708ac1b5544989f6156aa23d3470a8151160988356a8871cc487954418e0e1f32a1fc67d280550f62ba8672a877255c485865aa8730d2c3c550f3a1e61fc2a1bd13f0ab54da63669368a86b192c8595433888e1fbca18d08b03c950be36984b6a85b190427d88f0a8571d843c654298e6e1fc2a13c109039143c6878833691e31fc4478855a839b02bc0e652d1a4f21b349685425826e11b2a11c8eb12c950864328964a83f188c9a9541d8f321fbaa0dc5f30b495066323866ea82f104430880b502220732a0ac61d0cdd504e45988f4a82323a443a490392062592a07c6d325bd50364758956a8171ab4111540992aa23a428e486b90e221aaa03c5a90b4a501601f9260a8071a0c38f5401807a08829ffc1470f260e429fec6a304454fee31191009d5b188c0ec4d6388920eec23e437388a20dcc1804d5f9d5a358c02c80571abd358e7568d8d00aa358a756c0490096013475653f9833e488a988d31112e14fde35193f5806608928b0c4e322c122fe9da832d117d074601b814303760744302509b80c6426a9f9c6c3046d4fc607c832090af215c44d53ef8c92201a9f6c0672641463e032918ea7d71ae436f53e98d061e329f3c30904514f9646188a105714f8e34092d0a7c300e411253df88e610129eec4df27714f0635793c0850b00f414253db8c9e42623b1c76306414f6601e86ad06a2089a9ebc03b09414f562e484bea7a71abc02084a6a7a302948bf53cf855210129e6c6fd05514f2e010807ea7931a0c33d878ca78f11d420253c585de0c2a03ec01b008e01f29e1c27d0692089a9e0c04109494efe2908604a77b1a842729336a67f00fc99f533780764cda482c51d11d22412142c2850d464eee1a38226a76b0cb49da53b980d6450a9dbc69b090d4ebe36493aea76b1a6410853b38a021c029d8c317072122fe45f83aea75f137c1ae53ad8dae094a9d5c2bd08094ea6015832b04214ade02a92b6a74f23e448353a58d5a089a9cac02d098a4e5410853a3862e11441c853a18bd217429cfc67909754e7633c8224a73704c484b539982ba040a9cbc6a304494e568a3892924614e4e30e85a711bf17cc336484591be2114108528b8b864a2a9c8c32b235e22fc1d8538f8d5e089a9c6c1df13614e2e01a84e701294e263578224a70f0b2c112531580be4c52491c06112454e1601a84e901294e0e09484270c5a11b22a2c2f701d114fe29f85ed0a8947ee3fa91faa5571b0c02c8745255608da8c7c2ff231d162e2c5876702054e0620282c7858e1be49b9537f862e0d4a9bec6d504a54dee1528684a6f3168c25353778cfe1c7a9bac3a714014dce05182a8a4af1b3492b53718be6169a9b7d0e723994db63628f638d3a1b9a716cf631c594d0622a84049ec73d8c9a0536b88f60c429b4d0e90f714d9e31087de9ec73d8c716536586ea05fa979c05525e53d8e0308f5d0a9a12fc3678f62a6c700bc04853618d9e12fa9afc61d0b4d4d7622d935b8ca242629acc61f0a754d5e0928102a6ab0f9c1cb46eb8d8e1baa996c05f26594d4e210846ca6a311340f55341a6823d729a7c31902054d3636392d4a6970c7408153498c5a07529a3c5f50cd94d1613a805f23314d0e32581eca683152c7ab533f8b4642ba99ec061097145860309160a62719440f9530b8a0602b2653cca5194e181286fc45121bd4b6e052852922fd4b2e34e86e4a4c31a9c2515257a1d21eba921d0e7236d47ee87492f0a3df114c8d5c64b2131469e31181d4a3330bc48c7c6d104a5002643380088fbb1a943ee50e58c1e197a86dc6d523f5433e0259256a18b133493050c383fe490a85dc7bd231d41ae0dd90ba92bb1ef487249518d724c2a4a7c6cd129d252602592da928f1f1c83549438832431249cc05b2625238e1b188e292630164965492581f247ba0c0c199030124763de919892371f048d547e58fca147a488c561234d07260d981c883cb06d40f2490f8c5a436a3eac7bd0fa9072e0d981ca839b06cc0e641c78366071a0f3c1b503cd078e0da81e283c306d40f0490d88ae433a3f9c7bf0fe51fbe3df87ee8fdb1efc3f648d58f7a430a3e8c7bd0fa11f4e3de87d28fe31efc3f8488591aa221243cc8d510f1219648e88649217247448d48f3923a23ca475c91d11d52106488884090bf244442f48e99272) (q (ReplayFast.packedGroup 6 0x9a46268d030aa634f261cc6030bf217c42ff8ca71872154c6594c698dd6337261dc19f01210b5e35482d7044930d661d8c352506320a61ac6eb190e096412d8c34988b32b412d8cc698833104134826319393106650825f196930ee3758259190e324c1348c348dd709642fc85ff1882068c3758c3b252a55cc2e8928318d212f4aba8a1e987731040d182590bf217fc61d8c450d3a138cab59160988b1bacab78c4498db023400b4c3b8dd643e43758c4104b230ec3768c69811a556261dcc4104b230ec04695a6987731040d185f90bfe173c37581bf0382287caba955b22a63422375cc41010e1bac50f4c35a3d23202375c2591882068c043805b00be0184375800b034a17c42ff95832aea3294a3a80990b511bae2fc85ff0b9e0fd41fd869d26da1bac1cb8c3518d230ec65d8553199931a667f85f90c0617c42ff81bd18d2353c64b914d06ce16d40ef8b2298d3154c6244c35986a31ec6364c4184b247a46548d151882096402d805f00c2017461a8c6918da097c63a936d18f7154c63d4d159882096468d911d2af255f41be8d14aafb09642fc85ff18ea097cabe8c68aaf309640df85f90bfe06f40bc8c7504be31a494a910b0bad447612c81bf037a05ec63a825f18d24d1463d911d18da569412782ef2af156969a28c7b18da56949959578ab4b31b463d81c1037a092407295798aa630d268dc1bf037a1a749608d1b02f631c28f4c0332985346e37685f90bfe138c2e64c419882323c01881bb0bf217c40de91e90cde346c23d91baa3d300c468d8cbea37746ec4b44d1b830e316a684cd151c5932fe0de81bb23d13116ad28cc29883096404882590bf224e4ad4806100be56bc0a383ff07ea17fc0de8ca526da0c042e78cc31882311465f8d1a98830ffc1fa805f06020184620854b2af131060de8c411a1232fe16e95ac994b56c465f95b30a96329465d55b3989a097c61d55b18bf2180c2f885ff1eba329c2a58c389a2b348c12f8cc2997f32fc12f8d14ab5f0964a6155ada622269c0a889f0ab571b343a055a984b2025c04884eb00be569e66194c32b4b32a412f8d22994b340c12f8ca4a9870b34a6153c38d5a4f0aad1c361135556862698a1eab3f42b4107559d851a1bb2acdc4c7143d5666180830aab2f06fc0e0806d002d565626d91b6ab2700bc066559185ee03aa077c2ef01dd55be0df81c12add563e1a385a8ab1b19140f240ef838206f403280eeab1728d4ac4ca3910322862ac3c61b08361f4aac2d09108cd560eaad80612ae956062698cf0aaff03744c353ad80da4eb2467c8a7119d55f694a85d0aaf741ec4ce55798c0617e42f885ff188a45342a48c40822f07dc4ce40098012045a286c50d118955de34e86e8aaeb33c469184c519fd556e353803509ce556aab9c1bf038200d400b55719312272405a89bcaadf00cc00b556d8d961b9aab5c6eb0ba155a60b481aca24b44943905567a59e316aab2c2590dcd558e362873ca3db1b348f65561807e48eaaafc04d09595576353955b8a5e128aaacc1bf0382005aaabc67f0e4d55561b18b54aaa7222403c55518a2a134c243554f8d8a2ef2aa6c6392a21055e024818902ad552e21c846683c305440f05549936e07d44ce491b8c4e10a448d42238692088aaa3c0b50395551609883c30359550e2b0860b016a072ca08952eaa831a9c35285a4aa7f1f1ca9ec6fb0c0954ee31480a9014218141f781d8aa73183ca135537a1ee00dca745535840a081c4b4553382da05cc00b55318b02169aa97c60b292154b63bd87810d0954ae229864f02ea07baa94c6810cf21e32a93c4f709de1b2425f552588a605840f555238c9e058c0f655218aae547e4258900aa3b193c0b181eeaa37114c0b881eaaa3321ec33155178d564cfc2529515818a076aa89c5fb0bea1742a88c1e5057721ec32f42b785760f5c15b550f932607e44d6500f889a116c4194dc59fe23714263900e9bbf13442678ddea0133fe46da84d5201121963de881d10c9543621787e28b2f15fc2cb54b3888e52caa4dc62f293553a631794e8aa1725041a9550982520d62a83c40b293d54166c28f6904ca3d0aa81c6ad045153b631794ecaa03193440354ff82564b1aa63c427298d2476305943b123953f62bf88c4a9f708f41c9486590ca1f4aa69c7ab29a553e609585a6a9ef059c0d754f58e1653ce2b1948aa9e3116440454ef8c4642f2a76c12929d153ae3108649104619c2a74c42f08d9539e21790f70a664612a72d07f0fdd538e1398300a9c3113c41394d6a97f1884a5f54df88960c2aa6ec0310129536e21188291ac55366211910e92bb203c4ae54b58c8a111c3cc94b4a9af10741e0847c9caf0a5438580b50571254e76f81df1cad23e647c8952a9ab1cc4a6854d382d20e42a68c4470c8a1fc2a67c6490cdd5336227882508f9532e326918aa9931cac85d54c78252074aa62c56d21e5530e3548224a9830374a09c2e32826156aa25c1052895527620b94170eea21e44ac949ca7d31a949f48722a97f20a488754bd8c2e1f4a9f2c29527c903ee07d94bb8eca1632a5cc76727e152de20e847c9dc7077c77154b582aa1fcca59d08b03cd4b6641392d89143230c45082b4a95b52b417154b180d2093a452c411062a0e741058333114a0aeaa57c6a9044552b644188b0a9571874a0c54a98a3a) (ReplayFast.packedGroup 6 0x1012b1bd5af12cd04660b384b10ba50456240851a800704640018114ac6b422c0f153ffa51e4ffc0f156338bd617ec2a1562782620c64b1356318a2a3e9ab17c95b19b951de2f49476ac5b181c85e562b8f8e0a84202532f82be4cbab14c05b012957e606495f8a6b7116c06a935aac4f0564a2e56258362588e0d5805d012958862c0924cac3f06fc18c90beac3b186c20d961d0391580e0719602aa2b04cca8a561d92b642dab0dc8a710e95866b0b94c6a42b48540059212ac2f426405095dcac2b01a412956138ca242cab08c4052132583e05395dcac1b1e1c1ab560b824204cc00b55c58c4a571290cc42724315826090858cac0f140caee5139a27201949ad52c58cf24b1211ac745046958161fc83eb06a9580e0708016a19b07bc866817eac030c6c3b5484390864b3aaffc35506ae57f601e8224abf70c6400b54ada33a110ca5655f98c5a076aafbc2d706b556de3d495b6a84b18b42139425121e11b448687292beb048400b42a98a02140c15455f385460c02af8c4590f861ea43d1937aabdf11b4af481d8a6f74dec20255ed80724e5aaf5c06504a957a601b80ceabcf076423680372425579618d8404abc719f433c87b4abc355f41ad55df880a0a8434255dd83de4264aedc06301d157668488462a757109419c93aaabaf00ec25355d5802a05faae9d147041957463168f210a660762ae7c7650d0957362bb8f20ab9714cc2bb55c980b614d2993c4f7264e13b2ae3c05f049d5716246853aab870c0c1e755c1891a16aaadfc65108b6202aadec13703b556ee39d8684ab730ce416c55b78f461a12976c62925d956d62c185a4ab670a849d955b1886a4342ad7c84f08cd56b631f81e4ab531ce49d955a7909e11a2ad2c4530809541e4539506ab330a84380538780724e1aacbc427284956560aa863f03c5560e21281370192076aa5ec707297956061d6846aaafb0fe416c5579867e0b62abbc2d9053a0c3aabac129084e076aab5c42708d9510e2229442a2f71efc8bd5521a8de5482a8bc8152a2d4de640a9378aa7706eca9d5543882e550a9cac69b27291ca60068728a26f1aac89b5567888a50a2864c633219155963509594a9a71154a6954f98b0253e2a97c5612a5d54e6101953883c318fc0f054338c8a50caa28c42d28a1509e2099426a89f1094a27536581fa4d9207ac1b701e9533620b941ca51f1914947514d8882453266ec41b19b932fe0308cbe84471ab411153b7805a4eda9f9c05927e5520e3099482a8d3108ca6652cf80564b3a9eac6cf27a94fe602e93f8a84b18a4a1252638c4251a202bc05724c5557622691aaaa8f20e48dc490f8376243a486c1bd1219543621081d699870d0c6614cbb8d5632ea9c4c041271152fe21194bea7ef18bca864287850e4fda25ec06d097948be020922eaa4319440698d0321661b343da5517a8fa45e483c546f889a5472a33c60b289715b4330541d8c32551a9d4c64b0cdd4de631b856928dd4c4e0ec9537019d4bb623681d9014244a296ec13503b54a3e22387eea3d3106c30d887121260724a2590b6a313184c085841b0391458621481310f060d5a8a9c23d2449453631e941ca26f127c3169516a23f206431b865ea23b10aca3350f9906a034a6a7c63321c9345641085691a2930ae6168c2b0c0934f68c481e29a5f109c0eb4d2b813a008c0044d1b8c7e05440f14d15840e198a684c65f22f21fba681c65108b6201a670c16108a60e3266ec61b0395333638e91848a6b116c9894527806609fca6143718a4e14d4302436f86e20f6c1b7425784ae07ba663c63b0afe54842dc4cc381f21d8a65fc4e1257132ee01f9378996b00b434d84889967017407b819f02fd32b60a88153164932a6367873c994f1a949474ca583ea07f44cd4ca1801612ea111c27d044532761b09308992f0a2c9604c93a28e083e016869b041d321e10281ff147928fe0fc8a3e99071a6c9d44c7598ea25cc085898e98eb0444086896898b71364aae4c4d9036447c3e94c358a5e452216bc03905ad01ee693807b186a313462d8c7499031f5c63dc47b105931d6661825d195131c6640825d1905316e62d872b189a096416694c300160ffc1fa90f92b31316e12c936d1a55313634e86cb2ac9312601e94c2988301ac2e64c358dd6304a077c041298501ee69386eb00f6304c6918265198501ee6938c350d5209641668c4d0446530c020803d00321bac62080ef182631c462480471a4633c462d8d2f2b02062403d9566986b1bac6098c351a4531b6169853301a131060df85f90bfe06f4034913506fa4bb42e68182986b09ac6544c1789e6287a605cc0b186a31d2605cc0b1882305a626c6eb1826348c1368cdc980f313460b8c0704c6302a601cc6d1806305a634c8330fc5210e42192dc989b31346344c7599c209ac6504c3584da30d2636cc6d198e09746564c6d84ca09ac64e4c6999c2099465a4c03980e097c6014c4d84da09846634c4184d209b46014c35982e099c65646eb84b230d450f86eb1882017cab991372ae931160b481aa98831b2cabb46eb986a31a412c91e90dd631043768c44986b31a412c91e9186a330c12d8ca89873021c6364c3598d230d42fc85f118721384acb866d0062023465f819518b530e612c91e918d24d1402f8c4d250630e2626c1c1037a0bbc0724c399872)))) (q (q (ReplayFast.packedGroup 6 0x1104b7654af8c9e49a23e7d4df08f90ab620882ad065a0c943e7540ba81652bc3f05793815e43da19bc409066d5e4606281d4af1f54dcb01578d85a60c32bc5c40f0fa55e26b8e9582af0f1b4c8ea56078bea581a1f2c29508220f92bc2c39f066d5e0e006801502815e06a74953702815dfe06181daaefb11241dc847c999b10b4666577b885a1012bb8c6250a865dc42a057798d561e32bbbc6a90e3d5dd606082d8a8c351848875773802a004c0745771891a15e21b6c39f06d951863899460aedf1eac934576d8ed21624190576b863e0e3a19ac315066958de21d9636aed3138404957678af23c82bb2d51d0f655d8e2069082819b005400780cca1e31dd4309810d21e15bb631e96ecaec31054a5e575fae86256ca41575d87525ab4a13575bae8a56babacc6790e7d5d5e0a9974aaeab0c741c84935929a21bc2098935065242daba8d08f21125634a6880d52ea15d4e15788c2aea31cac180574f8ebe1ec2b28c4552ca15ade3648684a93f114cb5b541da93e586ca0e48738ebe54a43d8419b833621caba2c41b2e89454e18e9152ae9b0bdc1864bfb85fa2fea1f1c3e3064a0acaba5c4410f3248148a647cf918e25643e751258d4a4492ba4c6a3044d0b96173933485c30b941ee82e0ae8f1a7c37386810f115d164389093126a0cbc85b57438826185408881c8a927186c0889492ae8310d42335595887e5652b9fc6790f115cf60ac8320ae771104a2d573981fa0c829c7c871039122de020938e866721cc45b83329177055431f836d1176078ab9bc69f0f115cd614988c2ae67330c2025731801e004c04856a389c2173a77ed6a31df95cbe21493cd08f95cb621d945aae57102c15a55bb8e7256eab34d71d2cd2033ab94c6d10e795c9e20582b8abcb0f0caf25725801604f2b91c4292d961f9ab90d1a92de55c7e1ab803d06a95c76008800b019d5c6e322844703c55c6621487830c4e1f9ab8bc02f26595636223958cae235c449ae5715893204e4891570f88ae5c3ab89c6250a8617ec2d64ce1aa4a0bbc670571185ee034a9f0c42727c15c3eb4880e300ba07aab86d6f300660d4a9dbc4c1276d4f8609493e1298d5c2e92d8092983b1a0437347cb983a1f2c60d5709895e13d2b83c2a3017e4c2ab82c6a30d3e0d62b81c6830cfe1ed2b80c5812dff123489156fd8d4a1c82b7dc6d50f6958deb1b87f0adf348d43e756f78c9a202ab7ac4272b7a04dc9f05431a9a2111c3229430ade70d4cb688224ade3016c8f856ef8d521c82b76c7990fe523663e388d8ac7f1604312848d0b4905c633f872082d705c40b58016abcb0c5cb1f51518f8a57925efc03700720d6249dc93b17bd35d631291509ad735d46b6825f1ad55bae22d9616add3002c07456af801a02429e6d6af27ed2fee05393cc97f32fec5fc56e7a6c600bc00880caadcb18bca4d94610dea034ab71c62b230a1c44a3056e1ab92024aa8ac62d084e54525fdcbfb10262f7ab6fc75f0dde1e1ab6ec5890c095b6e2058468a4331e0c90c56d990fe066e436819aabeb565c21381bb0c5a4e0c48787292bea55aab6bc76d020a165ab6ac63d2da71e648a6857f02a652029f0d6d127c20d4a9ffc645088e423c84493feada30d4c3568356ad9f109c09983590072074a2c9c8e711ee14642f285928fab106415c92350fa9569618b95a49b270a546c956cd8c2e1c1c3ea56cb86aa1aa4aff56c98bea173ab63c2a908095b16b0d82b8ad8710ec409846882f3018c0bc56c180b60242b5fc64f03e55af642890b6acb70c5cb2d42e3888a1cc417156bb889a4262b5cc6250a755ade327817503e55ad636987b09b271ccca564d8b909a25926bdcd8b1af609a46c956b38bfa17bc2d35681ad0235bc77782651df95a2e362968aad6316242e756af869653a2b56c89f08cd34f631f8d3c90d721ac0ce56a58c2a5a92b55c62f29d20d2c3f348f18c8223c2b54c62f21ee0b4c3f356a78c2a1034b52c10b03915a8e12f8eeead430594a4354619a065184069569f8216165ab4ec44d08f959ee363967b0f615a6e2fa80bd01595a6620d8934ac6b111c322963529a1526622094989b6f13146db5697862e0e32ae4c05d2b915a560f7806321315a4e21281330186074ab48c09126c600c40e9568f80ba05e2b46d1cd0dce5a2e363880aab0700bc0494d458c52560a610cceb1a8a09b461056898dce47343638804a637496c98d56878b1a1812b42c63f088e45340aa9634ad075a0c13382611dc95a0e6b6825b1ad55a06b40826304c235d2b40cef504da35b2b3fcf251e4e1d1c791567d8d8e1ed4b3dc67d0dcd59e619f8404acef0c642025675917221ba983c05b260d59ce1348ee4ace3109410e813306a559be7ec8edd03223762b36c05d02fd59ae227847cacd3003c0bf566780be4df2b08c6512c21599602f8254acc7130436f566186260d6ab2fc63d2acd597622b90beacb705d41c855bd8c5256f2b2cc645233d446e981911b049e01a42e95657886a0e8c233493b903a2fe23bbc93b0eed44e6328845b2271595618c80f706a5594e20787d0aca31eac4055211a422326ab27c163035559360988358aafb1094abe8352ac970edc62256498e7645d2b23c5791c45591636a95beac870f0c187564187e60b62b1fc23d19c158f62f585cea8531904a14563b80b6018c0d456398546) (q (ReplayFast.packedGroup 6 0x51326c2d8a51b0a369412d8d94b14b629413382611e8562967a6825d1ee9628e31285a4a397472c2454a1d8ade2872c50cf5d208a0cb47e6572580265c92c4fc41d30a211f2c4ed1070cb9626e2d285f30cdd626621187e0aa8f10243849546b12f053c21f82bab12b20a43f158938c3a425aaf0c425042a5782adcc42507f256e285bc61b0cb6441485b52e7aa821c7c3e392e6a5135a6494481e2aeaf0c54bab5445862e0edca22589188ae19449ae988f83de0564b01588d881e1c24a3896dab1171d5c49b8918b113183c4ce588787361192c42c4591009620e36484b6b10345e433153b38e224ecac3fc7170efe1f9ac3ec0dd286d61ee41291a0a40f1efc14a92072acd23e6a41877511f161e620981c8ad5310b4b54472983761ca2c30c1fb30c1507621f941ca2a70ef48a9587788425a72ad4c2a52b5150a62229428b0eb18749d45539882654e29eac06b27a961ce00f8f5c912701644494865881e2192a53c411294d31363068c4cad5b1034b56545f8c6e517c32f58719b5e133c6e7586f86aa4cfc1a9586d88321f42c35c417039561a631b863916195ab6b5681caa73304749cc583f8d4260fac33c6ab094d619631b86391375618e4ad9496b0c310e468d585f80d2488a8e2c439238927c64f889a6b0bb32ecb02585b8022002c065585990f61982aebc5392bad60f689a85cc854f0a9c38057f5afea1282c1dd83b3079615e2069196b07b36bcc1e8dceb0ab10a43f357e9afd22592a2fd45f1225614e1f89098b0a30fc41f38354a327464c235584f802a003c067584d863647cac25c62f0fcd6126278848f0d09611e21d917ab08b029c2024e8d9d1a07147004319801e0c6409296f2ab7b109cade4ca58caa32929abc58526ad602e18d980ab087134c7f755a5837a5692c20d60b08d960fe01d84a4b07760ec7fd84c7203160f62628db8b07713342698fe6ad87103cb6153998b124e62c1cc60b0c12288a9a0d34108d560de0b49696b06b452424f91830d560d62989c62f21ee0284989526f8d4a49bc39358338d3e1a8c1aa58318d421292b55c4292d5560be3cc8bdab05b10342058ad2b05747a44dc4ae98c1e182c3048ae8afeb0104bfa4ca5994a25acc14c203130d329665281f912d1609e4dd81fd1309609630786091591608e214952d0fcd342631b8d08b0430d8c5b0581f920616e2c0ec96d03fa268ac0dc62b0a755a1e18c83fd06365a1ac0cc4272bf6582c1ab58178b4e16a43c284a2b02b2b54aa55813878604c48385811862e11541c6535786324d5a9ccc3192731555e33c9556b01f10e423449f193ce56544f8580d8f0a0d52576c60d0c1e182c576580b8efa47ca77ecefd1dcd28469c485a706a216924caca11040a2652c04d5bf08b64b940f755df884a577ac03c77d0b5160162c387a10ba12bce306860f0c122bcab18d6311f89600e5ea8b97299a2b8ac00c40d081e2beabffc87129995ff6806902f099a370a643c455101528fe6438a3f190e293c1018aba990f081c6434a3f83fa28fabfdc6a7093d575e35395d6aa171094a8557dd87e20f9c1ad534196665f745844f7388aa1e8cbb54f4b825a010a56ac40d0816103c56a4f4180c200cc04a487b90f6078a15dc6390576078a79cd5b71015360e3e18317268135f60cf81ee9af7360c79c8d7d04be09ac6bd4f399b0609b41318d7a9afb35f41328f389b07360c7a0825b04ce35ea7a0cf7304ba368a6c1cf4b1e8209846c157f9aff25fec12f826b1b215fee6c082651e7d5fe67af8dcf04ba3e52a9ad5351326080c4bb57f78d561e1abfac425007600fcaf057f38d021632bf8c319023a040abf7c1630b9d019603180652d2d543ea87820503fe261a5f7c60d0c162fbabf6c60d0c162f5abf5d5fb08095fa6485866090a3214423557e78d0219e43c357e584563dbabf1c06300b606b2bf0c63908725f7e330887b03c95f761d08b24afb71834305860917d95f66bec81fd040e26b2becc96b03fe25daa88c63908725442bebc3ad0746270abeac3570ebe5836b68960cafa7102c20789e0afa318cc2db55d580225752be7d74325125652be6c0130016050aa0ec63f02aa079a73dd4cd113e5b6a6fcc0b50e16507257ccdf9038a39ea558caf903ea2ac2a46d3f7291a526abe5c62723361f8abe4d56721c652f2be3d0e30fa55f1622a831726395f0e22c830eaf8305941238392af7f4914a0081d2828b18bc0a257bd889e52dabddc6ad0f115ee63af97b78f1219e48a254f98c5253e2bdac62903b15ece210966aaf630ee41df8320af5f018c0bd57ad870e1012072c0e502f15b9621796e4addb030c09381d2ad5f0afc0e94387870e5bb2952cd0308425a7422d865103de0e049ae80d303761f0cb76840517f60c2415f92a503a5039e02d96af01cd5ba600696e8af57068c0f757a9801a002c07357a780660242072c01500260392ae7d5cf0c095e9612d8f5caf4713cc2bc54f18c9a53c2bd0c44f08465a2434f869d0fc122ee21f839d062a22eab76c0fd2419480e12c831086d711043cc96ed24060daabc7d4e902365e3ca92579f849e571c03481a6af3b12ac98457918c5a049cbc8515382b6454abcdc8d322995e66207839b290621448e450a1a1420b82bcbc1552e9552de1df94b6af2b059c02d81aeabf310acafc52dd8c5210ac06192dca9bf) (ReplayFast.packedGroup 6 0xccba482270d5208841fb8c2500b617dc02e81f30c0217bc165854318ce131469d8c4f18ee30bc28a938d1929319ec6f8cf498bf130402b809711c6317c6338c551a09319e612805d11c631bc02f8cbd00ae0fdc1fe8c670732098c1b0838d1385317e61281850646017402f8c5f18ce3314639836104c622f2633c8e3098217bc2fe98df19be4f0404c958e98bf349462ac4c1187b015c3764c258066130402b8094983f340469284c931a5241e02b86010bde03bcaf6854091c7224c4718cf331ae1b3c69680570e8e03bc69448e39126134c2608c1500ae3d02449cd250e4f1a8c03f46df8092064463f405784de015a35ac7c50f8609f636a87ae80af09f402b42198f8a1f0cb5a41b9898a4b3a0dbc7c50f820d24bdd405780ae0a0469240818c8a52ca03fc7c70f8a5ada02bc057183d01f601c82cb2425015e03e8cdf00ae051c12c87bb00fe1adc02684cd010200843469231218a24a4493892d033244343a291c12526121c25686110afe13ec31d81b7120e21242dd929b190906de0db81b91081020626686b704321334496925f19120664040407f80fa01fc6794219a4e6215c67b407f99be015c12c868d09a6086403f910d12521b7c9f598d522ee334a03fc25900ae337c10c84d30d1a01fc92f892d27d61ad203fc25919be01fc2698727112633449678c549127012c92a8c7e8e4f1a3426992930b1e096402b8cdf043200f407b86b5009631fc0c281990282086c64587c70c02100c2fb85ef2f0e34d235ac7c50f8632f462f8cd28433134c34686b50dbe249c3a2929b198901fe269868d004209643e387c50f821ab444986b50dbe24a4493892d221a1d1492f9293090e4a6c2c785090f1e086410a83510e4e3154665819711c601fc6128047242630f2449c6ad09a61a343e386010f8a100c2fb85ef0f82319c34297870d661b7c494892d221a497c94988930b1e0d443c74c6789a61a343e287c1197a4fac494910d2526163c3c3489399a6319c025819718fd01f666f8c9d183e4ab402b90cf01ee096466292e300fa1a2c698407d803613349f590c5125a061492f889300fa018c62552ada19e168c95652e399be307c98092e3264b06646485301b1ae1f04344868b1866352416585392aad4b8e12c8c9d183e3314266930127d5433e6629255099a635c35982590f864c9486290cf0d120b6c39980ed25c54c9600e8c5ca5c7215c6a352ad8d5e49963e287c10f0d49560cb8c5c9abf1a248624d4d8a923532667c3631415327642b847f193a31f63a38d2898f30c1c0764c5f8b961b4c3d7405780ae337a471c01b0d125542429c515090d015e140827f04b2214c60f8057199231dc02586c12536064444d925f18fa33d4010807f098263444a4832318be31e4a8182291a8219e497188e298bf002c01e8c5f264a495263ec2590502332494d889b24be064463c922f0646252263cc2811992012c12c82cb18d630ba02bc85300ae215c63c8747199531e642b8c1f04b2012c94d889b24be1d1c63c819112920c8c63e8c7f19ed31f642b8259245e0b2c6188c6b803601e202bc853183e096435a885718fa332c6358ccf0d12499436f89272382015c6af5265899a357e67e8cbc98fb215c35a804b23ca1d144938d5f18fa31e493984cd19fa31ba42bc7c70f82215a6afc04b23ca226c92f81910102064402591e51136497c63f84cd193933f63e387c3195132766808cf31a5a1b3cc6b4c1f84fe305242bc2cd2ddd214e14083fd07ee0e3413f82590f8a1f0c42988572d6a307a42bccc510ae1b4c69a4c7f89a64f2a42bc04b0f8e1f143e198d70d0a1a1c42b8d2518fe33f43dc4c7f993a31fa67ec7c50bee1f0c2fe87b10ba1215e69284d319e5214e14083fd07ee0e3413f825910a6635cc708d5f0f8a1f0c42b87b1183d215e9328cfd10ad49963e287c30f6231fa67ec361032233f449892f31a0933f63e287c31132226c434925f24ca01fc2d880210f7233f242bc7c50f86636a429c27f1abe0a041fe83f7071a09643e186b310ae33246048c6b197a334c26698dd10a6470495684acb1bb0644266808090af09fc140825931ba1b346a18c1f18fe343c26692f30322215ac6ec28107fa0fdc1c686d90bee17f42e798dca9cb204ca7258e39a4a133460a58e1982a34042638cf29687173c3d94117822e28624dad50f136a285c0fb899a95632ac45a158df9a02131467958dd8f861ecac6dc7b119a5636633c87aeb1af1f1c3e286af0d09635635b86b91979634e694955b1a2563466828cf5098e3062c67d3c10ae24f4ac4ac4233129633602f82790129626e30e989a84e3017c01982710129632e3559892a90b2064a424c4d8ada1c1c62658c98e161c2451452318d1a131491858c78842074ac62c33f27e13b966b5826b04ca3b920cdc10b03365a928bdc73122f5630e21c8639232d364e06e8d92b18310643848c4cafbf18e4306881b2fbd62fe2288f38b17b042c1019699220e353ac5dc64b089a07bac5cc3d10721472e34d91caa17f109485f962b0e8162de2e3942e917b22f494058b586be4a02c59cdd9032e3a5ac58c5010a8162be012832d042562b602d8092abdb0b2c9c451e3859657b2361c6c323c53bbe7738eef04ba35bac55c02d0425539621d863d29ca5b0abf4d7e9290962a612d8d8eb14f1084bda58a58c8e))) (q (ReplayFast.packedGroup 6 0xe3c3e18c15036e1adc5ae8a6315620e8c1828b648d6f1b2c1308cc48a7b106c8689586890f137499e41b9890e06e2278c7991709121e02c855f120e015caf686010bee17bc2fe8a270a2630aa0dbc6c51a5901f661292e080b306dc02c872700fa157c29e87c70f8623fc6838749090d06de0db8d2900fa157c36f42718d9e1a120dbcd250ea201f602c8d1309e206dc1388d0500fa3062138c0570d461c9c60784eb0dd209c468541b789e206e402c88e30f8e1f1435b8ced1a0a1a4c35186c3050a06dc62b8d0d259e235c34286b30d8a1b1c6858d0f0de62d42361c05900ae0fdc1fe8cd70d861b1c3658d0f197a0e3c13098208d871a8c3f546bb8f821f0c63d46b789e2224a348c05d187513c602c8d0109e233f469644f18e8e06e2138c0330e56238c02b840107ee09c4b148cbd18860c0416e89ea80fb015c03e4487aac6342a0dcc8571a5101f62708f4080b3015c02c853d0d2223fc27881b9185200e411287c300fa311c2a990e71a3906e602c853d0372121c34886bb1a2e1b0c47f84f11a32015c3e387c30d6e50041a38cdb04c633043a397291a391ade28a8d1f0bde1f042fe8c590b5a16445cc870917d913c602c86910d76345c68c84f10e8e3472278c69100b213c41658c2889e31a4402c8d190556121c35d8d170d1a06e425488e300ae1f1c3e180270a2a214c46d972910b633041328c110d6e13c462346c38f8e1f0c47f8d190e8e3474b948cc104ca098c608809919b51aee02c853d11fe1a8c348848700b214f447180570f8e1f1468c87531a3a1aec37986850d8e1b2c6908cc10d86478c61446c38d261f0c28a885311ae470449086c30f2a2fc23a9c7c70d8a1f0c39e46918f8e1f0c34895630d221d4c3e1878705ee03b23a9c691185e016429e88ff03721f043e187510ea6332c6a5826318f6338a3c3c54b189d1b7e29e88fe8d23152469644f1813a02e2243c05919de13c43488cf50d461f1c3e284868d6f00cc02d84ed01291a4602c8cef0372015c2fb83f70a92152c67c8c3f231e32e4131826519aa303401989392f5656420dcc059037214f43e387c10d225ddc67b469180b206e4677853d11c6015c3e0869116e22dac386851316960b2c61346918d6e06e402c86a319de1f1c3e286850d8a13c62a48cf8890f1b1434241b980b214f402b869109e2121c35186910372041402c853d00ae1b7cb5992648dbf04142f787c10bfa16b43c344878d2206e408280590a7a015c2f787c10bfa121c35685ad0dbe1d443c3cd1f0b222dfc3838b748dbf345c6a0850f0b222dd2243c6910d2606e401580590a7a238c02b87c70f8a1f043e186df1a2e143c5bc8b7b090e1c1434288d70e921acc3a28d3f1242477c3668cc91a861e5c94046df8d221d44348869300b2238c02b938718521b7c429469180b214f43e387c10d225ddc68c46918f0e06e408296b300b212a447180570d221b6c2768b6d0b2234c2348c1b9020a5acc02c853d0952238c02b87bb0d2216445b684ed11ba23fe3e387c12eed1eee02b851116ea16446a48d4d26da350236fd10d125248c2348c0571a920b5c61944f18a1e2dda0dcc1b900b214f436f869109e230a402b803d0f7623fc68c47bb80ae530a278c05700b20b5c68c80590a7a12a447180570f824e1c16586a309e22dc45b5870d16951a4636f81b9007a016429e80570d2230a41658221249604a406846918dbe01640dc87bb1a3214543484853804e214a3ddc05718911b7e0dc86910a1e14443dd86de91bb1a8c02b938718611eee01e80570d464e1c02b94c318611b7e61e86b780b212a427645978afe4e9c2cb469180ae016429e8b768373016462c81b90a7a015c5bb41b980ae143c2888c6105ae308a02cc8e312a21a4462a88dd19e6337c69a805904da098c60a8cc50daa4d149958d2d0aa6312a02cccdf1a6a2ffc34586b709521f143dd85f70f8617f497a8929124e24b488687452382497c0dc86df18ba3054633805925e64c243618c7306be16c4659454f8a9e2312637c7c119d64b3467148ff8a2a2dda36fc6b700424a4c36f955f090e15fc31d84fb0c2223fa348c9510d2212a447180570f8a17dc3e185fd1a4a33cc69a86b7036e34c46378c5d184a19e43d791f90f6131be25487c50bfa1f0c2fb90db198a016496788d70e8a470436185b124ae1ecc696835f0e6608ea633d0db1989317eb98814098ab34c43c3c6ad0f0d25464a88c3d91c6287a50bc7c10f8620aa4a8ca170d2212a447180570f8634946798d2d09e600cc4a880991a621d6c8738c25044e3174191884292a31a3447187c70f86337c4a897291989254602c8950985f1f1c3e19728984b00f49dd4b73a13e20aa50bc857142d2d463ad8920942f31f446ec6911a491fae3e387c50d091a4650b86a300ae215c8e686e72ada1b1c69687871a521a443f58d348d231a4c3488cfa8fd71bcc35987c10f86331469887eb0eb634e441688dd08f6225466f826125352ac65b9873116a1285e60a84eb18791e1e02b87c50f824f64b5987868fd71fac3e087c3253d238e62a88e28dd31b14374453d80ae18042f7853d05ae14ea471ca17184a238cc718d0490bb219c42e4a1791c6309460a84cd1a01266e6528ab092ff54d44bf8a170402266a612c8e300ae00cc62f9749116e3094c6f8d04984b238c02b8c5f116e) (q (ReplayFast.packedGroup 6 0x133600d86db0522305400d83fd07de1db41aa8bb9099a32ac680801f240e4ed48f1888725ca1d149798c7296df1cfc36d86bb00361f1c1488b6f1773006c5dc8cb719452ee600d826904c6327a5a1d623012d2c9e1cd9740917b503c2e742198bee1f0c2fe821916851f1e39f86bb117a2ee459387c698971e2c91485a6964f006c1fe83ef0f861f047338353196e1f1466f8cc518ba46bc19588870e8a2c9c1af836321d634d2593ccc507ee0ff49408d0125ca477a3e3cbb9196e1f1c30085f707ee17bc3e083fd0bfa0e3466f8cc518e60d849798895228e46bc62e933f19e6083c15596fd1a52487c61581ef1922287c59398df03be01848f88c4a9773006c65548bd803632ac35d8bb90e7e32dc3e285ef0f8617f466f8cc5240e3bbc9728d01272a33cc01a91bf030a067c45e85a906be1bbc2524eef998a337c00d83fd07de0d541fb838f1dde34d25dcc6bb0e7e48c467e83f707fa0e3465b801b07de0d543e18cdf198a324463992071a5a1ae40c78361235a1cc45dc525586060252918c6bb24621cfa65bc26904be32da918ccdf192209a49038cc51a0231cc0c7836111791cfe692959d0e7d481e66f832d1a61478e1fe83f7071e337c66291e31a691cfe39f8c14a3c7096caaa51df871e2eda8e5c4cb143d47061968a008e7f006c655873f143d01fe350807e8e7f349435d86ed04b2006c3e283ef0f820ff439f98e123824cfc1a99736a383007c66f8d311a0232448bdd3b5009a45e60cc95528e7f349469c86bb0dda09dc00d87c707de1f043e183fd0d9242c41aa882d0e7e0c1c66f835d1a6233146968c4b065a0b744f250db8f8243463e1882ca19f554c9da4b278e122c9a862c0930062076a35dc6bb1a7142de00d826504d6327a689cc1509aa344a39fc6c90e7e20b4856c3070dd9427e14586eca1171b1c3d7503f899a287a784c19100f13bbe1b18bb69ccf00c402e819f0125398e2878b5e9c47134450f4c4987523122708c5810b49071e08581c69bf3113cb7b47ff8ffe1eba6efc20b056d35666ac8e9f1ade06247334d599cc635640c38d609b6f29a45ac83a916d1357e00792589a9b3dccadd4d4b874e11aa6a4c12928f1350ea14908b2339350620498c29a7f0edc9d14d21881251ea68fc45302c20edc9d8454f8c7a1efc2bf86090cb6244c84488fb0fde1fb42db83df0a9d32f678e8cbd1e113476419891a9a3320cc6664d1788120ea42334d0f881e430a686c6491005342e2f785f70ce1341e3288cf499f3205467c4ced889233b2682c3b322bd33ee31b956699f311148bd4cf5904a462a677c4172d4933b61d993b099d3111c68d4cd7a6ca101266acf271e16154c7124cd3888a481a668c44f1009332ea1d86e89983068c2e94cbd8aa6388a263c4c7202d32e638594429967184c2bf810d11f132762888e10992b2064c234c8babb26182644c20316f654e2642d7c729a131fe21c96da98fb41f42bb4c7b904a333263bd88b0cc531be182822498cf377c8044c61882e37e262cc70b2a85315e21c840d08d131560cb8e64989f103c8ca4c2d8c1e30b2624d8612122552a623c1511d49310e307840d318530fe306840f318530f618b96f2943b15b450e4c3b899a36b2435d6a5021621aa61ad7ff122930ce0888e6a985b080c6164c3184ba3d72616c65d220e54e2614c3b308f9309e2b184fb2811308e2bb903e98430a5406e94ac9823158ca484c0f8aee3c6a606c42f03b52ffe22d951c97db52f4383895511d2146a5f4c42906ad20e620a883929052f9e32797ee97cb0c5c1d9844907192e662b0891c96f7441c3314b79888a517a5bac20723292dceb418eee96e3113ca6b4b6d922a424ca414b6b8c6e52125b2c7ef16bb45e432d4b518bf219ba5a5c6470b992b9e32385ce956311349ed4a638c96256e311866e92a3115ca8e492d8bd211b2493c6bd256d241e326860491ff00b48e548e38a660b4c06748dd8c7210fcc2c48dba15a4ed246bc4d31b6d1f2e3e596989127618ca664857876e60da429c45703dd1f2e4ad95868f771db4082961c8f2f58bcac34003838a065400147958d9a4a423c3c4eb0dd91d4e33c867f0e451c9e3c194448dd31064384860d0fa51b7ea1a97648d871a943eb922a8d6f00d4857459f8dba2c220dcc5a728ca16a20dbc6490af1016629786a5093e167c2cc87d725ce199c2b940578dea5d6438f401d8c42625200dc01b0372344a00dc8e3036e427c02b801b27b2317402c88b70692337c8a484e709ca136400e41b78036015c02c88b7036e1db40dc938911c61adc2bb401d982a349468088ff24aa00741368d5f1a511ade6a287c10f8612345738be517d22f9c31b8811216d06de02b8059116e006c1a493d90f8a0fbc3e083fd2c19006e02b80590d5e17bc3e087c30bfa006c61285a92782633c9e984e50a5e3494694882b0e9e34e200dc059036e4f042728d2500b206dc9e084e7182a01640db93d30a624f0426c8cdf04da34c46808c2d0d16006c99290c4836f337c02c81b709ca349402b8059116e06dc27383ef07fa0d5c0988c1504da4c9453441b780ae016445b83ef07fa0d5c09888e30f821f0c8a48c35012e06dc69286b716de2f9c13687cb16e6308235bcce90f821f0c5b98c6e836f015c02c88b707de0ff41ab81312712025cc6b88e319be0ff41fb86c70d96) (ReplayFast.packedGroup 6 0x10dc8cb4fe3885e4c4a7d1c44f084618acb594de39bc63f8c1308fa2b1870a8c05658afb15e368412e8f48b15f096c1308d80af6b005c09d8141017a5ed2c55c03d2e91625e21581d8b0970a7418050dd87e24372a22c8d11216232c844843b102e18dc3069445309551ae2b1972d0e5e51aa943c02f00b647d488e95828eef0cc43bb8210996b07f4c4b4845996a1a6c422405580aa4a1a950d2a10fc56256509899703ee26c2c46c5e903dd308639b8c20a157111485555058c4649426bed8511afa0d626cad5051b2a3e7412e8dda9b2b09ac12f8d94ae4f0974779503da4b2456a7bbc7091eed156e2b4873301ba156cb935009a33e42448364f778ad2183484a48478e66211a7a7cf4f1b4e09747bb42e3852a0b8a633c3f50bf22022269d00918ce40f42698dccb1173ccc12f8ef6b0ff3e6c7b3825d1bb161f63849094987f207c61f58638c1a50eca415859884a360aaafc4592abd612e306881f2359611e0c88d72b08b206451d583da21660f2c20c62b0fcd200e1289303100560de21d88d391a6516ac07c21d2bf5094e00b82a323d64e74129580980d612fabffc0f1009e20da496c92d03dd329e3eb8ca6afeb0afc06741e98d061c8a072c06303d20392bf7c06d26415f863578c2483d303a40f49844a2ff0294292917eaf8f06ec32685810a6e53e2bddc5712d715e1e217984aaef71a7c34e87de85070eec3d94099801e002c0bf407d81320a0c03e5777aa72441c624576f8872345abb2c40d23295d76326975c80f3006c03c4c498406353a30ac4091891071e30a81c6acbb06f4b2e48d7899e235ababc39f2ead5d760b4976eaeb31a64c57548f8c3a523a67dc81519f51a460188690ad4f0804b534d0588923412708c61d1c215cb640b972c8e4f10a43934787851a1e1aad9c62b30fd2ee634d98aa8a5714ac5dc53238e2a56ca658c4e1264532be00d8cb0980b006c60246e9803632ba158c81b0dd10ab615882aca19b5a548665425a7065092b34d5d52cd15d2ebfd97f4ae53109cc20568787f65a1ab93c1ff2fc154460ff951087c70f541f153ab80364eaab7ec651301151862169460addf19348ba82a523bd5b6632691df100d5af632696b78846113cb5956b5863e1daab59c825240e33d2b41c42f21aa1c7406495f927b255daae8c42f2ba2526ab17c12b2bf1588e3068b82ab4f16142d3455b886e17642ee855b282623d41eb95a69a6b34d4489561d863a056c9124d31904634c2aecc7c12ef5567e22c8404ab1f051c18a974aab0b3cd416e8e2aa9ab0c54bcb47438e865352ab1c39b062a0cdaab0c34b0795557e3248808aaaf11441cb555586020c32aa9c0dd0e66158c7234dbb8e5e158c8794d8d9b1a097c6dd555183461742aa1c40d0c320722a81c8112299214642888d4915b0a5439988ad11a9539640e988c96a317c45a854cf8e66504a980c3b5260152ce082938ea95b1e64a724c0984be3022a0dc7910c3a506aa48c639233d5216b5e8466a8f7376476e81891d2d30363178c0ca8f3203cab3547183f25d0aa23c4e70b5551163f887490cc15026a048da1032a356aa04c181032639e2732d409031a064c73254099ab6061c6b253eb8332063475a53db92aa2564453884f2e4e0f7423253cba85241fe83f91c89dcb187ca234d6b9dca35ac77a825d1dd53b9e0a3974a865f0cbc77353a7836a190c9d353bb8ae219aa9d9cf2b0b6a3a829d3c4fb12094e6e20982012eb94e562b88672a71b20cc887536d87ce0e32618cc311de10db618a836ca66f0fac3805171ab6e45c2995c56328914ca6b01935ca64b1e0c9cd53098d924ba2980c23d22bd4bd6c6489db0e0e2782972c5770af213942a152e38ac226c2967d58503c54b3630e848d223217ec2d352b78262624a956c317076e0d5a94fc45723554a6e69a886e854b0a949d9529382a20aea939c0f708d9499622b8f08a4b342448ce52318d3e444a903ccab100d46fe21086231d5a46fc23651e7a1325a5497651e38c6631ca8efc7a70f421a122a3c7bf0a8e152441f895f0fd946fec5d8d012ab946b6207947108d146363248827089e201a875c5a92ac21692784c64b2356426c0f74eefadb2078a69cc5e50b7134d6847919c9a631924310880719562022696d87d23390b5631194ce858b007c12e804b2b3e08e203cc2c505aa1012023c047033201e249fd3b50eb6221c49f879c9a5719240764d13851a4db2680c0a1006e426a679d09907ce0762662c35927125c4a65bc6210c9610bc2368ead2a6e46ac0f780a1213532ae366918d221d328e03384b884e31bd4138478f8ec245b43c74c6b808e31aa64fc447101e516a648c40f301d31ce304865e98bb5a646958cdc989307ec6244c2f8afe18cc2dc4c2b8c8e4cc243dc63910f6197260fc7b51b061eba60ac03b2bae129c35587e697731bdc8f3404980923c225b7c4bb0cfe141a5a4cb491ca2152c80e4b498a92153471f48f980c24ca23e3c57f0e7f184c47c46bb806a1282127d37d0722093a266c94d08034224a144059943e016439f84010e7e016493586db1a02638c60f8747185e34b2200d26b31bd016639f86db0d7634e400d8bb90f8e0a445b78d13198a337c2668c1500361004300840307de17dc2f783fd0bfa134c6558d3119e61aac99f8059266e0d4c62e8d2905b230ac19582b11691))))) (q (q (q (ReplayFast.packedGroup 6 0x67145ff865525d6193c295882f21ee5e5490b452b8caa562c295907f141504d69a78129026a531a6a4cbff147267145ff951d07e24baca95864f0caa562c4198a0b1a920f0c295907f946e28644f98a2d2f322802295c1bd0c5e43dca4d93f70a561c64a154d499416352450c89f3140233ec204839b20fd35262158d48b39b081450c59cba81e49a2850c737214250a2ce2d9c533932864ce3c20513396716a3799c3933a67061018980a1170c7c84541e999864fc4bc3867d03d166fe009800b0281317e0188c5ea79f005407c93ceb37b1cbc478576b847a0ef4bb555578492555acddd4e70ce566e62b8848d09dd66de22b8cb6b36b102c8ca59b38186005aae8c8332ba14bf63b292fcb3631c643898684b35f1ccc99559ad881e5d14aa556fb92961d9cb7d569b88ae0a7421596ed125a64c4b01932f2d364262496c159023624b2cd5c41303954cee33e933ab353187c33385713225669e02e8182b34b00d40d859a3893216aab76c42b2dd9250e91a8942b3430f14185599f818a440acced9930641666e8719482b11b02f4c4651058c1a19848829496b33322dc2a1599596e66654b405997857a0b2420259958d465a32cc9c6810d061d04adf5991824e030cc63598f8c265e2acc6c6412c6d459e3e29166979b2f340a78b40b31311643e1829d060657e4064842b0376662416c867d22a2662e01e8226b31306ec21580c92bf21014c6282d8964710e459152658c464992944c43f029e042c944598789ca1692cc2c4ed0da64c9acc1c48d09d9660630d94268e6b0c74b0146bf8e6a1fb435f8554b2ff580cb83597dac3e43040bf597b81325faa7bbc4191eed65e6881890f23fe02fc0b59930b2ef57743948576983f454460f57e5874a5f92a90c41518992c8e21a8b22a55f116c3e081bd0846341c412952117f64abc6814ce1862e3382cbad707002d65ce41382d4b11f33b4c2f8d04a53f115cc47929eb1a7188c756846d006e114cc6980a1235565c6a748d0121ed50b639b8561285965be321873301ba467489f932aa86f18dc2b084fb233a037439b9436b2db107c6c183b32b6e087cb02508188764204ab3596b8c966472cb4c7192b75659607e9964b2cf2094b7259618c1a6582cb2c06902fd42fe36687c12b5642fc18b9702992b15a43978c94b2c715a4c6057df888615a406e97deb2c3525c882944ab2bf03ac715568386065a0a61fc645088e102423488cb21121fc4847958d0a9a30fab61c8292e5d5116a2296c2986b30d4a33595d8922549acaac6d332a965068ef9940b2b719341f383ed101254fcb6c553d8c9a160431387c10fbe443c3bf83e707da5b64a9e8808b2b3108cbe559578c4e466c3ef5955897e45dcca9c0670a696546151816ab29f189c3f187df07d21c5c38895b722e247ccadd593d884620943f156018b0e5802ab1c44d0c9e64f455841f38c9e54cc0f950cba196558aca6c6c7328f58ec37359438a62649a89bc42f328e44dcca18c0caf27059cbc9594b810e5e4e87b80c5817e031400b4cab8fea32aab1dc69f0d3a5e1a975c1d707ce5472091c12329d124464af88e72f26244209ac0a1035258ec01780168247193c2c08123026a33cca9d9533002e12c4c6d4cf38c9e160431481bb03da4264679953307ee4baaca4d1031a024d4a84bc629212d651e01f933f28ea5e1aca2c32b1df5650eaeb9786b28354cca57593f8c9e2ac422690f729d264f668081eeb27718bc2c08783026e16a2c9cc6351731596e22d87ab2cb564deb0b9102a69f16240b68121269d64d668185cb204564ce21581d2b11b4cbcc46593188ae580c0f5592fa65e49ea40fc60d103e197ac96c6272d6d64ae3288fa2a58f44a49635929884211348f35927885e18bc60a8c0d007e32ec25386a72f0d649601a9474b11b1134c469352b24720642335921a4f643dca748d0126b9647e2808684b23b1884414866eadfb5a2c37253eda6ba4fb4b7e591b8c8e49a2c8cd127002e12642d359178f064352c8ac63f02aa56548c3d1870b71644e02c8604aa3f547c2df5911a7da174ac87c4b7097219e400584a2b21b128c708590baa46058c93485813213173cc83c6d306b949962158877017a11b40619264a73f128424f800b273d63ce3f4835f31e564163d98f2ab20700d40308092a35b1c1c40e8617235934c61fa83ed1a61640622c8d30b1ff494433998fd8c4220b2c7dc623085621dc680846cb1f31254a9858f782ea1eaca5758f585160a2427b58f38f661e6479558f1862e0edca6958ef8ac623c2c76c42f1a6163ae4278c7eb1d319143f958e78c4619b29ddc61f277544be30f912eb1cb1eac2e958e386c23e12c70c7072b0d637e413866eb1bb115469858db8c9e5132c22c41d23c123e636988f897f31fd4180481197f2204440f984490232fe44088be0adeb580c0f942c3ab7a04dc21396f505860d4aafbd7190f0657da408c81117c52fa618b8be8a2b720748ad56758a4249d48ae436da84e59d41b656538e221a122f0d4830e7e255c2f0890b18e524ce3c38d728eb31d6449994d0ab63103cad8965295172a2c1cf83a317752a2e545839b1535635e31087e6b1ab6144b4b51e584b64792c69c64b02d607ba3dbc62131a2443c3ef83e708521aac3db93eeb1a314bcbfd56b388161192422c02d10892dee5bd9188a627) (ReplayFast.packedGroup 6 0xb6205bc135037610ac29587c30c9a02dc5ff86ad0b0218a496e962f29f204acbae860533fa11fc0ed84f9015e02f4cee92690b9e23e425881ad33d60e641e483030a32182c50989b10ab627b228cc5690c6a40f433085191226423c63e45198cc2245448f88e7109e1464aa5840913f940f64d689a7135226c42b6840926251ab629580b70d5a46843d581350caa20d4cb4975899e726dc50c8a37207a27ca63ed19d13d11ab605b86ad29da46ca356c0b70a5619343e18655326a33ccd0d99690f421e9c8ef99b12c765e1c93386ad18fa18bc21581bb2a7e13dc8fe808f010e66ccabb5969b43e193408c85d10b12684a679c0b70a562ffc09a967919e618e4a8885690cc164d609a99338caa5d662bc95b18ad23c5aacfc7c3053a567aa9fc0c90e3a14faa88da03122946ce32a813522bb20d47964cf3935a56c44dc40b78caa14ac05b81bb0f8619342c086290c0a04d483e9597312e15dc9e8965115160f2c513856d1df1287633c84a68af728644db89f301ba54420b9c561145102de29580b70caa193421581bb026a15ec79687ab0f421e9c41a87f902e666c431794e92f0e608c661962a8af704d4679857a82e70f2c5458efa816f051c295842b026a195405b907d0aee05cc31790f7182a53a407b99b300ba01ac277857a82e760e432a8835136e468415d8439341102de50e817302ea5bd40b6852b08b61f0c21581bb038604d432a82ab0af654fcc9987a10f4e4574099960b23d6026c959840518760b641a199b1106a383c7ec8f6720c2009405b91b32eb1457621581bb297205041e58a8b22ba58ac7ec91df2c7620d2c99d6f51a0643dc41a553f82da19343e181bb0952170c2e584af326a56fc41a862f0c0a54fc3a0968332d267dc2834a1dadea64ca2bdc65520fa15ec50e8f16b44310ac2364cf38ba233ccbb45a1f82ce0574d095a1d95160f2c77c5a1b8e26683e9e49786b2d34d3c326996901865bd42f05969885606ec22d829d22a21f0cb2e862f181a683cabc99692b7d686637d80a90a0d683e3d087a73362608cabc962a9517683c5458bc4b42f56ac4045a0f9516683ad0ac17702de005ad07ca9307522edacfcd18f0e3524465dd8be10eea2f62295ca3920fa685483e99f91432683c32a99e30ef24b7421d86370a5653e409599fd08fe303405e99dd144e24445b587f10f261caca8985d3095e466ccd895988a5741f4cfc9a0f0a5664ec31b8135144e5dbc468890b289568563058a268a5710ac0eb852ab42766cc87b5a119a8627cad07ca1920fa60e409a843b0baa517ad06d73b140d682e1d08974ab6326cc4d595b1135168264d688dd9426281c2b088dcb40f15845114cf38ba64e842588cf3312d67f6cfe94f8aedf28644db89812ede2802d02c561144d67ae2158129273267aa9d0c5eb2741680e8498a3734032804a418a2cb3ff28b451b87751401425ea989229212d67f6a3296208987130c50f59fb8cf21b1c25384f2b3f3195441799f3826a3cb2abcc3f92af11c6e18b83968e2b1c6c38a8684b3e3499c2795999b3e6005ab3cc60d0c1228ba7f2d4573331371638d848f2c6530ee00d967891af371446b8c3b1fc95bd605e99f0a2bb457401884f28bc3115cb7a410d821a1782cfbc00d028167d624b98a2b3e747ac98559f1818654cacf7c03118191dae2c3876aa3fb00542c491fcb3db02f4cee4b2788122c9aceec16733b967ae0ed99b3817a66cacf4c1670b9e01840d459e7863a5762bb4c42b0bd61624c4b846d01860502a9dc0612ed114aea95864f20fa10ac0dd85810c52565c8ff92dd0a56479ca9d846d2f6a426c1fb80670c0a175ccf2c5070d0619fc3d859e390664fdacbbc64f08ae42640f7816d2c0556c61cd87752b614c0e4db857383f2267209ac13503f215cc4ce436984560da2128c251260637e22b9c573060a65da09ac135136d678659e87751641677e0ff8a18b3bb057400b45738ae62034a2899db903628dacecc81b1689675e4d381fd12e115ce09a857333a567564bc81fd1361674e4db955383fa26028c8c97303fa26a22b9d97720fa10ac09a86552a1a66448c890bd29da04a41e09399298e17ac2f480bd002e53dc0b381a700b6017c0308be50bae5f541f8831b29ae48042b989f3136e554c513519193e665dc8c89453147204d44db907d339e289a8c8d9772a1a28b451b8a010ad2520c4ab8135136e18e48c859d18ac228aa266c4cd2905673e22180dd285946464859190b38b057408d81aaa9ef005c61c94f6b2ef04d4bf2ca192f3307fc4db543f8c6a1584c31542b8962173a09ac1bd0c9e54acce2842b20fa04d422b829d213207bc07099712a66030cb4981d3312e00f42f782d9080a50fc9f84135b38a50ac09a56df902a562e40d8a3aa85764fca37864f3252260422681ef02da41f4558952b0caa5b7cac5942b061244e4cbb97e5141227b42b49798afcb15b450589f32f335f944e656df889a5a5421580e92c2e0034bda98c6ab17193c22681ef02da5a540de969323d6585c88098c70bde4acaa15c82b30ed04d609a8a1920ff081c4c04d49817a02b42f6989699e702f4b94452ba5ba33ca09ad51d07e26714b76952302c64bac5ff842b2a56193c6a4813507924d3ca7690bd0252531c2f580bd002e019c2eb96df05960d6a09ad52302c6671409a95232a56)) (q (ReplayFast.packedGroup 6 0x4d432a847b241a6654983816f2b614c36d1989cca41b1bb404b968096f31cc45bc4a21a41a4c324f5c569348e33e4d1b49af93d626bcbef8a20adbb5b745025a47934e68fea8b89f6b46f26eccb78a2ab46358ec37252a18f82526c31792a0b45f205455a59f1b45e174ab64da3f0dcd30c66188d70a5434a84cd854498c6a5122a80c81b156550ae2249166a41f535c64c920ea6fb068c0d0804333b94b9607695ab2a014afe88787e10c4e54a295ec2493461482e17f83929b8b1604b80812f023e0684a1586ac92675c04097811f29ee0044356416f8aee11cc23d8ab11b8a4b94076882b264624cc9d6816f2416017c9be85d2a41743542e986d5258667c20b7d3ad0e3a05bc90580c7092258cc95e90fc926715dc86a92bf09d624cc77a800b00ba5a5c9d252e58c9a1eacb2892e52332002cd1b52e58f561934cca839302ee24ca6e2c57708f63714415911b0aee1c7495f84e709c213ac98d8ef5059658ccb6490fca57f15dc31590d50e3a2dccb4082cb22de4b9496192be9b8b11cc23d864d04a2665427084eb263637141658ef4af0b1eac682493389d65e9c77a42619df63bccbc28261126569169d6911b31cb05a4c7249078f86241ad21d5290dcd37162e985cf1b8a1d8ad20c1911d9568fe25786c70ba549de2f49276b47b17ac2f485ceb4771934b2857a589ea13bc35091cc9de33bc4bd28ef8b4731a84960585da7a66172377c67d0ddd68de9d6911b02de174ad1aca69159632245ac5a33861202dad18c7ad072568be2c387b0b45b1604d149a27012568ae14f80acb45300d401885a6b44f0174030944cb44b18343078afab44712c40375a1fa4d6503c1c95a1d989616a2c57c4052a9648342e858a9836232ec279576d9eba59ceb398d9f04ba3dbab39c26731513bf677e976d04ce098479f4efdb15e3dc277acefd1dea098cb394ef59dd6096c77a5a139eba684c134825b1f19684e7e1825f1edd62cec598fd8b4234ee42e65a039e323be41318ef0a49349246b959f79df635cc1308ef2a6ef19e49bb59f38bfe552acccd08f12264392c7bd6330b99603e7358f290b223c12bc2cf2304c63bca448c1bf11215dd6306860b154d5db6c578d90aed30174b4857678b025da2aa5c5fd2eda10126a4c29f1a914f7e00d841f057a4f7a992ca0313ea28bc4dc899f253651c2572c41508262b92084c31502125e1219bc76d066d02de05b918990422862863c82110362f8205bc0b714310d46c5183512245134eccc8f32898f134c6e68ff90dca1b242634f4b8c9e058c2f04d3598e6441c8c44cf39a6a41e2621c627264923b6276803509e902de05b99f28683109486340b7816e195441941ad86ae5c7c8d440b7835a02dc09a8c42835b06b41a0865511da552a0b7c17702de1ab22bdc6550ad25d9a1a0c655026a0d0441980ed0baa3cd21a0c3412a9606b45ff857b199a04d4679457b97fe4e6409a8655106a43543c0876301d664cc08c86ad043a031c248808d1e950d06cf98655106604d4796954b016e62240d68655106a1c7486a857b0c9a54ac1a0935caedf0e84505574b936e684451c4c438ad2267462189b6aa9704d4a25c6550aee56c2927c6550aee15a479052098af240e287cc6d30d8e13d2875c49f0d565d2a3b1c7f50ec534663c299f498d316042e6806b24d12ca621d843516510d0622d87c3037a109493d9695068203921a4c3492aed2f9e36485d286830d0490448ed88ae0a740de84250f864d74acf961f01c60384b01980f018e0b6417b871d21f11eee31598228ec74c8c8ef41ad943204d45008409035a23b43b18915123e21c44279075164e0414505976f136e31141cc954a8ec702dc87541ad940231a4bba8581016e04d432a81bd0c9e23b43dd87c1085a189c3b186051a32512c48a891f10e2213c83a9539164e67dc0829a03015216a4a98816317ce493c283877909ba1b4c15087b1244e06b2a25c635311204d4a258a268f7723b450097750b0202dcc448c69026a63dc4898915123e4454438884f20ea54e459399f7020a680c06a970117ce12a4d0487bb1451682631a84fb0ac2155ac7bc635026a512c51b87bb8f76289a476c0b713391d8e3e097750b0206f432786270c0a13e421680b7026a4d743b180d517ce12a42b488ecaeeb04d405b8a01133a6824875d889026a41e281ed5bb2ddd1d8e9ae864f0b0206f43e18605015263dc22d927b2bba05b487587632b3d35063d583928f7758fc3dd970098d328646348565143d31a605b9889026a31a46a08a0098d326dc5008135016e267432a864f207a10b4bba81633426160431398db24d26424369935d293e5d3c6345a13826a198cd04c91510e25d0c5165775826a19542bc9774a07b622431a8661122a247c438903d109e54e42c08b2733ee6424d01d52b12e967dea4f8a0ab3d7182457859e1b3c22d12cd6c60d0c1e2b92570c60f0c122b82cccc4c51e2965a62fd981ab26b2f04b6e8bf4afd318dcbf4590982c6193cc84924eaeeb54acd0e575f8c1e182c5755759945a5d0c4ce56ddae862bf2a9fc915123e213ccd651eb892a13ca8d9c03524c140f643890933402267c5179743140531f60ae816733ba47acbba4c75837e5b724ffc035007e06a247cc987135226ccbaf89b88d5b666406080168a5731d44cc897b021227fa28cd3c128ea) (q (ReplayFast.packedGroup 6 0xacc77699d712e215b405b86371736274cc9f8815123a27d2524cc75002d176677685d914922ac406a8985016e33ec4b188af05c625ba524ca49304e0aca610c295088613ec39994c094931764d1786370bb202dc610896e8bb33bb42ec8d2d327e2924ac58eed0bb234b4524993f016e28ecc9c89e2949320545244d2d856634b477b48eb8c16242c47594a89def07f45a34d2d902a18dc15981fd016e30844d24657a9d21f0421081bb08925e2c44897808bb30acc77685d9130a3bb415986570bb268bc7768a4994922ac232bc5d90cae20542ec86571a5a673c51e4d2d83f229542ecc20315fa080c0fe8abf156203542ec4c218ada32e22ecc8150bb12e6e101898c95df080c4ce4a59b3a60aca524c0d5285921d64dc89a525c6247232bca4903f229622f3c63716ba1fb22ecd42d15f910060fe9828856727cc200880d1dda0acc2ee86070bb2182c30686570bce1fa4326918b2d7a2bbc3958ef71a5a2cea2f3c2b30c1602dc5cd8eed2ebe3bdc30585e717e10ace5138eed05661004ced96bd0c5e2e1c630899c85670acc51c47f3a99a02d4b6242b38566289a2f3cc2116710ace20087e91dda0acc2f3993f2dbd179ea1b89b68567260420087e9101a3bb4b6f80b713be2674211957b052a53340d9886f10ea21e48479089222a229c15989b70c9e18dc3df84fb0ac2179c2be87f28567267420b965914165df422489cd08fa0ecc159820b1401622e31796bc9def193c77b4aef8c1e181c57696bd15dd3bdec9f99292fb510062008a2699f364a45164401b40a10045c38ef7146d2e1e05b89de963f50b451c46ff8dfe141a58dc7070e162c6a561d19d158510062b0840095b3268405a89e28803622c58f8eed311602dc305993f15b218dc33089f30802244a56ccad9134231844f14ad995b231645c34b1f8c1618d4330891321122c7c67c8b1d29a22eca67cc60b19f265bc5a346ff8dfe1012c7cc62731f12c7e3999a3f163d63ce31a9466963f1cbc58f588b8ac23bb432a8825308f15dc81c535b922644549ad94489a6b080c69a57c9901e5f22bf4c8192fd160de40699a8a85b1114a1652878876648a840c8172101156e0ff855a9eef206c7bb4743902e1d0a5bdc20316f54976943925cabef10a4afb546b902e51aa804c1fb20115f1e3e197c6a237205cc1b4851903a2142648c81d1921121640e848486fb0df488d54498ac25122924d40924910426209810898770d3461d5579884a55e2bb5c4512ed5611609799a2af7718d4cb1579382ba5e4a161c3f905855e2e2249844ae9716c4c795741891a5eeab58c18f308d1ffe36687fe9277431c49d4b2988722ca2b28c0b71465561626e9902aa97016c9b1530188a24c023c7c6ab0f1d151e3208546855b1ef415653db88164f6aa42c40d29094b3e21c92ceaa8f2074aa3529383fa4a4aa99c269117d4e461349390828b10bc0a2542583765092a3fc60933694c9621b843b13ed483605b89da965b0e8c9064a97952e07f459647e3885254b43f14b2d8ada2cb2972c56117a92a5e2b08a9688c70ea42048462890b1c1cbc54483890a120c33b4bc7978e525c5c74b89a99a509c5c4520f886e5b6a906c40d2e811fce22287370fe615543c9947ea41754cc0f64f3596ba50a278ec1fd16653c6e78d8f1d0e8e3c6277bc63522090a9e28282a69ddb02dc1864e2b845200f401c8c0c9b8b00bccf74b8d8f0616b2572d35d106504d656a8ae5171902de05b8305026931f632696510f56482a4f5d54b120d26fe6a189e4935f27dc06e89ba92671f844db48f98d921732401c16f136d1f8606e89f282df46744f94135816e107c09a9a3302de51bc47c8d630fc2200ca86911b311203ac0769a4713d63334b6f95851ded200e3f080b7083e05bc47c8d6328de68cc09a920d01d603b4d2389eb199a5b7c7158f3505ba446c77b47e191f202dc0b7946f3466107c09a87c30c9a113c40388091006535c3d0879525ca19ec1509689126664b43c687e09267535c6b199db137e483cc45800f044e3bb247cc135016e05bca37880d2e9602dc0b7946f01d668cc09a864d104a23e4d2289af137e31f46e2893298fb113c32a85770ad25854b4586e70d46124c34f8c311de206942d549bf937e268cbef89ce935f26bc4e648f9816e2094227864d02de51bc0759a33083e04d44e689af348a512c83e9a032d161b9c351869d11f26654043808d09c61ab463e96b091f3209440683c111f24c94bef89f2b40704d405b9a3302de51bc41289cd135e6914a25844f0f8603ac20f847b2d023bd415e82cb010e023498586ad33ba22440d5561588f6680a4d7c6550dda15a42bc89af0dba3c62927ca372a4228020b7c16f026a493cb0a5a37889230a2401c64d2342200a927c16f346602dc20f81350caa333492785770ad24c34646864d089e4684403880928d24b943ca83cd2c560cf43f05615b3b63cb21bed3ad260a0df42e9530d902a28e2128c035094d05be09a9a33101a05bc12889cd0caa20ac05b930d260e4c54558953730ca622432f9a471226423c8448cfb233a26ea986c47b1df635cc13682671e463ba4351928484a34eb405b864d04a259443d586d12c2a174a906d88920fa60e20b7c13534664c344e680ed016e195423d920d33ee4c1c0b78f271c4a153478b530d816e4c34227864d3466) (ReplayFast.packedGroup 6 0x2fec66b436986de28640fe83df0f862e44227843d06d22bbc0dd9693136e194493d96952baa582cafd82bf318d0da620f844f03fa1f0c1b481bb28a628cc31983d90ca24d7493d969502fe03f4acf80e486d3107c22781fd0406182c519898f1322261c3198153062a15b40de865124f65a5432d817f122603f445c959f17360da41848988887b0f7c0fe843d15de06ecb499859136e0a7ccb3443d87be107c22781fd0c162e445779453146618cc1ec865123ce15b4a88865a87b3182c8c889b90ada50ecbb04369887a0da21b7d44107b20dbc1ef87c30c162e445038cb5135a06f422d865124f65a54aea997d2bb90dbe21283df0f862e44227836f037626ac328935d2d2649ecb4a95d5213657ecb5749ab8c1628cc319865f1226423c4d5830513e126ae77b89b686df0c145c883df135606f4227836f104a341c85f8d0286df2e441ef89ab0c1628cc319865f122a424c48988b92526054c89c83091a0660ac3c983a525ae0dba89cd1390ca2113c184847b305649ec9879994b057273cc708988a5272644c708a0c9357182c51986330cbe2454849817d13560544c1592929357261c4d598e102a626e4c15c8251d494a4e319860b252632d41e98c4d141951061ef87c307b25104c0ccc8f21815106a208a18ace30c5c22a83b52ce1087e10a87c3084a569414f8455062e06f4b15821f043a56dc0b595bf33f214d2b38d44f2a5a1ea4122915ea8830f6418b842507be11543e183b3090660ac0dd9671080a0a7cc0c876d32ce681430586330cbe24548499a0d288226e2c0cc4550f86109418b81bb080a0a7cb1583b32ce265b4c0c8ced00d2457ac15c3df07b20ecc241946907be10941d9860b0c66197c48a9093062e1f0cd06982b2b4a0af41aa876d288228dac15d82b130d6836319860b25263bdc1e98c4d13e90f661ec924f860a28623f9c8710fe50f665c883d91466286492783deb40b1954d01c8251b6f15a4c2343d989060f646db596782d649ea1ecc3df07b2182cd01524f8c1618ccd029967249d68165c88a33340726dccf7cef713e50f6632883d9104a64b409f852b1d2d0f6630586330cbe2454849887107b2263cc708a0287b354e44ce41c7836615fcb5281c702160f626dbc60b0c66197c48a88711b6e2eeacebc65f339f24544388abf284e2c82cdac6cd183d66a615191e0b2c70c0c5b0435787f20fac1ab5951b2a2569248ec79914150f961818b0087c70f8c1f24595972e24745f0450d912205021efc3df14710da61d2836887b316541ec850c87bf2e4451985690c6e182c32d8913222a42241ef8914a9031e64a4049e799f6279ac91d14d1415640ea1489f2b1e733b46828d5f00d2488cb794483972228ca07ac0f5090561ee1639a0e87bf1efc27d872f21c2516c2aa85b307be20fac17d82f178960a61018ae2b04f182cb6dc5611e6956be0fe8b40aa8354dc90d94e8aa5f05f46568ea0a50f45345924ef788864a4a73dc8cb2db537a6397963497230acc513480790422a6a17cc6272a8254f2159c2b3100e0be4406971126190be617c898087bb1c2c1ee42f98ac22e4477b880732420be25c8c807016e4a1c6f4952b1cf62e42943c2f9100e0acc32a935d1dee64844bf923f85ee341a77bc655016e15dc39292f5206137a617c88071bd23bdccb38a189def02dcae64de98caa15dc05b80d12af637a273dc63528ce245448f8871109e533477b8adc97232b4c5c8863528ce103473d42f98ac20be405b860b247e28e410386370cc2247c42789df08164a1c5c5c3a314152766205840913a90be62b0880705660be4cbb80b715de54dc4ef89d9327228ea4ecc637123a28da17cc569100e56bc17c993f0c16286c31b86611226422488a9a0d1716527a17cd5af100e182c15982f90c1628e431b8661122a21c4a66899c85f31f0405b89d913c618dc3308913122a4224438952f05f25cec4eb42f9837a527c0ba978b05f22f92bd8c577208157363928655181f4bd460755af8caa20acae6552f9316509c4ea523faa56201a73dc91f086a0e8cad747f3922a63ca1eec40b1cf60f743f94807900e260261aca79299a2912403c9d3100d2e1e40a8b46900f30d440680b705661954a97864d08b253c440387390e762e1c49d8145247d2e1e61a952f0caa15dc2b480b7170e676cc4580d11bd202d44ce56c5902a2ea2a97d30d186b274c61a54cf922a239ca974c35936e15a431c860b0cc2244c847919f123e213ca6780b7056630d450587ab2d8a31fc50c56c593b210e468b958113aa4c044de4c358c72182c3308913211e467c5c38c35220a28dcc45987b1321533e4e994ceacb310ecb6d54cfa99e63caac5c23d05212e2e3978b8aa99f26dca60c913211251f451c51e188a24782a54c987016a2692a24c43b168d50de317949b0ea61f8a91fc821172e31645714ef7886a5b6a6dbd53915c534b659a891d16210eae6db83ab247d33d6b9d8b0097170354a244b0fa84e53345874a59a84e53345c542b38566289a456c7331eed176621e88ac856727cc77685d90566670cc4580b714b22ac406a952b13be0a5467a8a0d087a15b431a84fb299d33d61598eed0bb202dcce1988b13be676cc9c49d383fa26da0b6c44f0c9a07bc0b68ab1037a1f0c211882528d233d44038bfb0f421014bd8830a8bb3289c2ec89f70bb2)))) (q (q (ReplayFast.packedGroup 6 0x7dc1174297862a0e6cbcb422f8c8a103440b872f2c6d08b6b6486ec81e71ccc2b184fb0e0e185c3de81b50c86110c995941311de23d41eb82970532239c849883f110a22cc60885172d9a079c17080270d2e1d74079822d045e19da626c3c320e1312618b93e0985b02bca634c2981ba66ba08ac56b0229308608e812d002d2f6e31790bd292a526c9f493f685f3160417c4a938f322a4a338c621105219c20e6c1050399087610e80168e1b1c345ed9496981b0a541b7c64506dd2f6ea83895497b313ec39798ee976f18eca7e4baf8e623212478c73109f6158c478436f8e6e0374855416d82da0dba478c0dd11e12a1e2b186431841297654383a114b92a1e52f83a7150d2eb630e85a897370fac15195ee972b5ea4c564b938c321c2c05a94cd282230425c4c42d0e321a7c3f34b5387a247841e74b31ae962a4a58bc29d08a2679a58ac7330e5e2a12588c4f70d9213ba44fc89f2a852c3e0788c5c95ef06ec215959e95df10e48d64a59b36621da3dac61709091ddeaf197030f6a1d7c3b39899080a0b0439146998d321dda51fc7090562201691a8dde8fe7613cb8e817a8e2718dc220879907a6176c6844079ae321e0c37c835500f244f237ac6270f065c8a2dec569199516ee4b2890b0ad2196a28ec0db16710f4e8a681532901087e20e8c28838f289c06dc0db1042036c406821f0a3a071c58896e52b11071e28e80db17222c442dd9829101a2b8c2b6860b07a618cc32e8913122a21c447b8b89299a071c48d8b928b772c4428e821f01b62e442b6982915c62034305958928c2189c5ed86330cba244c48a887111ee071c5ec451d843e06f406d880d089a2c443e084230a3a61dca28949b27ee53a487b95370d4a484c39181eb0df210141ba8cc28a3b2bbc5c88b110fe6087c1b78651325a182cb2886330ada19744ce891511ee21c448981c71459100640a8afc87bf15a432e421f8fe6087c58883df1e3a1fcc10f8b1107be2ccc3f9821f16220f7c06d880d29364fdc3528703085e06ec3e1860b172218e420087230df21bd42b68bdb02a2197443d8913122a10cc221908f11f6239c402840503c21e4c06a85bb0bca14740578c0d19860e141808bb088031fcc10f8b1107be036c406860b172215b4a4d871327ee1a9421781bb17b6054443d8433088610fc5d88bc5053a45c439d92a087bf274c4db8b9101b62034519860b0c5e5adc31885690cba2454473891311f6423c32a8577089e526c9fb86a50e0610bc0dd87c302a207841ef87230df21bd42028cd10f2616ec2de85e50a3a02bc6068343070e154c76743df946618bcb5b86310cba244c84783050fc207821e9cc591729087e3f98b11043e28fc59980db101a182c5c8856d15c618e45ed81510cba30b443d891507a621c4b528bbb12362f6210fc40101b620345c883df14b22afc2b6860b15ee18cc32e8913122a21c447b8b0f299a071c10f4af798b22c5a52ccb9101b60f7c305863915ee05442b6865d10f624541e98871133a203430594cd14b25a9448d8b9c95ef2e4406d83df1746316457b43df901a182c1ef8b410c6615b432e8913122a21c447b8b1512362afc0e38b3c962b182c31999cf0cb90f7ea348399101a182c31c965102a215b432e887b122a0f4c221843f10e20f7c58a891b15ba066c5e54b1595ba30b45db43df87660c141ef4b11b3b6036a3f9d30d01b51d060a889b683b7582c0ed43df975a509c56b43698c66197a06dc3df01b62c44c908369040e182c5c88a330c66197c489908f30c226da1f2c3b52d2d0b7eb81988481b7036c4ce421f92362c5206dc36901b62e4410f8c49122a21c410394cd13bd087e10387f31745036e3058b9107be0da45888a33040e18cc32f891f109e1f0c06d958105be06f422d865107ca087c56b927b2d2a65f210fc1bd0c16081c319865f123e213c48a88f710e2244c3e1840d038e595c10f90c132c5087e103860b0cbe24544389543020a247c427840d2cae2ebc22d81bd085a0c5c10f962b06b659c43c18b5287cb2e441b48a3301b618cc3a083e515ad1d065c88369146618cc06d874107cb182c103865f123e213cac0856d060668d216fc60b17220f7c1b48a33040e18cc32f891f109e56042b680db1226423cc30865505be2afc2069657134e0f943e190c10aee323216fc60b040e675a06dc60b040e18cc32f8913123e213c48c8937222a22ac21b95810ad213ec9898733335e41bc63b906d07ae155406d86892f3a0b7a588cb9107be0da4519860b0c66081c32f8913211e61845888b4508be195441a80d30e564d6a588ca330c66081c54bc40f18991d06103860b0cbe2454438942717591b46ad587410da234124bfc65108b6583c9ae4875abba0a7cc2c95d48b2b0ecc9bf443d860a03aa1b4c3df0caa0da421e8875152e1654c90897e8b2b21d45c88369152e28cc2b086330b292a5e1ef8b9106de1c9497a85690caa15dc8184875887a0da443a8a3f152e43dc0578b9103fa2cc43198b110c1615a438594cf0cb52a5e5c8843d03fa0da443a8b310c662a5c696487587be07f432a8875104a4b8cc234875972256bc31981fd10e91fce3f994cc93e3054475049ab862e04dcade9219076a57da45cc63932c110f61b48a1907be1954d0183d98ada57321b7c65108b65a5493d935d037a1f0c2118d0728d2) (q (ReplayFast.packedGroup 6 0x722378cc2103611546227882529ad0f861db81690f5a0e4c36b85d283c315fc0a8860903fa18e40da85690cba21ec489891507c2423c47d883f0aa20782127c24f17c91a563068d0e841b1f2410a82590556142438e8f251dd21a54106888b125e1c3c37886f30f7659c479386cf02fa1fd47bbd3b31e1535264b087991092151a479c72f1eed05b60b689f291631a04b9f416d82da2802170d61324f6056422d86512d2a4d743e181bd12fe5ba42028a21333908c611882e08e1b66446a4932f26a117663b48320888b5ba4c56422bb2aa4d84adf416d82da111422d8bff0bb21c34b0994d706124d744068a330c66035450589cd045615a439982e111e622c269cc70306812f0e1e18bc29a6b24548f145d9888a05b4386845b29ae4d7406a903d2c261944b0c880d288242144ef85d9146d21d669c85548dfb086cc06416d8e1a1114328845b037a05b405b887482db4d6c328845b0f8606f40b6935d24f625fcaee978b015257545c88d751a6a5084a2082030df951064cf88ad13151bf640686fc9a6b116c69a5427aff22732a10c983282722b44b746fdb112277c4ce84170c6a197c48a88712d4a28b2368c6d10dfa5e2a9adc41d0ca2116c3e181bd26ba4f9493d969512fe5dccbc5817ea1eb27747bb8a2ea10b283445689d6985f15bcc60470d8e1a28625e3d39716e515462a88c2e8a8f183c0d9857f0a8e153a222d35b0e1a111450c8a390c1e1134a6b946f146618cc4068b658b7633ea2a3c5470b6d11165b2844491e7242c47990850cb52f0e3c19719059a59325b2c99d089a42f42f4961890231e642b485e6888b1954222881129da2b8a222cae317c604a4ab585e9216653b49c197ed0c6e11145e180b725ca60bc5b24bc3825255ac2f490b329da4e0ca6386372fda4b9487a95231466196c48989152112424c8a68bc7178550463cc8adca7c310a45ba536d889a5cba9adc70d26b6260451c899d26da28640e3993f2bea28cc07680650f661cdc9f0536d94324db44c053e5a71a2e429f0c91d20b5019622683b300ca546a9b6c1c70caa20ac9b6899ca737267c158898aa71b18b49a9956303b14db6226907d1a6b52dc1854bf7838e2a6a5d5c6012d8d2e86101887121262e845fb8cef17552e86307841b1a6a1f4c3848ba0998b424c438841b19ba5a643e980af020a1c0c662535ba61a28e439b8981088a183c101945ea6ab071cd1753018ada5fa2971c499092e6502807c635081a0814307900e8e6318dc398870b2989463ea668a76a0d31ccc8345165840a3da2872c45b293e68ecb2d87ab02ea1c6c1da918e9c5718ac38e8e2a9f430814c2b4ab7838e2ada7bac7990ad2153a14fc29f26151c364f98a0110421c347ba94ed21ca671c7d050e59eea53b4ce394ed311260b431a900f8ad24c4a7bac45f0caa3dd41039535324203b441989850e6e41727bacf75201d431e0e389809eeb02dc22f81bd0caa3dd4796500f88be0c327d0c0b7146618cca7684371ed226727bad00f1eea20ca5bac80d2dc6562258fc60f33d51c3622f90c71f421c345ba9383298e42f4b7680bd0bd24cbcb7581ed01aa2c7c5134b75816e28cc319845f218e10dc51b89810c1a103c5ba470d88be431c8729383298e02bc38650f5add2484a872d7d308be431c21b8a371302183431a8b748e1b28dc4ef870d144d3e86ce38a3708be431c21b840f08d22344485899d0c6a43925d3cba728fe2fca7bac65110eb21d493d49038f32453448190c89ed7459c2c64f698c1e5d927a6c20712e50ab6208844305590c9e21c832697f706f43e1845b01a6340c9ae8bfb24f53d1622194589cf7186c3de8e7b0a7a5d4cb564c8b8c4a6462450d2910cf243d2192c15b2ea90ad630d94e4855b0a5438487bd056a0c9415693e4864f07ec64542b58f7a228419396f90569365e29f9165092e647a6c3cd971b0e3dac1328f449dff0fa49aa4e7d87d2040a6eec00f0016060a6d2cda51dfe064c73e4bfb97f65eb26cbcddd04be09ac6cb4ddd9f4209746ee4f439e9a3d0c134825b1f393d0e7b482631e853d367ed8f4d04be3dd296bc28b07a14abec388dc2a52700fc25152359ba241241328f96a40f01ac0bd4c67849e0e321a5c5f10bf2481c633424d8c5e5e1cc11834b0f52093499a5219801604ea38cc7190efe5e1a905c619273548160d7834b035123c622388f0a3cf01a40d751ad99864e028c8c3e926d9047e18e811f28b93ae6327920a9b4f1d4c7b14d679b4e06640c78d669b4f369c0c68eb8a27b0ecc18b98330dce55b43638d04a27358ec8e650bf888e05543cc920529bd395e20b8e56a0df5a946c5973aa0db47b4c2695baa07b4abc9ae4f1d8c564c041da8c8d19966152696cd2d329e1c4438b87792b7645c2767c7832c7d38ae214938c999710a422c8781199534b6ad4994f32ae1dfc39d91709a1334243888717207a477c3bd96009a1318acc2a95a90f761e0439d96ee99af1dfccfa4ccb8ef6332cadd915f19570a94124952c8ff756cc31587c10e721cec65595bb2f96466c2c191f30ff661042d683fb06e1332e3158cab054a56da646c7110e2e56da17dc40505f60e5a62ec7170f75316614a920f119e5caa5dbc42f0c5e528471548b3b212548a442c017224e63e23aec4fb176d19de3df857f2842537a1ebc43b2f350a663eb96ca845f) (ReplayFast.packedGroup 6 0x1bd438183f906021cac63b49c784c247a44e74261959a5eec5624181ab6211ec9a882ff0b621954191820d142e15e418281bd03025e2c17582e522ee33520c0d35d083a4c3c0c095f5220601ac29884f326de33520c0d30f1ae6026477d9721235265940c0826112d9235e66e986b13c10bfe2418a332ca22acc191820d0caa2bb45758ab1160e15a417f8b2b2dbe3c8217fc0e101c62bd441590e5166a4fb418380970dda0bfc46b9615138d2cd62c081bd0c4a241c28092e2960f0c8c106841d27ca2cd45958569160d2cd620e93e5101a2cbe2b48663122a21c484989812736277c1588cef145d2bae5768ab3083a4f94b288323041a19542af8ab101c2038c2bc8af515d62c1c595c2f729952c1eb6f8663122a21c484989812736277c31a8ba119de1cbc87a4af5ae022aec57a4aeb86460834183841d27ca2034191820d0abe2bac58342ff85fe5914af54b07960e29a258ecb7f2f762d32583c9cf13962dec4c44aed95da56c257ac125002d1eee3dd87170d092bb65768ab195622aca576cab332564c3432a85791d9e2accb288f2d0abe10749f28323041a198c48a8871060e042c575c47b15d30bbc1304ac9b3e2173a085d825159625b4564810b16f92b2656581c9082e2d3a44bc89704752b06035822a957b0a8c9854ab394661954559883512763cb255dc5812e292ace191820d172210a45ba8d090caa28a2552c457269e5454b01970703e52a760b699d30419293e4818974948f19f433c87b893e3519c552420d841a2602472c5690c6619843068ab289af56544ba434398aa3592106c343101a083420e9a3709ad147620e9a3689af05b415985b102fa08341a189f10a3a2394cec84d7170d23962d8952e86870acc10689f302da10742d889b70886054477b85db1a7a1e4c4728449062e0ecc1a18ced1a0a357c034817b037e0d4c48cc01b332e09bcb7948e5936e16c40be8ef70c1e1834472891912362094acb84431a36220c4b28ef70c1e33ec57e4919ab2e2bea472c4431a36220c4b28ef70c1218340a88edd17e62094b2f8bf48e272c943898b4690370ac458c47f79d4a11ec74f46d1904a246a2b7c1bb062e1f0c3d187f72faa582430244d7889e1f0c20e862b104a0d2ca6c86d1191a3342106c2b313e605b4186820d09ae206c2b788e514aa10dc31986951ed2291a472c56f1036565c2ad84370c662cfc6278a568adf293cbef8a9c89af195449d84d715d2156c3198eed06d2247c427843722b63da456044d7838e2ba4cd68ef706d22cd455d8915123262f420d88712126239459781c903961f4c3e88105015e1c0c3b695e12e262c0c23f848d165615bc03b86dd09ad2ae65279595151d08360b689f3041a201c5d18a54841b0c3415985b113e605b432a8ae9038e645c66690d51c560834406876d1572110c77b8d1b0c1e1824570908f1592232cac04ab9957a0da448a891f10e223dc4278aeb2b022ae4b538b0695d72aecb4f8b2e95d341f40e3481b9042206c54e4a878caa5624514c8331e59262e0e3946715411006319865f0576247c0aa884f151e0f6663f8a708687041422186330b623bdc0a885db1dde34f41cc87932762617c8af42b394662c744f9816d06860f6451481f90886142415980b715d21004a768a86880310044c5873113412ba64ce850905660f04a348a87a98e02bc05b8a871286277a543c0b7150e2782514c50905660f0405b8a2915d251a4cec89b9130e63844aa89a5114e395a574cb870ada61944d28cb9137528a628482b3298e02bca7680b723390f6658e834313e60f6457480b733b628a428482b329da1004b62929b299928a628482b3102b20345b843d9868627cc0b683d9016e261c63089a487b30d0c28482b329da594428483d886872c744f9908506862bb40fc8a29101a535c227881527061002514c1f915ea2eac57594ed14512eae9c181f9016e2684606898a95eb07e41e0946915ea28a65148997241a30b44a14af5878251a40fc9383016e5102576cb1d15da2ba240ac81514552bb6513930d0c9a3e8cced4ae9868642144f98bab15ea33cc5768c4315d12bd64f9908506862eac57a80b7186d31ce3848c84986f5104221863901ba66640f24af5963a42141a189f3175630dc6218af519e530de4f9864d1f4602dca208c0f8c7266640b74bab816e4e0ca7687250caa2e7e2b48c0e8687421458e89f302da0d0a1b7c9f308861f84aa64343816e0d0c5cf81fd12de261414a881506dd2e7e5d1930d068702dc5c886550c9a3e8c1a181fd133625bc92c898286872e443268b9f089e1f0c20e80b70caa03ac06e8c371aea2eac1a185692c8d0d0eb8083432c7d2e7e5c8864d1f46676c63980b7172219347d199db173d4d6e4b78cb513ad31ce3068cf2973f110c31c80dd03ca423c4898c731b262e7a92cd103015e250a8cec9b9134a250e14a8943056146560e38aa28e1f106c31c954d0576197c883870e9a8749649074af58c1e18246a18af4a10b05b44db4eed8c1a183c5604abd8c1e182455e4a53838e294a687ca3d149a235452b4b3f8c1a182459f4baf8e1210645d740f381ba03ca54cc1c715312e8e8ce85692a312e66304919508162e8a58eceed14652c3e40d8b98925f15b44f6487ba17a17bc09481bb078210742248317332e4dfa41fcb1d03fe2ec2387c04f161e))) (q (ReplayFast.packedGroup 6 0x3c8cb028ee907320ed412f87a3149501e62418071150e0f640e38323041a2c1c319865300f20e645fb846b11a2242c4f840798f060c5c22884290dea01e45f4971f047a0f9437e81c107fe353484d83008ca701c42418b070c66071c5988a8707b2042c191820d0cbe323c48a88710ca601e41cc87a280f30c5c3e084292282478422882e5302257c43c080788f4718cc0e38a7917ee11ac20588d12186242c304898a88032e440e38a5315322aac31c843917310f66241807102160f64038810b2b2e10021ecc1c716622c1c3198a550cbe244c48f908f109e2ae4aca83d88803071c3d18a553072100421c843f151d1e8e0e38b9114a62a64555863916462e62241c4290f8201c45c8810b064608341838483062e0ecc37a8c8f2f162ba41518d5f2e42033c87b44838906071c3d1882515d51e8e32a8db68cc72e448ca918f1485194e5288a3d299a2932038c07133b601c44068323041a10a48c2862b0e221f8c33195890e763c9cc4286c70ca5198e3158071101a10a48c28323041a1c443f1819d08960c1c986873b2d123c9c329c74b1e450a968858b7b2cc90a6618b841d31e509b639d87a71bf1067633c867b18b901c6796810b04da0c8c10682a50caa01c441a8653062101c61368a330c660a943e180712b2e042c191820d083a0c1c368847b0632067418b913d0532198c6478ae88cc705ec123805d2d010a66b1189c7238d06760be819d0cc60a645ba87f68533198c0a882988e53578c390466391ca244c48a908f2126135c68742998c663bb432f89152126206c4dc426d86460834152845900e218942c7810b0caa1604684864d106a0c1c394847b1a32284477d968d1dd209b47918269098212344228f0484db1bb404b86550af215a477c86631e3235c4489891504da0a62152c2a51e5915be8ec97ae85ff05f46238aea854b1954415807105fe0c8c1068307021611ec37a83170ade0a94519456f8caa20ac191820d05fe0c1c76785790ad2025c3768ef91e3235c413689cc80e33cb432a810b00e20c8c106856f060e20d468486539e3a05f47508653146515be0858323041a01c422c87c306221074412847b165e06ec316956b03b206043dd8a3310da0c5c89e8ae9311e236402e806b0f461ea42b799330a4a6122436c17d0ca63a823ddc31102160c8c10687290c6a59e44db935b0f7632d42b498c113051eeebdd8a0c8e5368ec17897848ca726dc0a8897c833b18ccb11819d0cbd0a66847909315fe18e45c340718caa01c451441818c5a1ca4b9440719e5a1eec1d98317021601c432a8653083a0c8c1068a1710560c1c14c8c8f15d2357cb9081810ad2440c2928f168f7701c4519810b054b05f47508cad15d5092e177824732e901c67968323041a0c1c0858655142e20ac23d862b00e20bbc17b97a9054a5b045c68b7330d215a45bf8663033b244c8478b8680e31954415862b08f6285c191820d060e042c57a81bb2e0e53a4b948105033a2dfc038419d8896107417882e704961eea038cb0b00e215a43318913122e6194847908910da2e1c5a68b7503392e1e4b689c3233e268a585c56916152dc65e396809617198ccfb8913211e422458589c3292225b257ac655105618ac23d8a1706460834183810b16fe15a45b88af5170e0bc498a82a5171a491c94186cb30452e36a6182250cf2608a5c3c44b083a67dcb98813d2de60fe4180936f21ce089477a4b7f8c560c1c18b97230f021dec5bf82f119552dfe18b844b083a34143d68c8f26f52dc6005856924b62bd45b8910b04aa2dee36a85d296eb0e945054b71b3ee00cc77887871de91eee8a882a50f752c2e67a8b0c95ff2c2c1588afe969b25aca3e898495eb198c8838af4967f14dc16c4b358e0e3042598c60f0c16290203cc7c1085201e42024b2ba71e245209cc49902722f7cb894b07838e2e448ca8a9914860f7453b4ab7838e2adc53e4aa794e62a9c46a8a40956f071c5549105156d132e265901895eb26f44e5898919de25b2576d8332bfd2a4e2d887b320c62a4c55a4aeb96622ad2572cecb0b6a403217fcd1d105d042e0858f2d02160bfc2d88323041a2b9420e930d1567115c0de80d31a060bac55941c9882e183c0e44ae9862e10748a08be495cb1954403893b27c2071a044c23f011201ba566c655098215949044ac58dc21b8c3424ab38e76307a486d09310e2622446b939a835b194422b81bd2132243493d80e105d25694cbd4079885201e40d641818c5e4bfcbc3410ba896195450b82ff0b620c8c1068457037a042c41a88330852060478e8ab301c2038c17497eb013249ea559c65515c9060641a84291066285c0de935d05d22d4c0c04ab18ad2198a0c0d27b01c603842148457037a65f4afa8ab1013205fc18c8180956318ac18b8ccb2e450606afd97208217195450b880d0646083422b81bd083a2ac40c080e101c60ba423d8305060e5fac0f7927b2bea17cc2f4882b021604e424c8b8c82170c8c10685691e2e198c574891510e2042a558c655142e0bfc2d88323041a115c0de818101c2038c174841d2fd65e2c04c418186460834183818093c3400c2da8ebe830311ec9a88323041a0c140c0865513c20c5c37a882b0ca25aea4f0d5b105fe16c4191820d060a10740c0831902fe01a4acb985b101a115c32a855f2d764d742fa882b2ee2) (q (ReplayFast.packedGroup 6 0x423c438884f0206483c56d807930d602cc004410380e20794697872702062b3a126c32300e20794368950d0e4e03c44f982b33112110c15d815516f2283a0f2c32301e205b40f289b68437483c4ef41e580e20794120962d15e5079619180f102da086c0f2807129da2afa10dc1e501e227cc038821b29da09043048ae11a862b42120c0f106dd086e07881e500e253b42a88b1f06460acc4f984430436112418b8071078218cc0b6865f1226423c9ff8ac284372c7c15d815515b9040e19180f1056627cc221860f0205079619180f102da26dc0788c0e82070aec0aa89d681e3040c241404f88822f62004c1e503c6013c0788008834f09340f1410380e20984081826d0caa0c1c41a98130af5040e038826d04c20f0c8b087830262069c32e95bd2c9a5434b8c891b02061954419906d04de4374bf191f0834f09b4b8c891b0f0618e403881310caa09841e191612c9a0d5c1f8821b1562244c120908f08be10e4839883303ca051c83680d5034e09d4180424184c209b403883c30f065934098835722c20fc418d821b188628cc39397191226423caca86630e221a141209751141e1b44503466384da246c48a887104c2195433186d13005198e18388328cbb0f0c10d950884db09b403894ed13be197424144d78c1e135a32ec6630cba2bc4304840b2185198e32e84170c1e430a32ec261060e2862329d8eb123d119e04781ae84c309b403894ed00e2098413687c10852119c0819889136e18e432f8913122a423c4388485146626744ef94cd144e342426bd51714711216aca8a0a88cf0c5c1db846684db09b403893830e4a0abe97a8f2484db62241368071143210741e084830c72197c48a891f146e2674c44887111ae424c0da87bd083647a4ac38313062e277c15788c7087e282a233c2e52e1909b61369597090610e431c8695174d09b656a98892186120a130c07104da0f0450c84830c7201c424294ed04da0e6421c89df08160984233448580e209b41db83c10732040c2428129217a4e0c0d48607028e26dc46e86392fa64b3a242c48300e209b41e08399143218e456a981504c34b3c466814710e206a408282608907040c4db42df80765192136c10300e2195413681af0362047409689cd1e5a20ac3e0842905ca0b7c0b38b7104aa19e436595fd248d09b6136946906210b9618b96a107ca3082136c071036204b408e90b5035e040c188841d05ca273422c82df0c9a09b40b3825533290b7e0c182df00d22f1a172c071062e5a843e183e518420c5c20e96d108a25f54b06915f05ca1a0ca1582f10bf262fa1f2c1c133510bfea639383309e5c740c142dfa48e5a04034818304aa003c9ce4261a0ea2672081c07102060f94ae484570f8609840de935d01c20b7c214831101160ba4bf542df84c201c41f282df05fe1006045831085bf040c1f295c900e20384610865504c20b0c32884572f561004af2808b2bc60b7c889827f06b10f9603883e507861006130831087ff60ec60b43e5820601c41b4935c87b30344056436981c2038c37842c3906a340a081c45700e20b0c18b81611a3e0edcb5092250492547485995250be6038461081a7020664c401992d506b10d061518c2085ff4e647a542dfac4e4cbc00b80852a890b0e22b80712a3a0a62130c07107823384038946f08ae28cc20e83c1060e06f41618651312240f49ae927b05ee0ba417781472b7e1e4c60f95e32e061b1c390826103ae444cb6742618caa2e7c007800d00e2535c1e086550ad20b7c1309615332a30e42bc42df8c1e01c409686330cc228dc4898915083623ec84987d121921db46628359163a00cccca42c380e251bc14cca33041b282cba58a3882174224a81407186460834038813d02160c14403410b80e20c8c106865505864844c0c8071021604f405b817d12fa3a8209ec2c3027a01c40e3880d0caa333449d413d80e20c8c10682990f86606432a813d22ba0b0e0388323060a083209ec07105321f0c191820d08b2587c0e38425053a042c63d99170e3a34241a0998902fa04f4647830316a648f214cc1c700e21094191820d053a042c32a829910560c141619651016e484417f8c9923c10b0e32a8323041a042c03881c7053220ac1828425053a59449088c9923c21c4a14cc3051c5509368488c7e80f32b6c0e48b8e80e3042c0388079038e5404bba824d06d2245448f9093109e0b7c14c897718fe29ec2428a72853301c403c81c72a025dd4085824d06d224548498913211e0b7caca83d9062e0c8c10684510c660ecc9ff8299156e15b4554429980e201e40e395012eea042c1268369122a424c489908f05be56541ec83b307ca109c0dd831711f62e44191820d1b060c1c15182c3227a0a64bea879330ba582ca43814727f201ac86484f330762a7a1f2c07900e2071ca809775021609341b48915212621c461a8aa687b32a44538949715290b7e5288a57292e2932126c1c71722294c5518a7711722ab203cc0710646083403c880d049a0b7c0e3880685bf112c10f424d80e201e49aa8b91101a042c191820d049a50dca4682de849b071c5988a550c7215a432e8913122a423c43884d70cc501e621487c100e2042c191820d038e120c1ec8451062e2a1c03c81bb2b2e54dca7491e111b23cb420081210546005c123824d1de649c4391963b0d52) (ReplayFast.packedGroup 6 0x9f6032949525ea543432a88310e4a6744bd8426183ca03444ce89df03ca15a451386550aee02d43858e030ea644ec2ea8e04848b2b6451541e580ca0794a86819d0619086e204908283cb0a54226899d0c1e16c403281bd0caa07940b090b32a4a17d451c82612dd20c2c9169771254e09141dd882b2676086c1f4839104fa0e32122c3bb08461c5c38891670d0a09141c98793022909868598161023e5494c9880e304c107960f28a0a852b1954ce48a2883cb267430781e484df140c3e081bd2132585c053926d2ee109b689396fe84c300342f98c8a8437668423e420da8822b5a0d6c39d06d50606204818080cb01940d68bff146618ccc908655041a5f6c10d826d17d609844ab890b340e196a136d92117e50986a4b8b9c8437195403281ad041a648410d420da4f6056422d86512d2a2ffcc9087c3037a18b40ce9607018a181488094bb058506b60d68a2c8167067405941ad835a083451c86370c1227ccb6d8a26841b06b4106821b8436090651b943f144d086e00489d513fa64e4501420d80ca06b400480b283d327cc2668a36835b019451c819d0ad218dc3048f3513e50676bc8819d02b265fc997419d88ae64c40f7811b125a17cc73e40b388ae06f43e094e90c5e5e3c21795ef054607a42024065945a06740d6899d016601940b6974310e2233410d89f280cb26740ce806526ba02cc0b1821f2e8621c44668b2708d60e6463e8a0a833b02cc51991e3122a21c4004899d2e862802032ca2d0166067412080652e8621c448a91e3146606b6a378a1880cb08340b6826d04c201940b09525035a1e4c31b8a3323c644242a3426d801251bc4fd4065801201945194261801227ea106c20d28de286a106c009041a21c448a91e3146509060ce8a39087618dc8b2421f80122802106d743140906760ce80b30c1226845bc898c84130ef4a7d419d92a228cc30480b3001208340ce8ae30c1218d432f81612a4a15fc48988fb211208240d687930fda5f442a4854e835b0eec0d642098c1218d432f891510e264d20d6c2ef0725067656980b30c6a197c48f884f2cb228e20c0c39b07ad05fea4c894c8207504457e40b3963e28b44ce80b3040a2ffc5198a19207a15fc319817f0012040c2b4943a82ff044439f8a3680cb18cc502806513f102ce0598a2c822b15a439785e68207280c46a89d481672674ce680b30ad251bc51986330cb6244c844810302c20eeca9282ef07261e4c8708a388167267405999cc820728e4ab389f2816751bc08a8a3280cb35248a64009801202cc30786090c16040c0bf80650302565c4bd81fd1365060600480b30c1e1824305810302fe0194652417f838e2904acb8aa080cb02cc03295973111019608180090166182430686073112109c236817f145e06041918a9d02425454c98806900ca2a94b36830726da0674afe82611395040e0598607217a6222059c10301660024863817faa6a565c1918a9d2fb250940c08aa52a2a18c4328801301c6546c5199931028e05fc4bb8a1b140e5b4c50a417f840e25ec5278984827304b404681b08167040c18681030166195409c845902fe109ca768835136e5474559417f8012543c188935d3122022c1e183688273040c32a8833027253b49c187250ad215dc97a90408273040c004950f02720edc67041398012040ca8784572a3a0824519410380120c8c0818a9d027210740bf87c333864f940d6417f848204e4081841d27ca28cc0048323153a0c1cb87865502fe20ac10f9877152637640e38193031a57d474b8edd00d20d1cc3f89cc82ff10749f28323153a0c1cb8787c126da53a4a9b90f7024264c4ca8817f2cd201a40ce95fd139a098623d8efc8483002408199c282730024ce98103883a0c8c1e08241020611340b683072d3a0c8c0b68ce12a3a1f2432a882b0ca24d74c4882f72b7e41dcaf187210ad2578c09687c9146618cc4ef826108321f2432d8915212661b43e9876d02726322130c32302da444c1ac93f506d1093620c987c84830f041918103089a05b4a8e8a3319c20824a348a368413282c0f2ca390baa204208aca0b1eea28e2081c0b3136d03d60aa857f0f7a18e40da856d0e0e196c4758905122624544ab84ff09fa423c47d88e7297a470ca0e90c90b72045428d83d50ede210c3cd805301e902ce00481ff1432077405999d3001102ce05981e52b2e28b2059c10307821074059858f03ca06ec0948209062e31246c1937f2faa09bc99a420983ca4e0c09498c72e3a02bc08180b325ea1c940dd858f089e0f043e1824113be10643e98955114e0adc10482b906b25f9c20e8293052a10144f9830712820954b828f43139909060598a368207040ccef8008820702cc0f2800903ba040cce9421f889620ac10f4103864619540048103056616c40ee81030252631c9c19215083a20ac39292f51ac6396c17f8ee283cb15cc004410387821074183882b0f9d03c62279469104a0f04b978ca481af055448140b38012554c00494ed0ae501e639787588013002419180f12109002603881e51a5e0024d1282408013002403881e51a5e0934b8c87030f0610a407889f3088606d409885df0c1e2b8c5698295241e102c62c88cb11860824b304009864601c40f28d2f049a1c9c07889f30886163c1598633030a553432f82bb01ae244c48a891f02aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156a263c42127190d2e1f6834a893b06fc58b413d830a04f2242c3231539040608085d8853f030414f40db8a12036a0e3c185038d120e40c8c3e888714b4b3a44178c52425a208c82126250f560dd92a085770fe4b7d426d837e47f2122c1bf279d072636999fa836f190435f406590461eda014c0290d31010e4ef826d082207e40db8043146e224c5134043808606dc136841103f2183c31c82bb2a1a19542bb85690cc2244c48a908910e261aca3e8245104a01920dbc3d5036e010c246826d082207e430786390576543400485690cc22454438890d039202bc082826f224a57021eac41104da010c31281f90c1e0aeca8b8d9320f228e44f989132d7a2094696908f090a28ca0dbca1f04da10440fc8639185e28dc1368411082e183c02182bb0012189c22183c514021274c96993d104a06dc2b4877f09063d747e6832b07a91276136849d0821110e02186270576108c00494a314021bb41368443082112760fc84d6888707e422189cc890748bc13f84c688230aec021950d13390bfe61c90a3002d010e4ef8a2d05fe087c3ba80090576010c241826d0c7210443c586550e121274392856918451276210862d2f22440c23680af017e046c51f801733ba51544e64411946628043e39863161e04149a998c70c5a02bc4a18a3f125e0c1c4e442ff808628da125ca2b28f227b2121c0af1286269a021c0090576120c02194e921ee26dc500811b04960bfc1e29469078a104431c81b5147227cc223873119a6289c1898315018a282c0b2844904850bfe185824b80120aec17f84830caa0c1c12590f729d218bc4129469327a526c0d295292bae572cca384f684970aec241800905fe010c4db8a01176e0c1c87b94e9023654dc1258a33015e27341058f6708f653dc05f849c84970c1c87b80af29d2046ca9b89cd1472035c50583bb0496127651385690e1623ac4548dde84970314ca5824b2f8265346bd448384da087c2b9899d0c1251c4438891520f1110e10586dd1dd50bfe50f80430012110c4db8a010c720bfc51b44438576010c4db8569088618e430494c10cb5110e4128acc88674374a434431937207e44cf44019efe3fec9798ebe87af26a40fc898e87ab18e40fc8b2b0cbd0e465a3928716810b0e208820b05850dbe0b490b886d7432c1b4c435310d0d5e6a589cc866b0ef4ac542bb9432277c13682bb0ca62ac2190cb6d23c50bfe2b2986285870e7419a42bb9432010cbcc42b981ee050a159d03b1fe21454700411f82b6047a136c043136d088e0e082b2833b505cb0d8e56826b167c59b40e3828606fc93a406581a2038a021c13500860674032950d207a19542bb85690e4a034497a81e5aaf6380a021c0430619038eabd8e06808704d4328806500121954021949525d618a409590b3312253fc01d85ab0b4e160cbdb82c280870ae409a80650086038c24a989081c701940f280e30b026422071c13500ca0674313804303ca088cadf80e3045609b401a96292c06128c8a995e284db04d40ce86550aee15a4adf845b0ca2584c83b95e321de1c8cbfe89951e35088e32887c3037a686430285850b06580c24e95ba808701940ce862701a2079407080e3224e169c2c29603080201942d581b10446010a0f2d35d0269067609a81e524f60564328845b2d2a4d74b09903d28de01940ce87c3037a002432a8ac1056617ec1369891245a5dc445095bf20ee1ca2136c5830bf604bc24c85ab2e6e4494b1982bb2d71079603281350ca2116c0ce80090caa0794136935c833b53fc0ce961684df58cc89141e585fe04d4137800903ca10c493d845b0f8606f41c3961085ff04d4137800903ca10c4032845b0f860bfc93d431b8932178217fc1bd02c2057c1c395e3080a48ac151912733464cba15dc02f2f450ae60048431026a195441a8bfa84df079413742b782c25cf2137c1351a06195441a41e5826a49ec09a81e532aa0194004865502c20e1cb8195e3056e189422d86510f8606f4b0395dd2b9e1b3413780d2856f05640af845b0ca21f0c0de8655312204bc24c82b30b5617ec2c1919b2b765a2c06987d72ee2606c01791eb0af1079609a8065001219540f242b38c4a18142818c8a84fb1cec39c87fb23360fa42d591f3092e56ea0f2cd032b7e116c328927b2c2605640f295dd27c60c8413741e59a0656fc31298910e761ce4097849923361fecae085ad0fb615e4cb4413583ca0adc159806503ca28cc975827d001204d4327816324d21e4c51c82b902e64b9421d8b6b12be42242b089db13fa265c0d982052e8a24d473d42b9856601940f28a330c9e058c93487930b02173c2548a390c6e548c06a951d12a210cc3f789631096157439b9a0913d909f603281e514660acc13e42b7a8de28ca159c06503ca002432a8a332a4609b613682950b02193c0b185cf3212019c074963f0a060284892977084db160432781630b9e115c8d2990900ce038413642958b02193c0b185cf24d21b4c0de87c11aea14048cd963f314664241b896bf07ce610213ec64f02c649a42c085cf037a1f0431392a904fa527c08f990900ce02a4442427d8c9e058c93481bd0b02173c31387c125521b4c3d886830a0e02a4a914261862a0e6c77341e584c20194a868655292a20c40f2827d00ca525497a87252a1a195414a856d2f610a56509843b26f1) (ReplayFast.packedGroup 6 0x28cc163891f109e10243198a27082227cc18183568483036c106834b2ca2036c516975910e234d2106c20d043f087c101840901b626dcc4490c2843f036c10f907d0695087e1018569040e28cc319840901b626dc51384390c16465a106d9210219081e06d8b91016e010a086c0f1021a08341038a18841b043451b8203075218d440f80db232504364c083cd01b604340e5842b03ae41f41208a2c839703c4ce4410d879a28dc06d80b714660c8408681cb2c5e28b2086c10d079a28dc05b8a33039718cca908a26821b080c08680db146e0f3405b8a3306421054306899d145a08344db8651043e24542ef8871212610d4c3c81cb0fa61f445058105015e1c0c3b68161023e0c6cb89421f8c6618341ef420d81b60c842bd410d879a0c8c106865108b6043410f42b7964e282a10fc203146e0f3405b8a3301b618cc306899d13e610dc2ef865e841b036c51b83cd016e28cc190820d225a28b2106c203146e0f3405b8a3301b60c844db857b1339080e0788a18821b42cc21582b681e303c4182810d01b6087a0e1c00912e504360788305021a08341e681c70406070c4ce420d821a03c406d8655041a20941828043194a526c87b95cb0ad240e2106c10d13a608342b4863501b62fbc513865b122a424cbb08a36841b04341e6907d2605070e9ae862d329249ea086c1c301e213fc0e18651041a0f5c086965087af277cbdd8a36821b043451b420d81e20c1435441c3864608340e381c307ae15a44db8639146e63044ef43d7860a03c21e6c0db0697010c4c041c3904a03c406d8ccd0386010ca34830707990b1e31983de841b260407881f981b60c1402140f183f205b41068825089e0d2c21187c3086203c41eb945127ee526ca7490f706160b1cbbe973283f30834412844f0696108c191862b03f206140e38431041a209406d8ca50ad2539c81c4431841a036c4128f2c83f3083441280db0caa10c40fc94531fc615a42bb80430d7d10c6106882501b63334021843129ce03ac2b486bfa622392a0fcc1f9041a209406d86550ad215dc0758e4b0d3355fc56b41f986460834412844f0696108c0fc862b9a0e340c366946924f64d745fd8381070e02dc8a295d9254e6262263d651008507e60fc860f13e626dc06d8cf28863083441280db0caa3334021899b0c55083651b86990ca210c40e3844f041a080cc9b899c841b05b40e3810d2ca228cc263820d2a7221e44ef89590561043606d810d2eee33e44ce46998d3210c40c2848514011a6634c8431038e28dc06d80b714665ddc35f907d130d1afe30680db33dd1a66218818533a61a5634a89b688632604218816d06461a6420f844f2c260ade93d81590ca25a549ae81bd0f8625fcb7484051442664c15b443193021a642188a37136e036c05b950d20fa5f6c5198633144e15a45169863140221eca638a0b01eb02bc07a443193e64c0c21841f983f226da218c4312fbe26da218c9f30862036c4dc988919e51a6606d804315021a6406d804328251aa635480db008625ba354d7bb0d33036c02189828cc3036c021896b01b6010c4c1860d0c7216f44b7462b81b64c44caf40db81b6462215dc2bb21b9036e98699db0c56036c078881500e1036e06d880d2e2205b232cc07112e518ae06d8a0086671b2c1c940db81b64c32175c6330c6e2aba161c91d1471037606e89f484fb01740bd40db81b646220ced76b0621036e06d99db09fe203406d99db3256071c328992d06464a9413e82c32ca240f453c8b91148a29fc551819d15550b0e40680db33b664ac2118d0301a61b340de844f0f8616c43bb427d81b6676cc9581c72c26260206dc80d33b6036c13e9451260509f606d8305136e036c40699db199a289c105d96f13e5036e227880d33b60d2c21187c30646036ca34820b260618bc9fb949b08da43dc3528cc3080a1be49b982eb060e33441e6875f2a1a1e32105c6590846203432a8d632efa266cc0e97a1281618bca4d846d21ee572c330809726c6018462f99832495070e227834b084618ac8c28d2d0e2e1c44c9e878d22e20bac8b340dbb3b620344db81c3133a4fdcc45876d14661a5406d8a0b13be565443e88b50586078618389cc81b7622c519880d041626040f080db0d3228b2105c3bb2f65070e4db99db038628ccb5e862b13be2e4c51341c38d2a0c1c2b486950826183c31c880d0386282c4ef89cd17260c541ce97cf041622ec5138333145a1e4c082827d19a1070e307989d03851a666968a268387183c0e1880d2e8666ac5168d2d2af51a564f98d9313bd198e4f480dd135919868178f5d04d6370a0ead2452802075232ec7bf0f7a2ff2329da190c09193e77499451cd50cce199987888bb11748d64625985244fc7a242b99bba0ae22a8c55117c507ae25c92ef00ce07aa2f3cddd13fd17962f28554882315b4208424d94da2a14541872f049915ee21c81f90c1e353c2bd870e8bc353c439c96d88bbf104c48a975b123d17660b181a88b5b1fd42e841ad862a06b22cfc8f5109e0da2111c223191515ee0fb953e8ae7203c5d742e5876e0b922b2c1f5251115867328e6a8ab7107489e43d38c7a0f4a2a8c5b1305d0f5621583d485771ad415d454f8c9e642a1b4c40906d1151e410900e8a5b10849f2451b8036665a28ac201165913fe91f935c89fb07dc8e244d79042)) (q (ReplayFast.packedGroup 6 0x15dc2b483d714661084183970f089606ec06d8323082a087c18297bf1eba25ec31498a732522e6caf795e72e3a17dc9a884052baa4d941c1967306025324532412981ae04540948a18827b674c0384129827a0f5c51986330252071c83e816102d633ec4f9416b8c1a036c2dd416181e227dc45689e2825304f41eb860d0f9203c406d812920fa440c057856902c209342b48a330c66183406d8f3482c303c4542894314f904a609e8485058e25c41eb8a330c6604a44bc413d80e204f40e381fd20fa440c12189a4827b01c424287c901e225c433080b720fa0baccea831b02535f2420a897281af035c4ce40f5862e107c6b183bb26fe06ac0d893df02ca55ba06bc12901b6045402180b7146644b4b76907d01ae04f4386816d01aa058408287c701e90586c4698c681eb03c406d8a3113de50b451140d7825207e4094811501ea036c021907d225a02dc519863301e267442b689b10496288c06b895f1412424c43d948313f903d606d804320fa045405b8a330c66183407880f516ba092a07ac0db008644b408a80b7146618cc07889f301ea28c4383944281eb045406d8043225a05844f980b7146618cc306865b12264224a3c80db022a010c05b8a330252183407889bb140a21eca6380f50641058606d8043016e28cc31980f1082a087c51897c913dd04a608a8ae301b6010c89681612d36285483e80b7146603c450d89ad036a035c50392e50251058606d804320fa02dc51986330c1a03c450d8a132db627a2094c0db008602dc519912d142a15fc83e8a13085618cc30687bd043e196c4fd8913122a04a4a6388c521264ab4057876d0b26142c3e6413d81b65a6c0214115856e267451b8a1903960f5c5198161027a036c505879907a6176c08a413d827a26020b0c13d2a6e43dc0b08981038e02fc1a5816b0cae0ba49a8416181b604f41018009085e43dc0b091ff218e0314a8d80d513e650a44b188af05c6277a101c63701b641f418281c712f2609c4b841cb80e204f4ce94161889210bca7490f70f825e0432b987b048904f606d80430396543409e830501b6010c05b8a33307218dc2dd80db229a279a09ec0db0086543405b90f729d2046ccd994ed0f8206ec078844907760594b5482bf2a520c7c3d7839300be06ba038c0710482511415b4071856e0904038860f192901c612082b70406036c004807107be0a7405b839108ae05842088305027a03c432a9889133e264471587992602265a190c0f1141d090606d8203001201c41ef830501e20a7405b839108ae0584120841082c31094ad28161076e347c35a96968407080c50042418aa26412101c2030c6e036c19082410c1e197c48a88712a722602190c3df0406036c0218241060a036c31b8a1908763da2120c13d1339080e10180db04820b1c2b48c8884830f7c10180db00860c1406d84111a9e247c427832101b6010c1ef80f10606352c4e8420386ae04f61208203027a280217ec45702d6092486f8735072d090617e82030482036c31b8430879b4224b96424184060bf412083a901b611ac468890b01e22ff430683cc8483036c0788203038e15a417e845f048110c61d484092c6e03c42ea42fd85fa286415b8203038e0f7c06d839107ae0d2c519975714150e464db82b7088e036c2b4988128b50bf650c842107be112c10181c70c5a04f40c281bb07224d4c881890f337e486c062935103de03e42fb840505fa03c41eac5d51e4d0e4615b8a2d136e1824a8b434b884265e210dc3052d05083684483908407260410683df01b6010c1a58305082218cc0dd82b70436080c50c8a27152e28da10dc65501e220bc208863301b6010cb3c865f1226326c10d434b87be036c0218305041a0f7c06d80432d3626dc15b8a19090628da106c20d0cb20d2c3e081bb07be03c406d865500861044b4182b70436244c1ea8d1d14010f5606d91e33072447c50a421b87be422421890c1140108361a5821b041a260210dc0f10caa20cc15b83d50822086c4bb443181b6648a1a5c0db06960c141ef43d5a7ee0c8ca9480db145a478c489908906960f7c06d829d07aa1144c91441181b6131a1efc3df13e50e761ce958e87bf03c407682b70e6e3c9a1ebd46f0a590f3606d907886af03c457e420d81b60832190c0f117c50c6e0e382c781e2261215bc0f11471090632a95d08407036cb178042821b68542e840f18406090406d80090f860adc22d810d02da587c078935d2c065a4cce442b7840603c4bf24241821a03c406d82b704820c6c0218f4d058d0c6e086816d20fa5a6c86342b7931e08144fd4241821a03c44fd81ff1351080e10187c304820adc06d800908b2587c038821d2ca218cc18d969b0ad2036cc448a0b086a3e844ce431b81b60adc10182411562036c00480f100e20c0c3e184592c3e087406d80092ca2244c48f908f109e282caca9340843b10941db83e505ca0c5c9bf96a104390b1e078810d17750ade0868a0084830434842820309ae27ca10fc63301b6618a106d12d0085081e1f5930a8397036c83e8042821b04340e58206821b081c08680f132425f92103c0db040e080c1d491931a29081e06d834b0406087c120810d040e0834328842d0e3a4354ad9877901b62674c44854720f227cc48f95a92b76213cc5f82b6840f083406d834b01e22864baf80db040e) (q (ReplayFast.packedGroup 6 0x203c51b410b97fa2f445d4810b170905b6078816d038f28640cec817147106060c0881d101e2f8a0c0cbfd02e7205c5f0416d81e220340b0c2d5016d042e38488a481e3042ca868071016e04f49fd80af32e60c1c8df8305146e05845848b3d01e22c620b0c0af02c228b4223817282c32fd45c280f1175104f6a868829297e007418299bb27d1042e05b813d02c2042c3e4882d1432298c0b6410b82c204f405b8a19021601c4cdb816d82da2d1c0c08b2482db282c14b8a3882c304f405b862300e216c4021864902da04ac89681d729fe48cc2038161038e157c50589df073610d43849473033a185c2d58531144d071e0b0816d016e010c31192330abe53fc05781d7080e44b40958649027a01c42d88b970e1206742d5847f0a622fb45ea419d8eda46e44aa89370eae1cacbdc917482db02dc3248043027a188c0388a37143205b45168775141626dc21a969b02d505b651684390c7e06d43de87c3037615fc3ba86132906253446284f90c0a040457b816b9416277c1cd9546827b02dc0389435027a05b40b58a19033a2d1c59e948303870f344a6419d945a28e421c81738c7e520c4a690890baa1fc20b6c623292a04ac896882d0cde17cc2d3924d0d5648a40ce878882d72864204813d016e50d4038816d168e2d1487b81c3176e05ac0b941c3a86a2d1c204830302e7070c584416d943204f405b817302da43dc51b416d946e04f40b680b682e701c42288623085611b4181810502e610244e681c3874e446a0b9c29d087206ec5fe8b852bb20e9c6908313119a22d419b96a882db2edc188816b80e216c48a983bd02d6031404296a12f82422c19a416b80e208f48a994e9085e1f0422894350c4616c40dd95e7173657bcc938bdb0602459c05292f10b1a181410493d50cce4fe487384ef236e0cd20a2c3bd062104f605b9435136e02dc16a80b7027a286421c863f02c201c42d889df0e1205ac1f483eb028a04ac08f94ff015e05b44e68d21119e377a0b6c451047a0ef48528f73071e41c40d880c525e24974180414588726804516894d1072423c1d38145139905ae384863f036a19243e1807108a2188c2d881bb1d5a075c23680af145a046c2bf87750c2621943ea84f905263dac3024161816e010c51b414588a208f41de8f73071a0e3c0a392f121b2079a09ec0b70c921f0c03884510c4616c40dd842b053a447443b907d225a5bb4acf846d22ce004400982470b1a074428393d10cf60c0c8ba90dd2d1a089c958805b025335ec4e640f1a9061c2440240db80122e92038c0b729de280403880b701b603c208ac3e72bcd03c68df830c81b716c403880db016e03c48df94350f920c8c8968115025204f44098bf4827b2f2c0c08bf482531f2451c881303d104562d887b30f1624442a8905e82172ff40c08bce81e349ec0ac845b26ba1f0c311864b0376585caee94ff01521814a5d99930b19036e4f980b700e2036c4068a6281b7036c05b8071286a16c408587b3058603b40788181141503c651d80f120d1042ec908a3681b701c405b91bf143101c64db810b01b601c451c89f3102604548968c0d13bd045603880db021628e440987c903d228b2085c9b7016e188c06d845f00e21f24085912d24660b542af880d13e61f8442389de8217036c05b862300e210e40da8a2d13e620742bf88390e7e0ab40829a2113bd036e05b807101b626b44d3950d32e626cc4dd863d28f2203cccd40db93e602dc0388a1932e6543431f80db20fa28e451689df0c2615ca06dc41514725f245134071946e01c44f940d78c224e9a021c823008501c606b80b7136e10bc756845f01b6042c3df863f036a10bc75680af086e1024406956712be259c42791c900e2277c83e88f1144d042ebc6949a81b753a42178ead0f82117c19181bb01b603c49fb949b00861172078c8231471036e21798dd1471035e05b8a1901ae28dc41499ba81af286405b8a37105251445ed40b7801228d2038c8a307c5010e87b949527ee526c352862f03761924a75952927921e340a2876122fe3432004c04300e241fc004404380e20024102899d01b6010c05b969b01ad02de0388009040a267408a810b02da036c021912d20fa02dc4f7943f13d902de06d804320fa44b407881150c1a02dc519863302525b6c51141298216036c0788115099a05b2078c115021605b4038800901b6010c05b8a33040a03c44d0912d20fa28c4ce8821e822b01c40048205133a0adc06d990301b6010c05b800908be44b483e9839146618cc078865512be259447b890b0cb605ccd0394e92dae678a085c0710012036c02180b7146618cc0ff845f01e219544da883f137644b483e98392db626c206bc0712f32002600480d7338201c206bc0db0086493c00482b701b6010c05b8a330c66183c5b289f28013267406b81150252286407880db027a042c0e3907d0012058450288f313a905860e39103015e41f41eb8a330c6a0c1c06d8cb302c25d5c0b5860d01b616f20b5c9dd0696275a0b0c0f113c628fc4e8410b81e2036c0b0907d0012042c53788f31519042e0b09103015e41f409e856907ae28cc183821f02d6070c0e5834b056228fc4a6810b14bd072e51f8a6683871084487907d01b629d452d834b23fe29c41ce993082d703c453e8a3f14d5058606d8161060a070a0b0c13d0caa) (ReplayFast.packedGroup 6 0x4f2268cfad1f8a14446fd44cd9cca15846b981891d41131e42a806b2a4d12163838c2731c1120e2b190ba88bb1aacc6b44318e5e2eca20bc3b72ad11046a3a84a1215e61021f1c5ed268d0f7e9d09250854319241f9829d0542685c9f743d7881a07dc21c92cf03c60e6443e94b303610f4e32498de879b16042c48140873b209c8d043978c8e64721c8c4e125bd0e0e2138ead020e4d74680927a853f05c496541f386ba12ec25b829f001607ca1b5cf7f1ffe0b7471d43579ba6364416e8d52869760bc2a88bdc868719ccc7e866c82ff05fc46a4173901e05ca19bc5c533ca181219ac51f25a246320cdc40d0402066a194c80f19650c86b3291e704a90c7e0de82e92cee580a0b8c67902e10c6e1a18eb486272d143838b3885f3069495a40db96362c4c3848b3a80134bd4a5f80090e16036a175d1bf016d0b8e6b38f00832f36940cb8d77032a35720cbc197033239b2170c03f094d0b7e383881d087214f2163c64303c50afe27491d680030d8c3ad893f0f3a00044a2889d23c90aee32486750cd90adebc3842f270243da158c5810c421f043238d312a7a0be430286f732b6477cbe58d0d0d9e4cc2004c00914490ab6290878e85373bec71a81df1d690a5ebf390b084bf04c43c185a8849b0aec8ba424b9e9209167e7825f1ee1090e5dd881d177d090608b89ba847b07ec4d442319432087e0fd89b6841320b4a0f882a840b0284ac942038c4642f401c410d8f5604320ffc6430c4907f63d3964883cf191c89741cdb1f649ea0b5c69d22b10516beb813d874a281a08dc6430ac9045622c93ee821f02a42d041078c4655aa06cc8270ce5027e0fb861b103a103c3de84fd2d5a521429e88cb119a1dc43b987050e0e22ac4389699020e043c19488c3013e02e442c88370536248406c872d046102ce97081cd1dc9029624695c50fae1692021c0711466548c08a951c807301c451980b70c8e188c337804300722ffc4164039814a00e402180b700e228cc32386230cde494408c882d0166046c311858129fe68a4be399fc816768ec65898e4814b029401c40898fea0a9c8ef403980e228cc05b808903fe00e402186470c4619bc08c882d0166046e51b99ff136e2864500843902d502ce0b49a3b0f566442044c039008602dc0388a330c8e188c3379251023244bc104882d2bce0fa451b99ff136e2864500808908720e64a69816a807301c451980b70c8e00e408c8043225e07fcbc881e703fa059c0d78399011328dccff89b713be286450084392a8d00e605b80711466188c928857500e228cc01c821f040a05a41014039816e02cc02180b700e228cc32386230cde2034928855f023206ec104882d0e4a1e2c186845917360814044816903420f248d3846d29c602bc01c83e9080e1fd43b595bb0d6211fc51b8bed144d022608c80b70c462e6c02180711466191c337882d08b21f0c0f381a9024e022400b8145079204f408d94e2840b046405b8623008601c4519864724a208241868b9b0cde20b422c880d035e06c40b48105040a3ab420399ff143228041b58a0a843f02dc31180711466494426f80430232191c3378725105a436c0d785cf0ba617ec2c387f50ff21eac09e83c91d5a4cdc56240b380e228cc31180b2827b01c45198647023206a409381bb039e04f2104c12b0b0253e420b84d90b99081631180711466494408c81bb024e073c8be89ea807348bc01c84f322fa170c483411b82da17ec0564043a9d2010c87b8119023608140628085062108160388a33016e010c31180a5016715d492840a58232023c188404380e228cc0dd80b70c8e188c3e09251023243dca9b917d0c0a161c2be80af00865254217855f0166029436d963b0f1a635c3818533040a28e4a358a2681670464059830c840b286c4d68a151426035e3df80d6814b02dc0388a330c8e188c33780a507320464021880d028a28645948204840f516c4b3884f2d6508164ec88d31471029605b862300e228cc92881af014a5e4c2ba420385160f220ffc12b2c4253fca7c82df017f5e440d49349017e67720fec62d018a005c10381d8814b43dca9b94e9023653dc05294950c5e1f040dd81af251613d4ca184f283f314c49eb41e9a55e07a481784d11ff507a626a9842827b613c06780a3315d046609e8305023105b632685ac823304f4cc8907d00e228cca3780b70c46494488e816728aa15d40388a3302ce004c00881190962021ca7b80eb02d9079e08d815d0351075e7708e5903be3cc20e9d6ed085611b40e999ed274105b6982806e827b10ac0388a33037602dc323911d0026059c0eb829d027a019cbca85d30b9e17f491382f3315d04f60eb829d016e01c451986470c4619bc406911d2dda41f4928842b027a022402c80711466059c00981bb105a42740b698ae8113059c00980110c8e19bc08c84b129ee20b43d580890791075e21580b7027a188c0388a330c8e19bc88e816700260044b76907d24a220b4170816d0aea03ac04394f7344609cc1e4416d8f5604642ba413d80e228cc05b911d0856188cb76907d03ae21dc9288647182a686c3e0801100e228cc0dd85750a0e04642588087039213ccb1d95ce80e301c4085d4ef016d01c60388a0081e3192c94f4071816e01c4078880d02da108418393fb283e65cc09e8d63060a02bc082810b0397)))) (q (q (ReplayFast.packedGroup 6 0x4b0496183b7286a18cc2d5926303bb6784794407d914a00d441b80b7034a01f429688330c3e19b4c6681a3103620dc436933d016e28cc7bb81dd21a61924187886d24ae1ecc1bd87ba80fb206c41b886d114a4cf401a80b70346556cb148575319a28cc45385311eee17cc324831124ae0c3c01a829d06020f9c22884d70a32291c03e48a7914a556c40d883710da4cf405b81a3271615d451980130c3e14c42908f770ac2229cc6794bb062218141f69576914f20dc05b881b10da22942ba861f0cde068c99e8a331eee158429085312ab6125c453860500fa0fb4454d5770621229e24b91fb0bfe166445383b70f661fe445493ab271122a618884252aed229e1e483112b32435427e882c914b229441b86ec914b21b441b881b267a2272436c837016e191c0d181a5105e210ca0c88a5006a21b4aad96290a624e2cc668061344e67a42e984a5319e161c33c8311110a55dc26b830f105a0fac5fc48a5816e191c41b881b0dda2274a07955125be068c4178cbf108650642ba9633061e07f44168c8111434354188489d90ca3c8a449cf05099e3c5a442c42d336255da43dc6dd139921b601a866090cb3c2c2628f04908f5064421c5eb2742503c57348379036207c41b8842908b138426e84e33309210e4ce8a19107f5d8c51c4837903602dc9318649225e20da41cc6470ce619bc270963c906f286451b8aef144d20d630e95310c8e4e2c26e852d0b9d1f1e3e389b2906700d40dc84a09063407c81a84c3200106e630e81b8905f191c29688bd07bd1afe2f686be90575fc49a583c88abb191c2ae944c9037206c412c81f022d20864f08fe6903f080c05b481b816e068c32581ef08ae0c3a40cc1a3016e192c0f784572dd24d0a3ddc301053a0c42260d40f2aa112262608488895b1304256407580ea287a36ec6dd143d159e2b38a1e899f133c50f407380e6287a264c4c9143d13162628a1e89ab135450f47718f764062127c3b3049d000612d800080131c0c004464d8ee23c9a086c64d0219081e21d8206902b0a745cd470baaea1c2a2d6c6470b59182e20e860a9023185c59a42b190460ac21d5c1850755189e40b965884bf189c12f476f88be00e2307c6270edd0146028860e900f5b0c05b48058e76608a3fdc5c525f90afe35082be83fb19340fe47f78e76615217dc45105f51fbe005995c8cef18f433b47ed8fd6577a1d1c3ad07520e8c5aa450b94ba142c53047e38c46469c018906a8fab4cf4c4181e88fa714b4b7f46598d424a4a2f1c0132431157630e864732361604c4986d30b4e12ec005865881bb03744dc45598aba178c2ac44f789ee3f023e7d2690b0268421a9d65506a64dfcc2981828f931604634926902ba088a3e3c99903ee28523dfc9a103ee286a059c52d0165020604094d08f773b542da904e8ad313ac2b447b79b7206647da47a99b2206647b846ff8dfe18123d1c4f3099615c465d46098c8e18223cec72f13a11bc62928d7481b71c9437880db1bd91e6e33a92508b93170c2e483708f1f1b5c0368647097d1e3650c8789875228023c0c9ad03ea264a0bdc05d2cda47bc0bd4777a21e19bcaad93708ee706c43abd24913010c6e6ac875706351b460d486d08ee33b640c68dd288631ccc218476f8ef256d22bbc57703d113ded208dc283d307a427b8a1e8ed7287c37681e88ad715ac50f4761ad2e04f23abc18b0322356a39fc5132c611176930845d09451cee31080b68e73006c8a493c10a4235d2269ca1f09a63c1a255c4ab143d1cde4a98f2e8e6b2fd43ba8bc08e630b0c519472da3ee02da394c64b016d1c8607880b68e2f49dc389d12f016d1c4622b8511a35602da09ec511027a682c54d45118a2229a227ac5bb130101de03b8a1e899713d4265470f89a237cc2878df48e1b60ec50f44818902287a385d1010071076e21381da843b587c10e470582ea527cc6d9907295d1bf62a58f108ce320a4a7386708def05448c346f58b024b9a1f2c3e52f05185621d8d17119642241d486450c2a4a3c96781470f26646c51946f1a95226c2368c4cd130105160a289c4874b0e945da46bf8bea19ba35ad3c130dd1aae0fb899e8d5307ec10089868cc3128cc6584a0822f045c4db44cb8996287a32fc4592911196e048809700c213b232cd0af0d56499c8b685010945093e18b8449049d121630d84848caf1fd4c0595ba8b2b10742ca417f901e05fa130c261146519566c596a68c7f185c59a940d0f6918e693d806326b918de05584048ad30a3c37644cbaffa132c2b48db88c5b18b45c14635a82a04fa319c67d31b118be3f5937a8c5b2df43ba8b588c570204a3e45618f821582314c3cb0bbd1896306990c8c1f1af497b4187830e3a02306ce11007e624a305c3bf06a5000636080008c13238433745df8f1604fc29599ff1cfd176e7548f49032236022decec51f6a06446dc45bb971628622d6cc2b070e51322c9c42b2efd15ee38b96528aef1b9c58886ec8ae748842b98fe10ea23f722b9d2210ae61d347ed45738e9248822b6c56d1f0e09747ac456d84d6099479e45698992373a265c4d5099515863e1818100b1154696291cc85a30b4420245479fa6063c76c452d8bd6237a288d7d716d1142e52e9241151113fe73b81c51be113f622a8f3889af0f9cb20435b8c422e22170d3d306b61a9c170413d875a) (q (ReplayFast.packedGroup 6 0x388c6ec417791ca02dc30f88f1130205dc1aa861d0e7611548a790eb055d115605b84550cd2468447288f1130205dc1aa845f120d115639d80b702ee117c33988e511e2260422a8355aa561aa20bbc0b70c3e23c44c0861d11ca0d54a958781089210741d9983511f605dc47b847d0cd224140f448f7812e4b241d2c27f0b290d5605b861f11e2260430e88e50e7623dc1aa890b0cd23c148a793d7306a3c941cc83b5074a3c5c2898dea921746841aa89078e7620da1aac0b70c3a187c1d9983506a923de05b847f11ee0d561aa851c920b0ecc20e831730661bb4877890384ee34121aac3b3083a187439d8317101a224c376829705020d5247dc3b3083a23c405b861d11ca1cec18b8ced0f5a5f54b9292c90a3a19a40f498330dc923de05b861f17aa02dc30e8481142911564068893105a1bb422a87ab076a09dc8af48f39d7e063c7d448f1816e05a41db8843035d224e796866911263c8a475c3b7062e10745f297d5035e04b499648e18bd217ac47048e58c4602da470d1f90b99237e0be8ebc84572b04ca9822a91bb3a3478c48d98e56147c58a48d782fa5754226864b2bb9235605b861f2751234e3af97788a1b0a7422890c10a1923462558a32919f14842d048c7ab2e0f2a2a5c5490a9638e2461cae5206d22f67298e1d0b6a38fa21ac17906350e965e98b6717ae2b7c20d8434873f142c1d28b5b073e2d5a1d2d241074922ee71d8e3f098a393245cc07d005e5892457ce09115b37f42628dfe915701c451948a79fee4054acd8dca914b36fc2618dc890db578c877486b807614c48fa48458afe645241ac2a3053a032a419c7670f5d20ae82784c52005206e1e1807c903330ec0a14809913a00fccd244f189e22d823ddc7f519511dde05091f132ee03a23bac6471ae91d2e33c92de8e6b023c03e427984f255b238fc0eb01d2018cc5d465d897a0e4a2d7c05506ce16ba32dc00b0949194ec3a811085c7359c1718d7903223a8a2c5c25b1f3d0556321857f02aa12ac8c3941c8abb11bc8da453d9d6a3ed42da8fd68a333b6c0c68dd684f309e413d84ca89ff196c0f444c18ce602da154c2a926e6150223bc62300e250645194471940228dc513899d145a52744ef443580ee21aa209c82319990876228821c87f313fc12d8af8862b15c48d141a3883e358a088d27b01a6340c9ae87fb0ca501f61fc80b700fa04d40d2941f034662ec1dd8413272a1afc088851f231a0cd493c83050b16034461c95913185044633984eb09c206941e0941f034662ec1dd8399050604444db8a01147228cc3b8874b14160c5485f41118626280421a8abf168e2c945a08b3d0f32044474e4435946628e4a6a8a0a882711ec03e43f9816e01f409a81a308f620e21a5c5d309c20f7a189c673282a139c2f9935e8433187441484230eee19ca0eec4e109ba4e4a09ac07d016e1bb409a81dd0dba0e5c1e081a503460fe43c5820d283e28041a5821915fa1cd45fa81111d3108660d1820d072e19741e081a507f21e2ca0f98bb07760d2c20a880f04322afc5788add247206d42239483062a419c189894d08e211dcb9a99f286970d2c57d43f98c3a624c2c08c4b32350d2e3c58bf3022267fc74c4219872e0f041dd81a3034a203c02c82190f160d2c5e581110eea3a621a5c1a3101e104c0d9820d072e19741e083bb08820c5418985eb283211c423b99f30526231c4b3973a8627068c32384c10b9d0866323861d0aba689c2c095730b4d07760d180b700fa04d410683970c8e0f040d2941f07760e640c2911716b22b2c5b08b83101e0c540ee9493281e49a45be420d8a3e03641e98cb10bd62b9a0eec647289a2b9c5be85eb29262034a0c413590f601f405b81350c3e0f4c141933d0dda068c3b88a32826b01f423d80f1a87a02da055d33d0f663dda03ec0b7034602ac03e9343103258a203ec0ab0a3201f440d81351e45036e9d094188157023405b80ab01e20c3a055c0ab016e068c0d2881f103601f40f38087106a20e440680db073226b44c3840d223626ea06dc39924c649ec0ee40ab80fa206c40f80b7034606941cc8a3301563ddc27084dd0ce6203406d926324f61924897879103bb07741db8abf16662c945a28313086a14f20eec78b33c239bc55f8b3d02222c8206dc673101a14b47958399068617a432585a701b60edc55f8b3d18662c8206dc34b08d6083446540ab816e068c055927b286a1eca055c845119206fc03e881b103e02dc0d180ab0f660864af197030792498c324912f0e3e036c0ee93190ff21eec1fc931c837f07040df8c388f77109420295b9061e081486e41dd884a19245a882a12f8666d440440db81a2036a055c07d103602dc1db81dd015620aca0a866f0c421eea415c0b703ba02ac5a8837b06ee068c40d88c9034a17cc324882b24ae30e441980a70622576441bc1811e5907761bd8377076e2324043807d103602dc0d181a509ce55cc296882b1872077493192571066029c361d5d90621077691992290c3a0772055c3b71036146405b81a509da199c33491fb0156511c361967e906757cc18740ab876e01f440d80ab0f7767843c58f2881570dec1bb88c9015652ec187849d062102ae3e081a3034a20ac61c81c10c0a02a405583012bb20c3228cc07d103602dc0d181a50dda138c27484eb0a5a2b9c5198f772cfa) (ReplayFast.packedGroup 6 0x5134d0f841680a7289c20d880f297a255449b88e9129a445484487070f7a18640d984fb193e158c3978641090a43840db94292656145c46287550aaa02c426285b300a6037c43184ac8ca73c147d481991b5d192e41186210f86192c0de86528edf53bc3b741a78872069a3cac795061e463407649098a1e289a479c72f2055236e31094188723494c32381690776629493481af0da60e4245fd6fd003e1bb2070c0e1258d229e4998e288133017404c4807846226023cfcfdf1f6213147df470f9052080a37fd4ef02311bce25590228dc7560c86246c1898a23ca35ec8272cd51a7e004872520ad19ee3208dba8a33146479546518a8e3c9a31bc72525ea01321d1c6370dfd0e7e05b9973147202dc1cf84470c820e8c505851d101a20a45138a370e0e36ea1d1c0b729de26041cf814f144e0e8c0ff89f2874702dc9fd80af0896201c4bf8a36873f0bac4db40f3936e27344f980f3146d0d960fd8a18865b1f0c3288604828b5f5c0a242df87460e7a14dc3ab130108d611a82eb062109de290803f0b4260c211ac0b705d6499418740998c3a024cd16809884671b1403cc6ed003e1b92028d007193a40ea026cffd2092131480d404b86b255e4a274049822e26744db8a2714320b7c51b4047b12a1c1c4cf89b903ee2f82010d6052f15007e13b8021003e0a2c4c286a30d421a7c371805121ce4b143fa82db008e0124025804c80933e9c7d9828d0091012e12c828d0096229c44383630d8208d2023c051258a0b6c87387e900421fd43518985003e3d7414586a10d3e1b8c33c868704b24b7c1ae988309764ee438785b1008a08cc03c88951132226c8a3890924be08440238fc91d663f2c360875b06ce1e7a119cf6f1f1e363c7578f9103220d9445f4079846608dc3608fcb06c23b42028c6a3130a007c7ae828b0d421a7c37186790d0e096403c92df06ba4ee4387829b1f1601447198e47124e386a028c05120650a6e44a91470422226c92f8fc1008f0cb46e48e49008e3c7a03cc9850d421b8c146899a804302dc13b801f05162614371825913620082026c997051a363a025cf5d0e1e19ec9da8fa71f660126acd8d9e80431a8c7ae86a10d3e19e43438ff91f2662840168211110e1d140108049258a0b6c9f9901725be0aba024d55f01a6410c07580511c9500863a2869f208a1a7482086790d0e490c82186bd0de601444908e4b0eb60d748239017316a1bba00fc78704ee0a2c4c286a30d3a1a7c37186db0cf209642bc8021101a01249d7988309764ee40f88045035e012c026801f27d625ac03c829b156a350427a401f9df63ca47748ea12d62007a026cd731aa64aec6b2404b835e209c183924308623944326931080930a2c3718579004215d435186a10d3a1a7c12c89cb009601240f8804d104e0c1c9218889886224cc728404d943226dc08b81fb04062602024c28b0dc61a8c350869d0d3e0964024404b911201340258f84911326cc4e38199003e3d4cacd8f56803f007c86740498c3e02846d789b313c2275c4e340218cf20a2c37185790aea187c35186a10d3a1a7c12c89b100920d7405088db004236d46e08dab1b12366401693b5110e1d1449893f313a635a2010c0211f623d547f68f05003e45ea010c9dd0042566c0258fbf1eb63c548bc93b480930a2c371857913621a8c350869f04b2012444488db9392379a444c8db132a3ec47aa8f051c7a007c44449958042566c7218fbf1eb63c54444d3b51112011a46dcdb51b8236ac6c48d571b3200b49da899511b5012634f828b0dc615e435093b913621a8c12c90051bb23f648308f671dba008402449b193ce20744078a19136228e24f3c69d0d3e4d9c51b4049a76a222402449e19f0a566c6c849dd9f12566c6cc49db8f0e26ca4ebcd811b7200b49da88870e8a24c49f98d6513a70b6caed49cb9ae63c14acd8f0a814302a405085429393402cacd902c91b736ac6f28de71b6a3624028802d11b5271e6d08fa92b363ed24dacbcf103a2f124d9d001203e566c6ea49b18a3e0c1c96241f1aaba4d740f898d7105916be36085ae934f1b043ad85ae932b221c3a2899493373fbc6e1959b2019265e7be959b1f0526569f982db258925ee4bd8f2093274aa4a17498d901a19a4c89498b90464d9a4c2c6e30acd25fe4089423193d25ee769818d1b9925e61f698d692e715342a48e2092e34a4c2d0896f8cf2115400884ba92a7344426a8d22928b254c4a28e23099e368a4a9cfa71b3e56847e149459b3613547d549439ba640cc26a8e232396412c7ff92972039204e20788132795237e54583cb11bd25062048326927724ec6e8493fae4a01ac266493ba396406a49ac567291524be5818b0d29e62c12496c8171535247e5a49032923b49ac48bd42f26724bbc86f467b8cf6404c6e4959b1fe919761ca865c922b4bbc3864913a67250bc4054341861e0f2422c9175068213bcd1c84ca868312c48bb81a906824aca139c273120924363eb9406921747746354907a092406c81f8dd0920b191c885983d15cd23ee58886e703d123de6e888a59ffa568482446378c6e18123c0cdd11ffa566c80d473f9c463ff2387cf5d30e600b46d6467b8cf63fac8e58db28cf7388c452467389e22e02268c4d10e7e1c3a283c3cb15163f4a22ac67b092e141a1aad05109aa40e2157d0052072))) (q (ReplayFast.packedGroup 6 0x66fa0c8c0b70dfe030c18283cb15160514048842b24ca06ec41686492b3e0644080c10102fa0e1c620913285ab060422c959f29724fba162d463016d054ea5c959e828b02dc06186ff0856054c16283032d22016c0308144849b0b7c2854145816e1bfc18280c3078e28cc9328981049a0b549b48651028a32b470c85531d610b561e381450a79093605b830514661bfc21581bb05aa1924acf824d15161fd429e42c5816e030c0a986ff0c46191c1168031079a173ca9d9250845b02dc215946282a702dc37f842b24ca188c939968e8123030c0a980b724ca08b418180b71b8a1bfc98d809100c25d9c573422d816e371437f830507962a2c215990124ca0c0c048806104d9054e05b81530dfe030c18283cb1516086c215990124ca09b4181822c84db28cc0be87b30a7908b605b86ff0c4609b45c4967b045a30acaa0426d816e191c3e086ff0c4606ec1ff99271856629419b80112151054e05b86ff01860c141e5821b130210acc8092650556188c22e826d324e4a5c24984d9060622dc6bd925107962a2c519817d0f6619cc0a98fcf0d723de2136c0b708ba1bfc061830507962a2c4c0842b32024994155826d0d6619e436486d3095e0c0c519817d02a70c6ccc58fcf1af6176c278868f1d7636a47bc8153058909b605b845d0dfe030c18283cb1516086c4c087c124ca188c27f864709621414d0d826d2f01141605b86470f82188c0dd87190b02183ca9886050d0a141489444ff816e1bfc0be819088bb02dc37f80c3060a0f2c545821b08ba15ecd1884fe8af702dc22e86ff07962a2c36484ff8aea251222ec0b70856649c96e845c81870c0c06194e908a20a7406184ff0af644e4cb883008af702dc27f86910dfe030c24e842b0af64b74bda96a900d6168c1ff457b816e1bfcaa044ff818654dc05b80c30dfe0c141e88393329a086c4c083ab085664043e081bb053a11448b3835f24ca0aac2bd850d0e32089c27f888505b21acc36692bd0e060c0451996c11af624bc0a88eab1d6e3584753868f058913fe05b81bb01861f0437f842b0af6143418283d1072665344c083ab32021274228829d33665144b5485a309fe064433396c1344e495c180457ba9d2030e05b842b0c46030c23645798ad6289a29bd1db2cc512166028c091831030e18180b7090a030c43b4485a0fa121228bd9b9016d121605b86ff130210ac31181d905a60b2c2429769016e0c1437f898107560f445138efd1fa21c1c4e74485816e0c141d586ff07a206ec14e84510856459c3118393071a0ff418e850d2f6a121486e819100c216b497887ff0cdd121605b842b0c46076418283ab0dfe0f44aa58191832236821d1c4590bc10e469bb8f6286df22dcc5581e8856b058ca264251a296598a127c19f2d450726033912a81471e2c8be81bb2bde1c942ba80a333e618141fe801b0392173426f84af09b21ac43f541c98dde07243f587b10eca0e8a0c8d3eb1df6064475041d58d4e09420e6c1cd26b905de2c48ae6823310e44ef82b51339032e06580b702ee075441680b102d211240d78c450722021c046808f049e319c18e830b0232050a0eac3bb105905de05b80cb104e05dc1de830e82ef02c4c7281691a824eb4047836e819702c40b480b701960eec41c81ae819702dc058816910720dbc18740b1816215e406540b1890a203402c80cb016205a4a1a86470cd2145c1b89a1f188a5134573803102ee17ec2c480e30e1e046438581f90aea0ccc06280852f2a075429b83e10dba18b229bc89d1ebe14dc8e0904c8a6f3f5475b8e3703be678228bc485019619a4406805902d206bc1b783b707761bb401c85170af614dc2ba457b8352191c573870d0bf627fc0714537890a05a40d481af076e0eec01c85172f9a0dbc058932134762284416451782d2121406581af0776191c05885812eba62943068e1118b615d4290882d12f22632199c6ed077a007c1994485890a12b6a5580b6890b05a424280b708ee506406d81a9035e238447887ad2f9a12ea242c16908ab211c05b43e1a002407c262904c8197032c2604333823e0ccc37240cb82d2032c1f081af11c2105e92880b687c305a41efc82f016d032e0b480cb343e0dc61de807c819705a406581b787be02da065c80d00b205a43d685c70b8212ec008800b023e07a406581a9036e0dc429b82039dca02da0dbd183094611542d0411f8dda007c87740cb92a6304a058c0b70162536c1c880ca81630f8405880cb2eba20b2065c0b707c2203402c8169036e1e2a058c0b70406191c1f081690c421f5c3ec866d0aea02c40658411082e047ca9492df15cd104601a8410823f162420b9633005e050c62283bd1171032e0b481a906de4814376933f2f9a54a425d870c816302dc1f086470c4219b42ba87d71046080ca1a880d00b205a408f8581323602c4a2687790efe088c3d6940f24d61a1437280110016429ccf48501128e089c2d18d7521fa03b460180cb23a6323a20bc0b707c2203402c8169036f48140db964a87c302dca5583e1076e236c3c543e1a54605a4423417782ee50640b483b7343e05dc92885d30f4a0f84c788575082e23ac41644178af61fda0dbc1690c8e0edcd0f85cf0bf6174c42383e131e20d3c94682e5076e03b40db82752ccd06deb4b8be507e620b4380952c8163191c1db81690262) (q (ReplayFast.packedGroup 6 0x4a3414781d50a4e0692147c52d0906015c0cf85cf036e1b4c20b826d0e760364392830501961bbca0187b083ab130440684170e7623ac08b899d0f9628da012c02506c254ca0d2c19f034a120c018997703da35f4bb9814280af0754352805711f60a3c20b826d0e7615ec4d8950b24dd27061b183ae9363149c47d41d580ae23ec147852706b1015e47d828f03560574b27841704da1cec1f1889303aa03643929377060a015c4d8808d29ee03ac1699a2a93634b7c4c2499f86121c92449d3771ec6023c03c41d5882e1cec2bd878b11f60a3cb278c4504da075429688eb11260234047890528ae045c77a980f16f9224e260880d11250a3e20b826d0af60754260880d0a5a23ac03e8735051e0f144598893822e224a47dc1a90362058c20b826d0e7623ac260847b07320122355c6ab13710d0620b857b0e6a06840db90f9127a07a41a088fa927b00fc49e48fb9ec60f144114341834206dc8f684170af60eacd1d83c9068227fcc7a4341879224f4c7a416d82da0edc1e181a1025a06940db86ef0f3623ea0b6c1a1090614b41db83c30782105c2f885ef034a05b41a049978982228426f9a3c932b1ffc33684ad07921b4c1d5974e931b02c41e4498b9e0a3c2c2618f16930b10c48259033099240720e6c1cd1fde3f9c2648ffa839b073480684c5205d073626184cf203106e64aa8581033e06e205bc1cd016d05de0bb80b68c97192c05b476f8ede02da3cac795016d25fe4c580b686b70d6c05b470f8e1e02da35ec6bd016d236646c80b68dff1bfc05b4979931a02da482c905016d07c60f880b692b74d9c05b4099813202da139c273016d224e44980b683bb077405b4313862602da10cc219016d210e42180b688ef11dc05b4955b14a02da1a5c34b016d036e06d80b692a72b9c05b4315862a02da0dcc1b9016d251e9af80b68eeb1dd405b420d841a02da46bc8d7016d0f4e1e980b68e3f1c7c05b4413882602da338c671016d1e3e3c780b68fa71f4c05b47a38f4602da0f3c1e7016d1f8e3f180b682f705ec05b40b3816602da30ac615016d251688880b6926f4d6405b492f975a02da493d46d016d1afe35f80b692432d4405b48f1a77602da304c609016d198633080b691d7541405b46258c4a02da31ac635016d23a6cb580b6873b0e7405b42b1856202da1cbc397016d2386c7380b68f371e6c05b42a1854202da46dd8ed016d14b629680b685770aec05b43e387c602da462d415016d0d0e1a180b69143506405b4335866a02da1c1c383016d041e08380b681b3036405b4115822a02da448d973016d221693280b690ef66dc05b4863b06e02da423c95b016d20e6c6980b6905f34c405b48299a1a02da413d91d016d208ec7f80b680cb019405b47ffb23602da3f2d741016d1e769f780b68f23557c05b477fa91e02da3b2d41b016d1d5696680b68e334adc05b470da75202da380d18d016d1b9661580b68dbf34ac05b4691996e02da347cf09016d19d69ca80b68cdf298c05b466d9c2202da335d4eb016d19a636f80b68ccf624c05b465fa83e02da324d8bb016d007600e80b68c8f633c05b4623b13602da310d55d016d187ec3a80b68c3b536c05b4619a9c202da307d4bf016d183696c80b68c033ab405b45e1a7f602da2edd263016d175e91980b68b8f50d405b45b3a68602da2d6d1a7016d15ee92980b68ae349e405b451f8cea02da285d237016d14163c880b689ff1f9405b44f18a3e02da24ed119016d120e32380b688bb187405b44038c9202da1fec823016d0fde41480b68757209c05b437f8ae202da1a4c66f016d0cde33680b6863719ac05b42df8cd202da16ac667016d09b630f80b6840f205c10342678cbe02da126c459117d08d65a580b6845b19e4252419397fa1e645e74191884a0d243fb41539e4a064c6e840f9816e17bc2fb866f0f821f0c41680b70bde17dc337847b016e03e42fb84030c0217f42f7866f306e1f040a98259046a0644079c0f3144d06461168305032108b605b81530bde17dc20186010bfa19bc4c698370f821c9497a8caf19c609a41338d3b09d6306a0a9c0b70bee100c30085fd0bde19bcc1b87c10f86054c0c88309060e1c94076843125ea351a0a9c0b70f861f042fb85ef0cde180420185fd306e03e44068153032302dc3e085f70bde43443374153873e289c4e089cf0f3a105424141459312273c02989d082035cdccc340f9816e17dc20186010bfa17bc33798370f821f0c061c99d146e014c51c4091816e01644068d0a80db02dc311842b08da02dc061806d08560a74048845111222962048c0c3060601b421580910376095434093f12281030e05b83030dfe0c1421581bb07fa1f0c1fb80f880db02dc37f822d060a0c0c0488247049a0f1c034806d018610ac93281bb146609b40a9853c818702dc215862308da02dc04886ff0186002c0368069079a2b9a061c0b70186296207cc3d1053a5764202882d030226041d58cea818702dc1818091060a1bfc00997310b1203e407b8af701860954228849d31720dfc41681812cde2602061c0b70c8e1b5436b85d6812302dc37f8981016e1bfc061830507960514048842b03760644406810105aa0c6a080c0b70322024406183050dfe49940be864702022bdc0c04191816e1bfc0618305079605149328191316659bc898817d2956) (ReplayFast.packedGroup 6 0x170c06685610c0d073e43985db0f15033604785748197023c2418581128e067cce54083914201461368574808f008424183370e760f8c02b89370af6289c2b58a36804b0a34010c18500fa009412281cf11d614b401086db008e01440588095099e53744598905006607347e081ab1d163d742e581d280a3020c0468483066e1cec1f18057126e23ac4e68a3700a2045c50c90b332ee2ffc50589f314720e8440940839e2e0f8c02b893712123c92023c021048a073c01280471e0a120c19b873b07c6015c49b88eb0106014408b40838db613b4257808d07c6015c49b807d0906058c12b95230eee37f47f78a27139a134428982631f01011e43d8021804a00847fd8245039e14b424180831246011c2e640839246120c12281cf066e1cec2968025049e01f42e685cf1f4a3d4489a9231033e3dec7f5835904b618b2010c483048a073c19b873b004a14b4127807d0712008427185cd0b9e48c40cf804706b267fc80f40478d464b02010c483066e1cec1f18057126e23ac03e80212c9e011c028c0d901850086010805109da12bc24183370be213040cf834b01060c3c06c87b10dde1d9c9ef93f48107008404683e300ae24dc475824f0106050c0668a270ac60aca041c483066e1cec2f885ef098230841a6833f0546020a023ca270ac640ec0238f1880a3023424183370e7617bc03e8169188a032c1a587ab06860c14110834d05c9008627684af011a120c19b873b0be217bc02b88eb049e01f40288169188a032c1a584510f561e941a18361070a1224010834f05c91226260878b0d6211e4317436188a2587442b814280a3015c276808d07c624dc03e84890b96143c1f1893709060cdc39d852d120a0d847e78f5f1f2a096c028450f890651bc93d834286c340ec7e19a131f1a3b341b08b5f0e0e2d8a028ca270a1e014476f87770e6e2c041b08f9c891314b4482805700fa40bc7e78f5f1f2a413c824825b06c6398a1d8c5c7022d0e2612281cf07c6009402b89370a5a23ac03e80b1127a0254a6e89052b2600cc0d583890b96248c82489091eba3f0c7c688dd0d150e263769018848b009403e805d2f2a0184043805f2a4602c412286ed113a22ec7c38ec703be568c7db42458db6219445d8fb51d8a3e144a481df04c62c020e7c07d039e02340178033006202c41c48e791e9216b41d88fb522161b6c77d8df7048a46f21d8c6ed1f9d0e2603e81cf006206acb27802f0b5a02340588033030a0e2488585cb12460ec424481d30a6e3e54345c25b158e0d8c82745379e46071470441d3865609a48d7888d1182074c29b8ef313823caa29bc269239e4e42244c48904d23a54c108e7489133a6c73b836304b6270a1d8c5ad1bde39cc79f83b1038a3ba21d8cf5f1eca098c1b18ac687131e1c03e8031005e16b40468033004a202480c88ad04a33a1c7ab81c503a709a44c441cf812a138427581cf203200947f3818500fa067c7da8163012a1a347858e870056074c7c286b904c609446418f572cc624a4495910d118212242c8901f274a0c8c08583b1054b117c08b42518d1a09420e9c19f012a05a403e8fb51d0e1a340b191352cca571c359867903a63d5c1348251235d074e78593f503a60c1408b41cf804a025427584e1049e01f40d5879b27b21a2c0e785371f69073e04a84e112a617f42f581770ba601f40d581bf054a0e24129894b1032073c385468b8d163fa434b90268d171a343458fea8a6f3e1480c86b904c63b1429b92f28f37025427084eb0f361eec80c4949b1c63b123ddc4e100fa3ed413489cc8f3713847ab424f890611742bd8581344e68a44a3824f0129009624180250af6689c9c54025806a009435786470f35009637d8f570df601f47da82bf0df600d40c290190f763a1c0cf89531d8a14b4273938b03f242bc02f8dff203e00947c247bb8df60afc80c803500fa0414b1284e700ae40343a8901a8df700d403084dd012917ee24185fb0bda544c37d85cf0f760c6a361c6c3105924f60068011012923ee7438e83098a3a3a31fc4c51ead035e51680d7147115ae04780570a1215ac38386bb1fe6023c2408a2c88cf1dac36484670d460a04373446789060d0cc7888fb0ed612c4364927f09060d0c5ff88fb0ed6138c4758467022e35ccb938ee888cf120c20b873b11f61c4c02b8467061e0c4414e842505b202bc5b48b770c7e2e0a233c8eb0ed623ec271848306862ffcc7881850786119c2e5811706463cac49e8d6f199e35b249ecef312923bea47dc76b11f31b2403c489393a245544de48238e12037208cc9b7146e046450c476b912615ec241852d082e1734136876b0d4245cc62692c08ed7224c4119705003e206c277876a9047120c29685cd09824e6402b882301120d0461c84ee912723ac241812d0a5a173c0cf81630dea13bc3e5c11713951bd6350879a8d4b190c6f481a71435181e13681c121ad0f5e40e8a3682d7120c0b54341890601e408f88f8851f16044a341ffa06a4134267900083ab120cc02416d80f2047c5f3416b88ba1bd202bc41709821cec136805703aa4ddc03c816b02da0d020b5c4170e7609b40ea88930af6015c49e937700f213bc0b5860711d606bc87d814722ee1304513880d136e2674061864303fe0eac13383d71761075620b857b00ae24f408284c10e0623ac0f4819f036e))))) (q (q (q (ReplayFast.packedGroup 6 0x7a4030940f005108e61a7857504710d3e19f857503990d2e19f8575039a015c3ea433f867e11ec2ba834a869b375c827903f20410d2ebfd845d0bae14b4486433fa80a46cc3b942b38566045c79142b3822e0acc6b941a5834a3ed215fcf5f057e20ac81442bf82060fe433942b99ae63c8c159d5a11e0907fe7918d73207e3c2a014c097012609640ff803300623d7481b8e8b1fde1d6c2c8802885030acc03c424f89061174d164221933608846d784c31b7108e62bd990f0fa9048612786c50d8e0ae411c8121028e0a0415f882d0302182433788de857f550437287308503239420195bf117e05f492d83e7046a0f34236423985721bb4140828d0516096436586c50d8e19e411c82bf11ca0d7c1a583e708a20cfc236434b91ca4cd41af838f07d218042368d0106020cfe18682ab130241f494987b70f52271c3299281033222546498d80857f2604924923b007e1e344e342398dda0a2c36586c70242457c2298133846246ea090c3230ac21bb4140828d0516096436586c70d6606ec47281072b2e04cc0908427306241ac15f835f266a4784186978d05562604cd98781008a271c3d486530472066434988952ba6360215fc1072b2e04ccc1886ed051a0a2c27a89c685731bb414586cb0d8e174c1c98a3309ea14f2159c6c50d8e19fc33c80dd05660ae4376878705160a0419f834b1466120c3728609057e20b44d988bf30a267fa1a5c1af036203dc2b0881f0aea09b42d8834b05aa20b4adf88bf09fa0fd4c288ddd0286233c3e5434b903e20a438682e58302045c796417384ae0904255817320550ae615980dd0d8e14b411a82b8857f60c415f803f03610ae645584c10d8a1b1c33f86790dda20b42eb828b051a0a0420195bf117e13f422e81af03620cfcc2882b885670374362873b0bb60acc20b872d1156045c1ea42b381ba207c06e85750dda0a3414581b105ca272c159811685cb14bc290873b0f824cfc01f87df308260c416a83ed0b410ace2ed824f0e5242cc3768787051643ec39840dd8dda0acc36286c705160a341848307035e0b940b1839702e21e0438080eb13be10c438480dd1ca10b961838309051a0acc3638701049e1b14172873113be171c30e80eb02e239444118780867f0ad487642e5860e1b1c3808430856b42d4bf342b38d8e1c0436286ed05160a3418381b1056610c44a142b38d8e00fcc1886e50b3619e4949828b0e02093c3658521056611cc43183fb071e1cc2159c7010e625df4224908684af1cbc120424f8d8e408412b8dd7049e234436390212b36400c9de8e0d1a661b1482d86cb1f32120c372873931a260c47b29057001a002c12e921f0aa6221c9558e5284af1e1c127c6c7049e40848e5959d1bad093e36390368443266c8e58e231fcd0836201824c83a70004254848304da1c4c1a48025101a1604d1489550dca01641224135a8de03ac066c4830e261cd404683d3041a1af444885ed33ba0fac20f83d88143020c04680010952120c29680d90b9e05a424183370a5a13b428f86ef0b99020e04780010952120c275852d01b2173c2e681692cf5009600080a10106067c09a80cd051a009404180010142067c09a80cd0952074a066c4a90dda22e444e887b1c124ccc7474083810600940588483104e0eac00084a9159205b4a3780a104420c14066422182e2277c02681b98e1228da0d2cfcf098a3ea209ac15d00ba067c47585ad018a15d2041c08309810096ace80a1026a0004254889d103e009449e811712a2548cbca80e8804b028400084a9113a207c0d2819f07be15d40128116834b028409a80010952227440f964f022d02860508135851204d2050c0350d76120c1368349101a01640dc824503560284252867d215e4f04a3a82bf0162207c90081a50441091624199dd0b8a181a0dcc0a1006a42bc9e080010952174c40f819f02c6045c1ac864f1401028635d826d090600d4252867927820afc05880010952061422f946f07a6439c3778ac91982067cb12830701d610c44998e171c7238bc9c88e588003120c010808b010a023c0009573014206e41368349048a032c1d584a521ce19e496f830701d610c44998e4083730004010808f0116128c250874b037109160508021010a0004ab9808f0116120c06582bf0d7651d4252826d0cf2207c2b0841725be07e42908c75048a564408b8f0d1e221d1c7874245802e1ab455e830c819715ec25685810aea148443140a180420004047946f02c62ffca8e88b308aa0f9c2c084111059011e7ca904b05ba3932012c48304da0d2413f8289010a022cb279977056a058ca9181a50142174a000c02104fe0a240128047011e02142418001113a032c12283030612045cb2782b502c6548c0d285d308aa210c2ba80a181d24a3405042458042009402380010196023c44e808b03a6045ccbb830c83a751bc18380cd926603ac45d40cb8512023c04286ff103e11dcce2999f0e1e18da000c27f04ea0a240478085090616c499080cb019a209ca3784f1060e03ac499940f25be10c4bf38e391cba38c472f80011c5d0336047940f05120334065808f010a4c842ba808b0906067c2e885fd103e4e84a8980e3010a162400b80db04fe0a2404792df03a65f9c3eb80a12a46088608b967e83a7207c0d29851022e5bdc1ea40cd811e022c24181ab33ba) (ReplayFast.packedGroup 6 0x42d42d782e529ae0fc413f860a8117008c098808b07861bb2045d0b5051a16ba011c131128e14b434587870d1604c440d81ab00ba0a3c337933d08ba251c2f98349146616ac3c183670a12163c0858323034a2274137808b002e026c15f882d022e624422d9617061a22bc155821500460d4c747402380460714001885d01750d4e1a984ab1fcd0d4e47f863e857f1a2c098881b035601741b3826f051e4cf451982bf074a060a15fc6190b8e113433482c308d909be098828f0d164cf44a385f3113a206c0d5805d1466042cb1292b9127a00cc1378619083a16541a987b30e3e11b417786730dba0afa137c131051e1a2c99e889d0216045c09885ab0f0611744a385f3069220b4337868b103606ac02e852d257209bc381828f267a22bc49e889d028e20342af8a330f0a1db42be810b08b61444aee80d50cae202c3c984ab0c7616fc47e89012126212c2ab85dd0f9a2bec0e28e868d1704c414781b103520f0c37689148cdf15d422e80f100525c6409885d70a5a0f04c0b8947006a42d2330c37f0fa5196e02d87768ca31754328465992663912329c0ed1111193e29599ff1d2518de09982b88c4b16041a084108be3442c03390dc86b70d6cd2190d489c71cec1fe84e3221d154e2a485531c6517b66568bcc864f244419399e08bc7185c3088a2e8ba3117409898068adb22ac4ce434d8f660b0c1a644c98ada13222e6c4ab203116be0d880352c490f661ec8f0a8b23045c7bb4579a4ee0cda2b5c4831079158e6c389cc81af289c06b89b68abb0ae496f889c8a9b0a3c4aa8e6707fd14debb78a188a27132c277803f0de9143e50e84be89c70f9c3ce44d587ee1302268c563144d133e47588aa899336346bf44c3b442033c2d644b5895623ca257c4ab198d128e07b803d002d07b60f681ef08ae5ba201dc03b007e16b224fc521067d0b8e07682e2882307a41bf847f07fe0a3c092866d0b021174241833f0a02140c29185250822019c2f18c69096a466c2f081e906fe0ffc93584ad20fa180441683e707d61fd4aaa4411851e19b41ff926b097644a436988b10ffe183c91d803d095a0ae43ec81330e0a0f2c14888a8824b19b43be858108ba04940988d191576120c1bf9a2d06820ffc208833f08ff304c69195a119e1104628085030d0a12d400b436788ba0494ad342b58b0211742419a29344e025213bd74722d20f0415a40f3860a03cc37684c1124213943c3841f01f20c142a884f10e76209cbbd801d0c1e17cc241956d0dce4d34160868106ce11bc2ae95d904ee251c9f88d6306ea2604218864c86cf13c423e844908621cc46f189cc85c710c417142dd8862398213bcf6326ee54a400e422da76e43fc5dc41f98622612c187419792ea2ad44c194ad12ed0626177871082af27341d68a1880a726740298a3680e701cc03a8157239640c2039c07300ea24ec808415780e601d449d8dc680ff01d4039807f1b7a371c2648dda80ff01fc26a91cb204901fe81d903f202101d6039890700e61e04792807f2a9e4ef4693811f02ae1f0c20187012b7e01d42d6813282af1bb4aa7905300fe349c2188157101a0b5402c8075215a0a2c0cb8977126a2ad20abd059060e071a03fc073050101d613b865880e701cc23f88f911ed01ce039904902ae01d4039807f1a4e620c8a1800b30621dd4290857a82af01cc47c900680eb01cc03f80751a4e055c2ba873f1fe5055ec87848303f21984006800b09762dbc33c849f22da189203fcd3b00fe33da03ac0731b62376c35086c900ea328425140758d921a8460d8d273106450c1ae800b1aaa12943ba85211b8e559403a407380e637420a9d8b701be1b4ca1781f90976002c33040df84da14844c940758a9a3782039c41102ae01cc03a84d52062037c2418d291a4e49ac7cb818902a607e64b891828313120c2d884d5206234a403b8d2704da148430292a90b86415c76b85af03121d6c748933f20a9037e25e8f970d724bbcc878ca326723b5c2988e4f20a6382c16e809d01bd054e0a98e9082af135436d903102ae12f491a84bd1f2e4bbca17990f19463b5c82b85311c9e01544858e0a82af13548188d291a4e120c39c8f6104d6055c22e85810c0a14844b784a3001a002c5b74157a73e49ac7cb81f91c16120c2d88d291a4e09b429086052552170c82b8ed706ce015444c889b10d2497c0ab8c6b1d22393c01f822d06b9122625c84b70cf2196a22ac4b9096e004cbf944118db622921fcc455069a413c0c28f2b07f21314208927d1f7910460c7819508210fe60c2927d1f5e063c0ca83f888db20ac8104455869a061401a809300ba3b6c93e8fd7031e3caa208cec91cce3a221fccec31cce3a121eac195031e0f521eccf2309923c5a1eace8727f23b121e6c17d26ae0f2a1d8c40d2c6d0e2620692ce84770f4438d83ce829720b4b8c83d0829340e46ec91cb2045037e06f81490296225a06fc8411076226c430823b029e037a1c2c7c122da1f7a1b0c91b03010d66241845d0b020cfa1a7c1810697376482895a120090456414811527c50cfe4bc8348847322ac1d8873080530cfc01483f726ee01e411c857525be07a211cc02907ee4ddc03c834e80530cfc2bc80290d3a43bc03c85750d924ddc296822113161cec1a0872d1466230c08b93f929d100a611c8ca7069e0d2c2bc833f0aea)) (q (ReplayFast.packedGroup 6 0x28600480cc8137026c02b88aa81371b2402b809b301206ba04dc8f909be015c1e284c711f2136c26f83c509aa09dc3b286c90782015c1378083af9a12fa02bc0a100ae0d040b680790b86037202bc0a1072e015c22e80230af6160426f84e5020208d43af866c80af02840f381dd28de015c1e083c501065d2423d847508de24844cb809b01e6028c1c396390615020e0508057078a0f04006808327fa11ec051c1e708ee13044cb80d109ca4df2041c0a100ae0f140f3946f08f603ca02bc0a1010606c406780570d96028c01e80d68147028402b86cb072e079c06783910106028c9cb8009024f36144e640a38142015c363870128de0c1421e865280af51bc02b841f060a10f435e865280af049c0508083035e05a41cb81e700ae120c09c88e5021622442f08421014611da09cc1270142033c37386a3010606bc0b48321072e079c1c881b102ba050c00486191b0a0512093c0a1019e1b9c3518083035e05a4190839703ce0e4413b81b10272049c01b81c10012361431695711c25070620f86bd01b5035e77e89cc819f079c1cb899f061202840f3808303620e5c06b85eb0b0e0f4c56280cf01b7178406140cf806e033c63c82a681af015c0508083035e05740d881e703ba120c06b80d1006e45f408581d081af028402b84df046a1b8404181af02d2079c06b85e103ce0e5c30c847081af1ec48748009060e0336218905280af079c26888eb00ae033418480d100120792066c0a1010606bc0b481e70362134429685130d92273412c86e7120a1a8cbb640a181b603341cb8135038202842af8483000212a432f819f0b9e15f42f080af0dfe22441cb813503a651bc00480d6819b036c1cb80cd026b0004254848308ba008c2c0933112aa067cd0e40cd81b6095412f84f1019a0bdc09a425f83a60a3212ac02501b5028606d8001095202840e641c183a61aec27380a082530f1403e40db872e04a41e083c50776036c45b847b114212b42f5878b33fe09cc2b140db84be09540d48129072e0ffc1dd81c1078a0f044ca94392216077423d847508de11dc49080db2972101423882bd0ac5097e09483ff07760f141e08255132a0e5ccff425582520ffc0e083970342172c32f8244838304a40b3c26d025b11ec450412983ba120c0d881af02ce04b4011841d1842070413681e70c0e22842e1812907fe0fc435a41c1825a1864085828c825b070409681af02d206c41cb848304aa239444885e10842133c23b86ff024e028e23980a284ab03dc0a1803f07fe172c122c7010185070609681b1072e117409583d3018504be2188e26825b06bc0b381b101ee07741cb8483333e079c096812f048904b63c58143007e00f41ff926b052235ec316887b209904a61d581af02d2059c0d881dd28de120c0968c2103820a4c0f3860704be170c18382a307fe30ec252867904aa04a2149c10b07560a361cb80c284bf03b410cc0eb111107762f780f9082d057e30c843101da1074011810b02be06f439485c711d21924310844d02b2577405386690e6245446a8858d0c0e030a0afca3302be112428e8317101a10740758619086203b431d893318a631442028293147242ac4f9415f946624cc4db86190862282ca5a8a38826326844c889870d3252d2081c309158a1c9415340f59206156a04dc4c10c124f7406d408997921e645f84023821604c401198130cc209bc0448619078242d409c84d10626021c0ee8219101a026c9c5944709d60d9c147877d0f0a28cc61c815f060a03d4076979f0ae21b6434282a70e06097c08181930c36106c218909484bf03b40b5c43120b5057e1e0841d187a669c390830a8137008c04483c1027242d420e813104de604c22e872d082e026c61e8319334d026e01180890782604c85a8087026214b44a3938508ba16a43c285d1082e1cb40ee81bf06261864137830501ea03b4bcf8571334e1b6423980fd0fd9022601198130622008cc09813108ba09bc044825f02be026c3d9980b0216045c30f872d105a5c643c199b10b56125426c84e50e4203b4a5886d882bf022412f8131004609bc085815f02d509be3688735035505ae098816b0b561e141b384030f8602240119813051a116c115968d09e60234137428d826205ac4a385ff06ce1f0c044802330265f140c1416b88ba100c19b808904be008c09898130216139c24a81b10352057c0b59627022d057e0af811682d70edc0c18721061d022609880230cc2117424188a10e32105c2c0828f2732310ccf48785092a136400b882d046a07040b5808884bf0a3409880230cc2289c22e825f08060d2440685db143211ac1a9c8cd21260afe3da8a36851b117412f8403066e1f0c011981302620e6485a81ab0272021c9c5836704df0c3c1888721043a669a12fc2990137008c0988727076e20b418990b4811712ac31d951f0ab1008e12f809b101a01643378023026209bc40d81ab0b5e0174ab9808b05aa14848b6827f2c99022e011813104be09bc40d85af0cde074c99e808b08ba175c306830701da261212fc0230cde5c6412f852f0a5909be09881b107860f040d4809b101a0164045866f0046126422e810b0bae20b416a824504de62441874245848a1f22137d2ef022e07fa04dc45d0216187c48d83490806026c1e082e4813711741a484031236187c01181310216) (q (ReplayFast.packedGroup 6 0x29e004830e8147002408b4089823e08cc4144085801211dc08b405181360224042808f001228cc23b805106921c3420186df04ae090425c80eb095612d472088170cc50146260808f00a1026e00088a1095268f2044c08f01120ef432e8089011e0ccc1de81ab1df6227499f8f2904ea09fcc6a91c11dd102265198085011e0224201834908ba09b435d809b10da0e5444e409b90524c847bb40899466023c055408387565c4203fd33d07b1018e136833680af24cc45e400980ae002451988ab0252018c03f8a0b133a175451c8083146e05fc4ef83050612057c4f989cd035a2802041c3f7084623a423e89b708961f84a5a407f80ae0024455812909fe0f4c30c86bd08ba09b420f847080c7018c30e805711560eac1e9861903461174136847080c7187402b88ab00c613040d1855f13be01a64ce85d5146e257451c40638c3a171c02b8009115604a440680c3136e26742ea8a371472186c20d8c9f190a257c4b287030e1221c4849888313be1f4418283090eda03b40af80eb13e624cc4e69a0121423d1471c80b3028e1e1c13181d68013018c034847b098215d4136805714660f141e98283077600241a693390e6221ec2ea906480d3018c02b88ab001206c40d780f725de132c1ff85750a4214c499f803f04da02240348143083a1ad4c4f82d52d0d01a6004805700c606bc97784cb01f20ffc0d880690e52113404140698012015c03181af25de0ffc0d8859b099615d407c80f700d20b54051822280d301a4031800900ae06bc97783ff099615d42908531036200fc044852f00fe183c07b80a30306026c0d193c51af62e0c3848b4e8147018c0048057035e4bbc265857504da0f4c51981650699026e3569127157a0c2a034c00900ae018c0d792ef07fe06c42cd84cb0aea1484298803f011209b41e980f901ee0c1c14880ed00d2088c3948218811309b435793c100464f9c7f24083807e06f4310810f0d1d018e00480630106015c45584cb06fe0eac1fb80c28107002403184cb06fe0ffc04180230782535c9e998a930a1020e490800900c6132c1bf83ff00ae22ac04185c711d21924310844d0c3e0564519886b01424f4c04d96e9060e0c140c497110e4a1eccabd8e0d0ce6064c04487071b29026e004806309960dfc07c83ff00ae22ac25381430cfa06c4b9c93c681071afc004806309960dfc1ff80571156020c1dd861d0346358c0d881af01a248bc1f5803f02b60bfc0a180ad08ba03ac1e9830705de35ec0a240838012018c1ff805701061eccaf183d30bce147a041c9210012018c265837f01f20ffc02b88ab010606c40d4847508de377405198670136183c3bc9739080a1be43ee409b89960dfc12240838e020024265837f00ae22ac3d1801d0185018e02b88ab00c6130433a84d901360f041dd80b504de033405393f119861a043118082819b0f0402b82832242100c46297cc814f11bc23a8921098203e42028701014e12fcbe680c30c1e1be4cac40a788de130407c89210cfe029c31188b10fba183a05ac46f08ea0eec1e084c101f2248402b88ab034201ac8bb84bf0d025ce420280a10c42060c07f8947014f54a4051c01d0489028605382e90e3d026e031867500ae4be44558009036206bc07b806b22ee026c0c188e9089a187cb4e94d70286107c01e8d7b05222ddc5ac8b8315962d3ca4e8b7c813711241c783e91ac5018e02b92f91156002423d81b1035e03dc035917700c609b41bf872d03d21fbc0c1848d1a0a050a031c3ab07ee015c45580c28013018c18380090bd617cc1a4847908e6209c1e985ff0bfa015c076809b0c42577498480a70502101438987690205026e00485eb07a6015c2f9834901361ecc031830908f606bc0d880f70a5a22ac4138183014601ac1bf82808137018c18480090bd617cc1a4847b035e015c29688ab104e05948b180a105021c4c0514063801217cc02b88270dda1c4c296916f014222ac122401f8cfa3072004c057003e0eec45581b10892026c05083250c3a03d414080090612018c051c0d10e02036a004c09b0142007c1dd81b1050203d402b88ab08920c94004806386fe145c3f781428013007c1dd809b014218740d78057115605940d88281014609dc03193352d6a03d4c55847908920c942e3839109a2049c0048305087a0b6401b814308ba040432c40638e0245ac94283050d4213bc1bf80628147026c050801f0502015c455861d0e02068c33a806381a2036a00fc09b00ae22ac140801f0e260dfc28b86750e5213bc3f7847b08f21a840d881af250a03dc0c1814300c60c1c0af4063835e018c26a80a10e025e9413b8653060a4374576401f813602843808057003e4dbc39880a3060a05aa051cda70c1e1a7a00fc09b00ae22ac050801f06120c1c06887010e62289c4ef800914661a7c82b88e9253210c470a80b502610286067861d019a015c051811f06fe035c06c83090e4a037407680a081bb015c455840307561864462847081b31b1c373855109e218ca06bc3bb035e0e2c0d8861d00ae22ac3638307060a156c13b83910dce62ac00480d10c6636141d595710c4618b470940cf80ae1eccaf18335060e4b02066c0a30d8e2ef2051c6c700ae130406c84d5023e1ecc31987af050613bc22492c10d0606c48538309007e4cecaac851f08f20c1c8b3894f0552) (ReplayFast.packedGroup 6 0xdfc34e871681b70c3c22c81f8818f031c000837f05a61c5a06cc485216e1ba412e8cc8818f096437d80210002136c136837f018e03042478529019a4be4bfc40d7826635aa066c4832e1212c43f58a48816709b43428715316102c600485d6814709b42bc402180020964010837f04da1b2426d86a30d0a140433282d71289008600084a904b2028c03084dd00665e9c01084bf0cf2010411240a380020dfc12c81e9091e12449c394c30405010616682cb0a15000612c80011e82028c00480b1016613c402084b9096e4bbc4c0800b0cf2089418282e28083028c24180b309e223e4935825900023d040588c070012006c020826d069211cc20880cd01ae18142e186511301035e12c8f410012140ca89806b09461d5a066c4f1001249ac8bb85c10da6641c3d886490ad60e34b4b8013001643740a0843124924c4472840b381460964000826d2642002c1e990e718de03b2058c001014602c4035800904b23d0405984b7130219e461284cc8167059c05140b184da04b425c40a3808223e400080a30162120c12c8f4104da035c18882cd05960b242a1850303b202cc03584a30ee502ce0d788530c6d02c693582591e82006c13684b9285e4ce425b92ef0026002c33c839301ae530c9c38225044e17c4b1983512cba06bc83582b2814709640008f4111f2010405184b9285e4ce425b800b0cf2035c113822504ce0b341658191105a0d3a051c25900023d0447c8041016602c440f83c9068e176405182b88167000412c83d106720f3c7a0801b11f2010423f80d708a24c72000c8f9019a120c93584a904da09640008d7b01660362000c001012d036602088f9019a120c935826d04b2300c6bd81e90ac2035c06d80d900d6170c30386050a4a4df41e783d102ea076c31b40db83d2158413686d32552140429186850d62036c058837b06ee4c7a06dc56107925d3c19e84592639036624180d907920f3c08582b910a6045a06cc0b108a208ea06bc259061d0336935933d2ff102ae04b82b50049010612c885504b2010436780ab019a035c06c826d0a824c8403585fb2671036612c86fb01224b6c9358c032672120c136852d0c09035e35793c1270e365a066d32100164ce424182590df649ac06686470e72301c9e197e10ccd03362988cfd264201ac99c848304b21bec935826d180635ec06f80cd016655dc2128eff0791010612c86fb24d60104bfc40cd862202ce23d8348808302cc29082590036191c3578041116e089499186850da60334241877518d25562066c2590df60334004898101a701dc36e8dce819b4bbc65185312b7a645c12c86fb24d60c3c0fc891704ce0fd422b80cd05aa008c0998836819b28cc29895bd322e14842d081a9099a04cc0cb40b384b202cc06686af01a34e1c10140cf8c0204ca066c2590df649acbfc40b584da105a059c2590df649ac07797f8815b172497740ab8d4e09c2054c2d326d5029e2778220813f0ea44a0408fab7e4d7406987fb01520b7c1964089833e00a2042c3fd011101260048824807b0024047881f04b200a40d781a90732027c1a3828506de4f6445b9401184a00f4a2b83c905720ffc33c837f010a12fcbe682c908ba1f9c02440858012207c3368143002a16240868084813f00a40d7839903520024047881f04b2027c24181dd014e51344a985d30bfe02ac6b5837d252a5f341a2833b228102ae004881f01561bb2053c08f013e029c12c8029015a45bc6b540ad811e027c01481af0732002440f8259221602c4055c1e7010a176c02440a7890600a40d78259001214b40db834312a61eac1e4910b08ce35aa04fc029011e027c7748f2304d635ca04fc029011e0964376809f09be1b2494b83e31ec624dc97c84d11861027e04782590dda00245198029035e0e6440f8f7725824b0c350869d0c6613bc4bf837f0091023e004808f103e00a40d785db0732029c4db8a19133a28dc50081b50872214404f40a787862732047c029035e0e64042c009103e023c4db899d045e28e2014c08500fe1c4c20180290012207c08b808f107e267204dd763157d023e0048a18810b002440f807f0e6a06ac082802900a220340428a19136e289c4ce889f18ad0236004882d23621f64abb4085801200a4412407f80fe12a4000933c80ff014440680590052002403f82d505be15d40e98a331156023408b8f77113a323c04281ab00fb0a2403e408d80fe15d40e988ab001228cc014811f0b2102162908605119e03ea03fc02907be021400484cf023e045c03f408587be28cc2b388c280531ca44298009061a00a439485b300b6214c07480c10e52214c004830f005207bc93d8051010a1c7441640298e5207bc1f388530b660144004808f040a026c046802909ae09fc187409b8e52214c004830c811f239437f95e6810b0024042408d8e52214c04780a6810b0c3413f84d680a30144042872910a5021626080ab0136014404381bf011e023427084eb0e6a02140048f2d015a1e440e340ad9e4600245198efb1e5a3ddc13784771432273492b83a1074e09a420188010bb626d41218ee9118a0474b4b8253103102ae055809b098203c499e826d0692100c04280ad0136047c3d9889d06e2556c0d5933f12b502b607880851e5a09b41a4840300120602055c09b267a002451984770b2101460048051061d)))) (q (q (ReplayFast.packedGroup 6 0x145c4c082592f4a034407a864d0b7a152427b40d184b226040be855b243603d492440b983ce025604a80b5804200041ff84cb0a5e183c1bf8073003202e418280b513061c2453c40b980420004265837f003209b405a88d90dba0f4c076904a816b008400084cb06fe034a059c133248d00be2018c868037096400c801b079e0f441bf826d061e0c4401780b30042006413681bd0376180c03d81330e0630042a082cb18e102ce12c830f06220a742288317263a5764c2c85f7105a0c6a00dc0210002145c1bf825900360c3c188802f0166123c05c8c07016902e61878451062209b437386c722be0d6c2eb40b584b235ec06c90c1116d02ce010800106fe029a017c37f00420004178824926461a1424780a68037006c000802104b20dfcbd2401b84b20c4400c813d06fe0084000801b1b3a3ecc7dd874d0e923edc7dc82cd25063d1c12e8f6c8037006c00c89808037096400c813d06fe00bc7e3854b04b2006409e8ce519ce0c44187802105de0bcc7a782c90082146c24888b70036631418f8179099900be12c8311061e006409e802106fe152466d8cd90aa60bbc179976d0592010428d8491116e006cc62831f08690086136801904b2028c017973100424c1c20b817b0b6500be12c8019004200040179307012e028c276848f11da09b419b82bb0dbe10c448f40879e463c9c3a68f1680af07d44cc402f84b2006404380a3016609640008019004200bcaa580b525825cc4519827d00ad02d612c8019010e028c136869d0af100be24182590032028c03140218042006412c80a304da1cb2010c01904b2039c00c8259012e028c0108087005e02d429f894506221c5438e8d130bea1b2c06d80f6816b09b497d8578805f096400c8087016a025c051830508960f8c24e8937005e5b9c34e86eb1a264c5421094a521ba18bc1fb81708043000405a801904b2028c04b84ed11da4c5424780210a4e034205ac2590032028c07a831104b20064051826d0e5a096400c80c70172028c05a40c7af5224e205cc01904b25cc413e80a301ea02e400080c705ea4d1406e40e382663dda06ed2f10475031e05180f514660aac04b85092646031c0438041079e0f447168451064608b40fc88c91041031e05180f5012e13b4476848f262a1a1406d81f90db211443d940b984b2006405184c08037006c45b961f2711028e1bf8096810f13a404b401980020064043837f014613b40538041050d028e043837f0032096405180b181de080a051c01904b257b2043c01904b2021c45b80232781021e000801904b21bb41ff803300fa0224b1240198162006412c8087014613a437640a380120c4405182d301670f8c4a240b18162130400080b30a2e006405882592f4a029c350825925820024187831104ce20b41ad876b00120964188830f04ce20b43e0821d04da1cb402482988167025400c40b1810e006204ac2590dd9021e12c837f0dd900660008019010e132c29883fe810f0064004800104da096401781d300fa0224455802900ba22e41bf84ed037e1c4c396848f0a720aec2fb96f11c5a0c3c18882cf0d5a03f441a840522820bd477a9a131e86095c3a8858b0ae50086125809501610066000801703a601f404488ab00320dfc27688ed0eaa0084043409584d2098c79f408784b20024188837f091e09b439686751dea080c15d880d04821f1c381871d14321aacb9690e3331d008600c800106fe13b42478017037e021c476800903a628cc03e8259061e0c4417382ed05de1ab40598e2d0daa0254134853d19be008204ac1d314661dc4692802181fa0b4410140198002005c044807d03a6002428482590dba031c02f8095001e006401a88af034a3a3c7af832b061e0c44010919905de0aac99188bb013a02e442c885f2ffe223c1098bb90d0e3b043428249334d031e0008017011201f412c85af034a02c413482631e7a131479d40b19ebe096c7ca401784b2002426583ff0a5e0c44abb842d084a0fbc1f683e9002e02c4265837f0dba096400483110dfe0c3c17682f107fe148413680c705aa03744059135035227fc46780e281bb09640048311061e0a7436140c7801222843c88a33030205cc79940b1802e0964010c00903120c3a00bc4cb06fe0ffc297800904b213241889577084a12ac12c800909960dfc6bd898d14650006136825900020dfc01080c7002e002439680dd0d9e1b5c90180b10a82135c0e481f8816300041bf80170012480c38e826d0161037600b80090002037424780c706fe02cc901401780020374247848d04b21bec063837f002e02cc90185e10e26120c074c4bf127e260200bc00101ba096437d80c701d200841bf86d71af6005c07ac47b0981005e12c80dd0df6000406380e900421b5c6bd86cf0cfe123c00b840301e9005e00080dd04b2031c07486fb00421b5c25984910da61b3c07d80170e3a480a00bc37f04da0964a3b931711c2005c080831081f70004063837f01f651dc07b41019af6036412c84d7061e035c17e961f078d03ee063826d02e2625c12c8001018e03a406e86fb0dae008406b872901ef20b447840f589fa0f3a079d0c1061d03a636484db1ec6142a06ec001018e12741bf83e2818f0374063920281bb096400480dd00c24d8a06ec0dd0042000433a87130f1e11ec6bd40dd80021b2412c86e709b6) (q (ReplayFast.packedGroup 6 0x43da003c483080617a42f98007285e1b4c26c92d50b49001e201848324ae0b543d9837b005a005439483ff000e12544c086d101ea4a740c0891b27ee249c1e8813b07d610b48ec94e3061900b600a8483080617a42f9802d00de016c9a686c7177a1692037c4df11f1016e2418a330e52038cacb92d6805b00542418a330e5200b4984805b01c6231c241802d2612005402d80a70d421ca4075845104f21c6c96b405b890600b498480a70d42325a016c483080600b43198c96805b00542418729005a0f341e783cb04f601bc94b805a80df17a42f985a52ac2169a02dc48314661ca446180e300de134406295bc805b120c51980150bd217cc01686c9252e16941459168805b100c46180a709a21a8424682790466250c86f8430802b120c394817d06f20dd400a85f90bee0a2c98f401589061ca400a802d091a4bbc05984ca802b1ca42418d5f028e0e6431885e900b6203416a84cb00d6481c9118015098604cc50c899d071226da02dc05b01fb100c0e3405b8e52120c2b784031e5a04cc51c959707a2016c18189df144e53d450c402d89061ca42f485f30b4e00b41ff40f581ea3cb203dd02300f6418a07dc4830e521fca07bc5f90bee5fd207acedd031a3762077c4d120fa2864394840303f626ec10389a481cf184c63940df87ee246a06ec289119207e206cc0d90bda02c206cc00902fa1ecc76d40d79416053c4db40d382ae2602068d73104f9033665e89730dfa389a060c3990ec20a6a05dc96d134607ec4e240b9943226740cd8a2c816b28640fd8980813b03e43888133013a007c24180b385aa001a04ec729003d0256472906a808f011c1b595a106ad01de0d489ff028501d644989c480330dfc00c405582a2069a028c03109c21302018c03100aa00a44c0403180aa061493e8185013a130402880551dba01d4018953b0f3e063c26940759dba01d40c5818f1ce101d60c38f0280a3015402880552b0a03c4136834909061bcc519405580aa0524157809506aa376202ac0591dba02741a580771a6e3764828903f204602cc83185750a4214bc298926b00ea383c7cd826500aa225444d914724be487c6358f671caa191c3ba8ca28167376481f90231a6e01640a94077813a0d2c76e947b267e00fc1a580591a6e37648309051207e01dc8118c5b00ea1d1c82e97ef0aea4ce47cd80df0b62269c831409d813a05b4519807b023e418a058c0091301027647c9022812b450cc41800b0efe60c2046d2a9224101ee2da8edc80f313040038489267a0d2a02fc8e5037610ac2869a2080b724cc07682dc809b00dc1f2850d2bd1011601a96e08083120c478402d80d6488a015d2d30005008644888e5103e100c0b0802125a6000cd16802b0fea08d42e9858900ba560c3f1402b9122207c01092d3000668ec013d27d09ea0692010c891103e0ffc4e5812100f1007e0dd85310c0216b421388cf0885006e6918cff207e304a00bc57504da0d2420180030a6214bc00388ab0c8e006c01a803f13fe005c0d88ddd077a47440ff401b9156000c857895b05c9001e5198003003663444c0801f094209b40038348803f00d401f8d5f0999006e519800308ba03c41a4852f000f100c003813329360604379400789563c2a001c1cd07fe28cc00281a50006022404b825904fe0ffc04492c900be399c00281a5000e007c00d92f3080213147c2401f9d8a131475f401b912a451c1ff8005034a399c003808925920044018801b115a238c02684ab0d120ffc04492c900623f9c67f8f570e9e00b410793b50422408c15583e106465e248be99bf0b3a218a00dc89b07fe0224964805b1176011404e84ab1fce009c420814d1301001e1ff80892592016c45d805f008a3d7c80c8ffb1daa3e5434d802d1262225444d910d228e083c10882ab064666fc2c7848b0a122604bc4814d115e0274420400580fa49f2001ca330b9a007c00d83ff039a00844688fe700f63d5c8d7832b04d2221c445888d0e8a216c43388c1011a3b1402e80951f0a1ae444e80410006408c4569583115631b402681cd05be0b547ab826919fe0ebc3a3835f06c6407423686cd243a1fd48bf87b90d621a0c8ea400380560714001811309020014003823701760b6c8ab409591a201ec1ff971704ea22bc04b88ab04a22272046c7451fce00ac1ff92f31f0a5c5c13a88af061e0bbc45d809d2ffd01ee1cc83ff04fe00cc5a1404188c24e4200fc3ff030a49f400f81a480433a0c2628e8680370ffc004898124fa069400d801f913a065447d401b87fe002493e81a51302399c324889d031e3b5436083d48033006400d80010cfa09642bb8491003e132c3e286830d0209b41878311053a0084335842d21aa333439e877b011a14a406080cd25f24ba46018d7b06e60f22010c26d0bad006e000867d04b215dc24886830d024e2445b830f29864e1c15e880528ee006c84e88f08033006412c8001003e0c3c18882ed05ce006c020842522a201ec69c80208083096403683d10165008612c95591816091c1e7401b8cfa09b4020938701de0b2445b85410c06454200cc2590002007c3e2867d061e0c4400c93870162010200cc29d04b2300c6bd80d708562d4a000c0190002006a00cc2590dda00644c086dd004201dc6e7400184da02541bf872d003202e404a802100020dfc0538491016a) (ReplayFast.packedGroup 6 0xc2c00383050892529421080150bf217dc2f494e71fc620541b9402d80a2001c23d80150022120c00380b100121ca42a38fd301a200b2028c0070cbe00ac00c80150022120c058872908060ee418384310a8e3f4c9fc802d8332374a00ac011000e02c43949549000e197c2f080370dbe100c873802b0012120c92b8019060e00548e6822700da0bc401684c100a2028c92540518806439c8e69426805b001c00484830e520b5423d839327aa0344265402b890628ca008c483002228ca00cc00709061ca420182c301b10046008802d101e001c3948009090600ac0be801905aa147422480b10bf217dc51b89b71402183c00e842319d21c0c3b6847d2efa21f41cc8375139a228c45a8405294e0b044ef402d8e5200ac0a380111bd226da00cc02b028e004400c84c1101a58d4016402b800e02c439487411d41005600384490012120c39485f919da623c18b841d076634146af891926fd001e3948403002a2d1c0038051081a00ac84140518e5200545994007800e1ca400a848311562afa00ac0070e52120c4558117002a100c0288431038e53444b2888302dd005602887290906001c455840304820052028c4031472120c00388ab146617dc223802b1432205cb4280511196189c02d8ad313220874181898f1a42262202dca190056205c02888cb18ad01460158007088e1ca4318908f03c600f60a3803c809b00a40d7402b800e1ca40244007800e00440168483146603f402d8017ad0a282a003c011005a120c519800701fa4a3c4b28883016a33a44c04007805a004400384830e52100c3c980170f1e0e4c0a39207063a0e3c22884311266071c0404017802e051c008802d003203f405a96348033100c2ea4017890628cc3c98017000e1ca42018019009a03b42188933005616d4720404da74653ec14d402b8e52100c07684311266387a00cc793000e120c29e8a32802f1ca407582ef002e001c24187290ade0e4c06a8011005a0064ac6888312ca42340168011088e120c40b982f0e5e63a200cc011005a120c3948365125a25f4315401789061ca42b797a901d60354008802d000e100c3c987b30c66114400b922523225a5c41986c700320c0c114958b172a5bc401580cf286500ae33f84030bea20340c092bf124e1c8c18a95288033120c20180070f661ca42b780eb002e489441986c708a25a5c31997a901825b041138d7b01763bea00bc72905de03aa00ac9af01da03ac0974011880628e2003c0190516006400b801100560054003848331ea121c0748729002204cc01586cf002e021a00cc5e9002e1ca400885d700560054099800707a20f3c02680190ef6014400089cc80a3134478b4019862e17a42eb85f90bee1fdc00c8681139a00040798752803317a42eb87f70852120c3948403264e121c170801921aa01d2026c6c91ec645a43fb402b8e52004400b8133090628cc01580a709961a8402692c1239a038c2b780cc809b005c015828b099500ae394848300561ca400884831466100c07187b31192495c1bd8289018e07e2015c28901a1005e16a8729002204cc20181c71e590056008800709061ca400a9883267a122431b4015802a0b5424180070e5200440998a33002e15a408f89cb01c6357cc1840158906001c3948011026628cc00a898b07b260c43508d5f21de038a00ac483009900460038011002a00aa026c4890fa900ae24180070e52100c4168181213e01e200ac483226e005416a87d50056029a00ac4c129ce03c2008c011000e17a400a804d0bae43dcaeb98f4809b00441bf804d085e10ac392404d80220dfc16a80070c0201349e693f705a64fa2026c2d30e49005600880070bf217dc1e883cf020e109c300801506fe0134bc6401580220f44213860101521302008c0110e52120c0be837506f217e42fb8015076a4c7a00ac403000e004400a818100be120c3948d5f0732486c162840713021e2c2418a330e520c9c0288f3680bf001c00880150bd20b542eb405b930201463948230802b5aacaa04011800e0e642418a33080617d42f4801106fe14ec00a882d29d25aacbc399bf11a654a425f8f77118603bc4c0402d8e5226da00ac675002326042418a330806004400a82d52936060407a805100f61ecc92b837b01b900563948403002a0f4426888072d5620b40c08f20802b00541da800705120a2c24186d131ea132ccdf803f0a1d00564c0840307965aac14484d1105a06044bd4011800e1ca42fb85e901d64764bd4906b2426017cae14007802a001c20184c100220a240a540118be617a42fa8015098200442eb80a509a2001c2418a330e52100c2fc85f723621f6c2d2892f09ba4fe44618f170f660dec1bb92270266205415b40158022001c2f485f305aa139c18985a505120be2008d27d000f001c16a8015080626040e380f4800f001c016801509061ca426581e90f1e016c24a849313021b4428c85a3011a3bfc00880eb00ce4ba4aab92ed12490046394806f12660042046c4831466100c161406f8f1e17e42fb85e90be63bfc86f96b505f609c449297870bad016e265878f090628cc39484031946260428c80111266245c16140119c4a38740c68d52800f00b424184030f660dec1bb8007099607a4a17848d099617d42fc85e90bee023400580110e52134402d81331e2d016e2f485d701ee))) (q (ReplayFast.packedGroup 6 0x824020406d807a011c55a81bb140a001c00e81fb007a117c231809f119628cc8478581233e078c507814724d21eb43d281c7008220b43e08cd7323e1dd2026c03d003a0134acb808722aa01b2043c01d017602d2036c817010e01b421880b3075226fc4d44087902e27644d2861513a901364c08047915604ac043403d808e013400e8a39102e02e4053803d0dfe25acb96908d12ce4c44427821b1922260a01eca39009a011c01e407592ce213c03d403d814e007440b809b00ea25a401e8de880eb029c00e840d00e9026e04d801c814f02e405389808173007405c82a50ede260205cd15513bd02d60fd823d134a0ea41034047808e013400e8a3913be102c10f908280c7001c0314047808e007402680bb1472205c83e872f0c820ec44ce40b3902e02cc32287432c6e10244f240b3902e26a4204998c808f007402680bb1472011c05980b5086202e205dd07d0d5102e600e8817136e24cca1840b5803a117c1d68185102e41f40998303134602acb588de88167079c023404d809a0296003801d08be09b4028404d800e011ca95804d003a117c2dd80a510ee214c0a380b8814b013400e845f008e54ac2dd8a39086203b47938201003a267483e820713bd01360038047003a117c1368713069220b44c0895103a600e40b1804d0bb207b48c09643028501d6841801c809b058c02640718a2a283a023c0070e26011c519801d00ea26ec51886430afe12ac0528071156a1bdcc3040a5803a011c03a8a311376190c51980a501660354255845f04822114507891d1e1502ce51984ab0afe26ec22f801902aa283c059887d10fe21c442485b70b721e4c0a38151156a22ac69f82412db902ce22f95ad30c21efc0388ab4814b03ac21880ed135e394203ac01d008e01d44db972d12ce213c40b807a80eb28cc00e80470ada01d2023ca33003a02840529325086203b402388170c7a1fc44b1884b000e28cc31e801d08be15840de826d0ace12ac2aa84f90c0a115480e404781da10c451989f709564074c4184bd19464cf42448046814b028422b81eb014a02cc0038a330956159c518801d08be15840de826d10a61c44785814701aa08042578ab509f218143fd8239204102ce0038a33003a09b419b87110abe0354058c4ab2e5a1cbc4b1884b0ab10296003801d08be09b41a480a501622682052c00710a6051c13683490142007422f8a33014a02c643b882c814b18f44cc84ab2e5a15fcc0f40a1800e1c4a047ca39133a1954b964081ab0e2564427915b060627ca03ac45f038e260451c89b702a207ec6f4406983f6260a028c82d0691007600e8a1900a209b41e94051800e00244c08a3904da0d242ea880d00a228cca9589b728fa258c4258069000e09b41a4880d066e03e42af871300120204a188559028e5524254816d0bc2007c45d96f107fd01a60038051146654ac4db87130fc201a40a381df02da0c1c43d8f2280d3001c0288a332a5626dc3f080d5104e28dc1368349101a175419b8009130228e4b1a95490bc2108483e890f2e0e14cc4ef9a150e123b5a028c007147219041368349101a0cdc2af85d50e2600244c084ab00a226dc0a8947d12c2258c424884b10e901460038713095616c42ea844903d6407407690e90002078200ec01d00a2286202cc3ff00364efa028ca390756235400383ab141600244c080d711e2001c1d58891133a1c043c984ff146e186c4db843f00122604047836d1402462c3958643058e1594440887f145a212c42480a914661dfc3d080790002125c4e683a306121a5200ec0511432001c0048059130226dc50580d72e3621f443888b51bd220340e58ccd0ce200744ef899d0eda04246778a0101be28b2020c04100610166175899d11d228dc20d8a0b001226040e587e90532079c32481bd00ea41bc516405180b2286447481cb1416001c136805106fe105c2828a3301625b5451640518c420bac22688e90c9200240de87e900a201a446b80b125de1ecc39890ad07f101a6004807500d2111418380968133159ccde4069800e00243f4826d066e157c04c841d0142454400089cd00d20c244ef4099827e50244c04075800e0264065862480a3001c02884410c42035422688e9001206f4136973b0ace66f44af84f92126433430280750b0e00044e68a37077e6802048c24f0c4901660488059014e0292054c567095617942df40a7801241f408b40a5a0fa023a048c00704da20341a4405980920164047d549130101664db800700b219c450c4059800e1fa4136805906fe105c18d808f105901664ef81bb0fd2016450c85e1011e024451b85d5145a10640734091800e1bc42bd408f8e62036203bc1850a0d00b6016807680ab07ec02a408d811e49ea025c2150095021e0e980be80f707dc62b4079824a0a3a03ac3590af501be0de832c80cf0eacbde405f805206a202dc8e50b25014607c809080731c3c23b402d8216002401c402b84da150a00cc019088e10e450d4019a89226b200ac30313bd00461628601006e0502003c011000e02c439484032a921754016840314721ca44db84470056001c05881510022552421085e10baa006400486310bea1474bbe84c11402157c00a8a37101e0ca43ac80811dba43cc516887b12660c1407d87030fc9005600884c1000e1ca40589549084200ac00c977d28a2) (q (ReplayFast.packedGroup 6 0x47c015402f800a4bbc00c87c3005e1fec019811f000500ce003805d04da55cc3028521066d00be02e800525de000400c801d08be09b4ace8003324a00d427184a5012601bc016c76f0053045c08c4005800e000400c801d08be0014014802500ba024cac1800d006a009cc7b802d010a0a7a016c01d0002006422f830d04ce1514010889d0e22045a013c01d0032117c08f87ab004d00a6003801d08be006400080050f8609b4014811f0b8a00ae02c84ca8053001c00e80010032117c13682350b0e003c11984cb07fe14bc03297f7061a5d341a481ff03e202743b782a4801f001c00e80010032117c8ba830c800b01ac25d81fd0619000600380190f86007422f826d0142010400288f90002003c8bb92ef00d6170c405802f22ea56fc30383e707e60fd4302802900564f040568b3e805707a418785230a4a41f416c8637042e6772014c0252e15003e00380010142006400280410826007422f80293476003c96f8061281e0094bf3880b01264b2427a803300b65f74314400f801e00640508005003a117c47c907d27da0aca014c005014241f4036400f800a01040508489008202840008019000a007420983d7005200ac007800b007e126c02d84bb0ad600f40fe95bf054a0132015c0a100320014020801d08be49ac47c800128ea129433c835d25be12ec00985352782036c148907d2cfe04cc1e1802c80030064050800500824ce4990800b00d60754000802b094a4b14022c303139900ae00286cf0032028499c932100d6075438a801d0826117c1eb80290fea544c3fe81f311f200ac06481170ab900a602a917700d64c844144005800e010405080190826001401486ed117e0a5c1f8944f33fe01144ed8830808b001c13693c1307e135c29783368053001c00e8019008202843e1826d00a24f0401481ff0036132c83e852f0a4214c430284d7008900a602880050082028400e845f04da649435b8029103e0324afc842b0dc6025c02599be8053001c13680190142010402886b7324a0014209801d066e14c401480a30096177c3c489808053001c02080a100a24f0413683370a62006401a84a500de1adcc9280050826007422f802901120174abe811724aa67fc07588a680df06f4b70872d325e1c84962808c80a3001400e845f0082028400183ff034a009483e889d09ea54ac0994005803a006422f80410142427c83e8005000622741ff8025015604cc9ae830308890016003801d00320284020909f00c641f43e1826d0c8e14bc290853109ae00140ff801b0c0a0116152935d24f61fec40582f7258a5ba4252404181420114376828b000e00640508045008208ccadf802f0f9e620c14080499466007422f84f502fa14f2022c0070082028400c826d008a01241a4833720fa01b400184970a420144405806f2b76160c8f983fb10c501be00380190082007422f80a1008a28cc024907d00da000c24c826d066e14bc298805110161cac209980107ae1f0c9f1800100de045c0de935d119e035403b800704da0cdc2af801d133a27cc2558559040210dc47a8981109e06c41cc846480ef001c00c935d01aa09b419b855f003a5b8401185c714162804255859f0ab101be05081ff1eee273473384ab2bc239a4789800504fe2804198832e80a3001c83e826d0692006400e845f08b2116c3fe805080db001c00c801d08be08ac489933908b2014608b804d80da3c9a024c01d08be00640508041008a28cc003804508261f0c136833720fa012499e80030b3214848b6806f2ae6045c02e8f768093001c13683370f86012401188b1096e000c00d82ac8093001c1368337009a000c00d8048809b001c13683370456244c31b83f50093166424f4045800e1f0c37287c918d2093c990862510160fd40654041800e006402087a70142047c13683490ec6125c2a6855d281e4fb402486248083001c00c84130142010408f87c304da50bc00192291a8a0d2419b80230fea1484991916d008a006a020c0a10082047c026404181420064209801d285e45dc1eb866d0082125c3b1404d800e018c05080190f86007422f826d06921fe43fa9323009a41f402281ff07fe006c09984970196148427e90cc808b001c00c801d08be093c0018497008a13f408b84f5000a3bea026c007003209b403183490ff2104c2af879301426114028807f026a022403e814700ba28cc49796250afa1614181804d0d5901b639989f280a3001c023826d0032157c3e1801d08be07fc1ff801b01961484467833f1466017c2be8117028e1444390804d81aa27cc399808a807b1d8ca5d40199472001c00e845f04da0144003872f0f8200640de803d003a117c389804d130201b406a8711213203b422985bb040e277cc8b807680db159c21d88170162026451984f90ee9013600387130ace00f400e972d12c6212c4b088490c821cbc2e382950e6228cc05480b1028e03542d9401994720134036801d08be006401e80a5003a117c043809f0266026a04fc01d0092026e5009155322e277a043c01d2e5a259c42780872e5a259c4278d2112ca220c0248803139a455400a408788be04cc68b898080db067400e4055800e23c4018404d803a117c00c803d009a26ec321806d00aa20341b04055803a00f46a289e3026e190c0238ab503f6117c80486a500aa283c0a38a331356) (ReplayFast.packedGroup 6 0x451380050fd2000c003880d07ee030c51b82eb073e1c1c30b89b7140210542ea8c84800f001c0008003000a209c4238052800b28e400680030016001444884ff0012260451b899d136e28b408d8a0a801b0004513800309fe002c2f1800509f6224438083ab001226043d5851d146618eccff852b0f1604fc6328c631cde165c02b8b3c8017001c1d588c4800b001c00288ef11ce000c31c86490c4206f41d5918b0e021b3444884ff089e1f0c0008a27146e2044057957b083e0c1415086bd25225ba4bb9840507020b6419c8a20800b001c00183ab2316000431080d50e56224438084ff0012289c995863b14660e742568005039e18d43274005800e18e43248621037a0eac8c587c30012107403380830d7a039418592170f2a56e2001ca19000628b40058a01000a5c643818011147210ec22f81c7000219ec513400b8016004451c843b08be071c0018a2d000a0004513800d1416003c4c0920b2eae267451981230aea15ea007c00d14160e6c204800b08be00440e38a39001e115c9e589f2801f001c005800d1416117c00881c71472547413081ee801b002c0088a390876117c0e380050002289c2e3845313021a44905899c8017117c00881c71472000451389b70c8a002c4ce8117081a0f74117908113be27cc0069375008900360088a3908be26dc00581170c8a2674206908113e6000451381c707ba277c11780050f82003410e830301a5003622f89b70016045c0008a270022071c4ce83dd13be28e41178003145a001427a853717862732005c45f0022071c51c8003145a001401c8981001a07ec500993b1356005c51940038022000c0008a270026003c00280391302087c0028039130228e440b972d12ce213cac080450015004e22f8003002226dc4ce8a39038e01d4b9640118bb60012005c001144e082c4db4003800e163c00287c10e7600040de800307fa0442001c00b1302000c519808f000a117c2178a39038e20e4b6a8a0a800754ac005898108be000c0e3899d2d4e21bc4389089119a5cb403840038002289c001800f947253d44ef400b8002289c308800508be00e432585c7133a282c51c85d5038e06cc02784fb01aa19dca918a32800b28dc00289810016004422e800f002628b2007c001001e2ffc06140139466000451387b5129a185c3de80051302002c0078001144e1d740d9899c8023001c0008a270f6a253430b87bd000a2604005845f0692004441680230002003c5138bff1466267451681b30eb9004600080051302002c51387b512b2213c40e85c714160da4500400f91ca1bfc021400b800a260422f881f133a26dc1eb8001144e0d4c03d4005946e20740008a270f6a25644278005043e56048ad89b7139a27cc63f8014800b002c5168001144e28dc3da8959109e2074383800504021e5cac0907b01022732002c0052b2e2672002ca010002289c51b87b512ae213440e87070752003c0088a39000a2672008c201330100164ac884f016e00149ae863913be10dc9ed89f3015e0382007c3a90002289c3da8959109e2074207843b08c9003620481fb0c29002e0008a2700165a9c43c8959057d002e4ce800b147200045138a3703861ed2005ca37103a002c1ed8439136e0e0c500878921e1002e0008a27081e20743da8959109e001410f8468800b02dc1c189df0f125aca001c42b0c0202f41628037110a02dcb7a8eb9086203b432d864c8003001c389801d08be006400080050022002c031800f13be000c2c0866d051e0d0403c809101124494458854f00e6157438486aa8007000c006400b808e0244001800b31060082008c00704da0cdc00380050932000400c87c3003a117c136852f0a4214c400888cf0c0a16b42c2801326520c32009c01d08be00640008005001e00a2008c00113be007422f8019000a003c0dc8d26801f001c136882f0cd60ff4007852f0a420e12007c00f0562000a007c2b1001b0034005c007003e0ffa002c0110002006400d801d00161dbc007800508be0c340d781fd0622017c25d83c32f99004600c801b00162ffc00e876f001e00140b682a503fd002e00780010032006c4ef800502da002c1ff84cb0a5e01940dc807280170064005801100ca19aa008c00b001e00044ef8a370e1201cca3a81711941002e00780010032006c4ef800502da007422f81e9061a11640fe84bb06ba004c00585350c6e236c15c80950a6601cc38480691371003e007801b0156009400c8005003a117c22c81fd25be05dc2e987ab004e13d49e099250d6e00d44bf8093315a0f5c11f80310fea0c041f582892c0a00442ef401b800a000400c801d08be09b400d8003324a1adc01a897f094a01bc007802d003a000422f8019000600d499e8097012662b4144823f003200741eb803100561fd421995e2805753ec024400f803a117c000830c8007001c99e800f0005006e00380010032007422f801b003f244c22c830c8037001c00e845f0032000400680050f86132c1ff81ff24f60a9440f801e800b001c0008019003a117c002800f849a0c32006c20d06190016003801d08be006400292ef005e00ac3e1826d0996006c1ff852f0a42181497f80ff0b1a19f408a84a5001a002c00781ff0076045c2a281f08057001c3e1826d0ff6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38824 : (runProg 6 (evenMask 217) (s38824,get4 s38824 0) p38824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h72 h80 h88 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have u56 := (R (R (R (R (R Z4898 u8 8) u60 60) u72 72) u120 120) u124 124)
  have good : Claims4 f s38824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3255,(R (R Z7751 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z789,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z789,Z789⟩,⟨(R u93 Z1497 93),(R Z5970 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z7010,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3464,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1028 88),(R (R Z4976 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1723,(R Z6294 u80 80),Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z7247,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3721,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1200,Z5196,Z1200,Z1200⟩,⟨(R u109 Z1905 109),(R (R Z6576 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z7440 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z563,(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),Z563,Z563⟩,⟨Z1396,(R (R Z5405 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2110 109),(R (R Z6799 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,Z7592,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z3284 56),(R (R Z7780 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z930 u81 81),(R (R Z4866 u8 8) u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1529 93),Z6028,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),(R Z7073 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3527,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5022,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1760 u97 97),Z6358,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2551 113),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z491,Z3765,Z491,Z491⟩,⟨(R Z1304 u81 81),(R (R Z5244 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1951,Z6624,Z1951,Z1951⟩,⟨(R Z2782 u120 120),(R Z7467 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z594,(R (R Z4767 u8 8) u72 72),Z594,Z594⟩,⟨Z1418,Z5493,Z1418,Z1418⟩,⟨Z2180,(R (R Z6832 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3037,Z7620,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,Z7811,(R u65 Z71 65)⟩,⟨Z969,Z4912,Z969,Z969⟩,⟨(R u29 Z1566 29),Z6134,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7141,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z283,Z3585,Z283,Z283⟩,⟨(R u88 Z1125 88),Z5071,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1818,Z6420,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z7356,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z509,Z3854,Z509,Z509⟩,⟨Z1342,(R (R Z5300 u60 60) u124 124),Z1342,Z1342⟩,⟨Z1974,Z6664,Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),Z7495,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4786 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,(R (R Z5651 u60 60) u124 124),Z1451,Z1451⟩,⟨Z2229,Z6855,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7705 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,(R (R Z7831 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z997,Z4941,Z997,Z997⟩,⟨Z1625,Z6216,Z1625,Z1625⟩,⟨Z2459,Z7169,Z2459,Z2459⟩⟩,⟨⟨Z340,Z3642,Z340,Z340⟩,⟨(R Z1171 u24 24),Z5141,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1851,Z6510,Z1851,Z1851⟩,⟨Z2664,Z7384,Z2664,Z2664⟩⟩,⟨⟨Z544,Z3883,Z544,Z544⟩,⟨Z1368,(R (R Z5360 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u39 Z2032 39),Z6768,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2927 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z746,(R (R Z4811 u8 8) u72 72),Z746,Z746⟩,⟨(R u29 Z1476 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),Z6874,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3206,Z7723,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3261,Z7758,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z883,(R (R Z4840 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1501 29),Z5980,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),(R (R Z7016 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z177,Z3489,Z177,Z177⟩,⟨(R u88 Z1032 88),Z4980,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1736 u33 33),(R Z6312 u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2523 49),Z7263,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z471,Z3737,Z471,Z471⟩,⟨(R u88 Z1238 88),(R (R Z5205 u60 60) u124 124),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1924,Z6586,Z1924,Z1924⟩,⟨(R u56 Z2749 56),(R Z7453 u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z567,(R (R Z4752 u8 8) u72 72),Z567,Z567⟩,⟨Z1404,Z5432,Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z6805,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),Z7604,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3306,Z7785,(R u1 Z43 1)⟩,⟨(R Z934 u81 81),(R (R Z4874 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1533 93),Z6072,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),(R Z7079 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3533,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u81 81),Z5028,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1765,(R (R Z6374 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z497,Z3794,Z497,Z497⟩,⟨Z1317,Z5257,Z1317,Z1317⟩,⟨Z1957,(R (R Z6636 u44 44) u108 108),Z1957,Z1957⟩,⟨(R Z2786 u120 120),(R (R (R Z7471 u44 44) u80 80) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4771 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1425,(R (R Z5507 u60 60) u124 124),Z1425,Z1425⟩,⟨(R Z2185 u108 108),Z6837,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3043,(R (R Z7690 u44 44) u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3333,(R (R Z7818 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z980,Z4920,Z980,Z980⟩,⟨(R u93 Z1580 93),(R (R Z6142 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),Z7149,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z293,Z3613,Z293,Z293⟩,⟨(R u88 Z1132 88),Z5081,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1824,Z6428,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z7368,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,⟨Z1348,Z5314,Z1348,Z1348⟩,⟨(R u39 Z1983 39),Z6680,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2843 56),(R (R Z7515 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z694,(R (R Z4790 u8 8) u72 72),Z694,Z694⟩,⟨(R Z1461 u124 124),(R (R Z5677 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2233,Z6860,Z2233,Z2233⟩,⟨Z3158,Z7709,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,Z7851,(R u65 Z128 65)⟩,⟨Z1004,(R (R Z4949 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1630 u24 24),Z6242,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2475,(R Z7193 u80 80),Z2475,Z2475⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3675,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1177 88),Z5158,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1860,Z6524,Z1860,Z1860⟩,⟨(R Z2677 u120 120),(R (R (R Z7404 u44 44) u80 80) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z548,(R (R Z4733 u8 8) u72 72),Z548,Z548⟩,⟨Z1381,(R (R Z5370 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6778,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2939 113),Z7552,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z767,(R (R Z4815 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1485 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R Z6938 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z7735,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3267,Z7771,(R u65 Z24 65)⟩,⟨(R Z907 u17 17),(R (R Z4849 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1505 29),Z6000,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z7022,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3496,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1039,Z4993,Z1039,Z1039⟩,⟨Z1751,(R (R (R Z6324 u44 44) u80 80) u108 108),Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R (R Z7273 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z478,Z3756,Z478,Z478⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5211,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1937,(R (R Z6602 u44 44) u108 108),Z1937,Z1937⟩,⟨Z2768,(R Z7457 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z573,(R (R Z4756 u8 8) u72 72),Z573,Z573⟩,⟨Z1409,(R (R Z5451 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2156,(R (R Z6811 u44 44) u108 108),Z2156,Z2156⟩,⟨(R Z2998 u124 124),Z7610,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3314 u120 120),(R (R Z7798 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z955,(R (R Z4888 u8 8) u72 72),Z955,Z955⟩,⟨Z1552,Z6084,Z1552,Z1552⟩,⟨Z2382,Z7103,Z2382,Z2382⟩⟩,⟨⟨Z256,Z3542,Z256,Z256⟩,⟨Z1114,(R (R Z5048 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1800,Z6384,Z1800,Z1800⟩,⟨Z2574,Z7344,Z2574,Z2574⟩⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨Z1327,Z5262,Z1327,Z1327⟩,⟨Z1963,(R (R Z6644 u44 44) u108 108),Z1963,Z1963⟩,⟨(R u56 Z2796 56),(R Z7475 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4775 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1439 u60 60),(R (R Z5539 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2189,Z6843,Z2189,Z2189⟩,⟨(R Z3047 u124 124),Z7696,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3341,(R (R Z7822 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R Z984 u81 81),Z4928,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u93 Z1590 93),Z6154,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),(R (R Z7154 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3618,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u88 Z1136 88),Z5095,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1831,Z6440,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z7375,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,Z3875,Z519,Z519⟩,⟨Z1353,Z5330,Z1353,Z1353⟩,⟨(R u39 Z1990 39),Z6696,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2852 56),Z7522,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z715,(R (R Z4798 u8 8) u72 72),Z715,Z715⟩,⟨(R Z1465 u124 124),(R (R Z5706 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2238 u108 108),(R (R Z6864 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3181,(R (R Z7713 u44 44) u108 108),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z141,Z3452,Z141,Z141⟩,⟨Z1018,Z4954,Z1018,Z1018⟩,⟨Z1639,(R (R Z6266 u44 44) u108 108),Z1639,Z1639⟩,⟨(R Z2485 u80 80),(R Z7201 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z408 1),Z3684,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1181 88),(R (R Z5175 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1867,(R (R Z6542 u44 44) u108 108),Z1867,Z1867⟩,⟨Z2681,(R Z7415 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z555,(R (R Z4737 u8 8) u72 72),Z555,Z555⟩,⟨Z1385,Z5380,Z1385,Z1385⟩,⟨Z2067,(R Z6785 u80 80),Z2067,Z2067⟩,⟨Z2953,(R (R Z7581 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4820 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z6965,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3235,Z7742,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3274,(R (R Z7776 u44 44) u108 108),Z35⟩,⟨Z923,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z923,Z923⟩,⟨(R u29 Z1509 29),Z6008,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z7057,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3503,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u29 Z1057 29),Z5006,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1756,(R Z6346 u80 80),Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z7280,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z485,Z3761,Z485,Z485⟩,⟨(R u93 Z1286 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1946,Z6612,Z1946,Z1946⟩,⟨Z2778,(R Z7462 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z582,(R (R Z4761 u8 8) u72 72),Z582,Z582⟩,⟨Z1413,Z5474,Z1413,Z1413⟩,⟨Z2170,Z6817,Z2170,Z2170⟩,⟨Z3018,(R (R Z7616 u44 44) u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3318,(R (R Z7802 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R Z960 u17 17),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1556 29),Z6114,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z7124,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3572,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1119 u24 24),Z5057,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6412,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),Z7349,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z505,Z3830,Z505,Z505⟩,⟨Z1335,(R (R Z5282 u60 60) u124 124),Z1335,Z1335⟩,⟨Z1969,(R (R Z6652 u44 44) u108 108),Z1969,Z1969⟩,⟨Z2828,Z7490,Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4782 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1444,Z5597,Z1444,Z1444⟩,⟨(R Z2211 u44 44),(R (R Z6849 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3051,Z7700,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R (R Z7826 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z989,Z4936,Z989,Z989⟩,⟨(R u93 Z1594 93),Z6204,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2455,Z7159,Z2455,Z2455⟩⟩,⟨⟨Z317,Z3633,Z317,Z317⟩,⟨Z1146,Z5114,Z1146,Z1146⟩,⟨Z1845,Z6502,Z1845,Z1845⟩,⟨Z2626,(R (R Z7379 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z539,Z3879,Z539,Z539⟩,⟨Z1357,(R (R Z5349 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u39 Z2000 39),Z6753,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u56 (R Z2865 u24 24) 56),Z7533,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4802 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1472 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),(R (R Z6868 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3197,(R (R Z7717 u44 44) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3458,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1023,(R (R Z4963 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u88 Z1647 88),Z6276,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2506 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1186,(R (R Z5184 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1871,Z6556,Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z7436 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,(R (R Z4742 u8 8) u72 72),Z559,Z559⟩,⟨Z1392,Z5388,Z1392,Z1392⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6789 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2978,Z7586,Z2978,Z2978⟩⟩,⟨⟨Z781,(R (R Z4826 u8 8) u72 72),Z781,Z781⟩,⟨(R u93 Z1493 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z6986,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3244,Z7747,Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3258,(R (R Z7752 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z790,(R (R Z4836 u8 8) u72 72),Z790,Z790⟩,⟨(R u93 Z1498 93),Z5974,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z7011,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3465,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1029,Z4977,Z1029,Z1029⟩,⟨Z1729,(R Z6298 u80 80),Z1729,Z1729⟩,⟨(R u113 Z2515 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3722,Z455,Z455⟩,⟨(R u88 Z1228 88),Z5197,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z1906 109),Z6578,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z7443 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z564,(R (R Z4749 u8 8) u72 72),Z564,Z564⟩,⟨Z1400,(R (R Z5415 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2115 109),Z6800,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,Z7597,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3293,(R (R Z7781 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R Z931 u81 81),(R (R Z4869 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1530 93),Z6036,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),(R Z7074 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3528,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z5023,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1761 u97 97),Z6360,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2552 113),(R Z7303 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z492,Z3767,Z492,Z492⟩,⟨Z1307,Z5252,Z1307,Z1307⟩,⟨Z1953,(R (R Z6630 u44 44) u108 108),Z1953,Z1953⟩,⟨(R Z2783 u120 120),(R (R (R Z7468 u44 44) u80 80) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z599,(R (R Z4768 u8 8) u72 72),Z599,Z599⟩,⟨Z1419,(R (R Z5496 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2182,Z6833,Z2182,Z2182⟩,⟨Z3038,Z7628,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z87,Z3326,Z7814,Z87⟩,⟨Z970,Z4915,Z970,Z970⟩,⟨(R u29 Z1567 29),Z6136,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7144,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z290,Z3589,Z290,Z290⟩,⟨Z1127,Z5072,Z1127,Z1127⟩,⟨Z1819,(R (R Z6422 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z7360,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z510,Z3855,Z510,Z510⟩,⟨Z1343,(R (R Z5304 u60 60) u124 124),Z1343,Z1343⟩,⟨Z1975,Z6668,Z1975,Z1975⟩,⟨(R (R Z2837 u103 103) u120 120),Z7496,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z671,(R (R Z4787 u8 8) u72 72),Z671,Z671⟩,⟨Z1453,Z5654,Z1453,Z1453⟩,⟨Z2230,(R (R Z6856 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7706,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,(R (R Z7832 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z998,Z4942,Z998,Z998⟩,⟨(R Z1627 u24 24),Z6221,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2460 u44 44),Z7177,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z343,Z3645,Z343,Z343⟩,⟨(R Z1172 u24 24),(R (R Z5145 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1854,Z6516,Z1854,Z1854⟩,⟨Z2670,Z7391,Z2670,Z2670⟩⟩,⟨⟨Z545,Z3884,Z545,Z545⟩,⟨Z1369,Z5361,Z1369,Z1369⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6770,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2928 113),(R (R Z7548 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z747,(R (R Z4812 u8 8) u72 72),Z747,Z747⟩,⟨(R u29 Z1477 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z6879,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3207,Z7728,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,Z7767,(R u65 Z19 65)⟩,⟨Z894,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z894,Z894⟩,⟨(R u29 Z1502 29),Z5986,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),(R (R Z7017 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z181,Z3491,Z181,Z181⟩,⟨(R u88 Z1033 88),(R (R Z4988 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1737 u33 33),(R Z6316 u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2524 49),(R (R Z7265 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z472,Z3738,Z472,Z472⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z5206,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1930,Z6588,Z1930,Z1930⟩,⟨(R u56 Z2750 56),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z568,(R (R Z4753 u8 8) u72 72),Z568,Z568⟩,⟨Z1406,(R (R Z5440 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2128 109),Z6807,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2995 u124 124),(R (R Z7605 u44 44) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3311 u120 120) u124 124),Z7793,(R u1 Z44 1)⟩,⟨Z941,(R (R Z4875 u8 8) u72 72),Z941,Z941⟩,⟨(R u93 Z1534 93),(R (R Z6074 u44 44) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),(R Z7081 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3536,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,Z5036,Z1095,Z1095⟩,⟨(R u39 Z1770 39),(R (R Z6376 u44 44) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),Z7321,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z498,Z3797,Z498,Z498⟩,⟨Z1321,Z5258,Z1321,Z1321⟩,⟨Z1960,(R (R Z6638 u44 44) u108 108),Z1960,Z1960⟩,⟨Z2787,(R (R (R Z7472 u44 44) u80 80) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4772 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1427,Z5508,Z1427,Z1427⟩,⟨(R Z2186 u108 108),Z6838,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3044,Z7691,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3335,(R (R Z7819 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z981,Z4921,Z981,Z981⟩,⟨(R u93 Z1581 93),(R (R Z6144 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),Z7151,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3614,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 Z1133 88),(R (R Z5085 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1825,Z6432,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z515,Z3868,Z515,Z515⟩,⟨Z1349,Z5317,Z1349,Z1349⟩,⟨(R u39 Z1984 39),Z6688,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2845 56),Z7516,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z695,(R (R Z4792 u8 8) u72 72),Z695,Z695⟩,⟨(R Z1462 u124 124),(R (R Z5690 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2235,Z6861,Z2235,Z2235⟩,⟨Z3169,Z7710,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,Z4951,Z1005,Z1005⟩,⟨(R Z1631 u24 24),Z6244,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2482 u108 108),(R (R (R Z7195 u44 44) u80 80) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3677,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1178 88),(R (R Z5162 u60 60) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1863,Z6532,Z1863,Z1863⟩,⟨(R Z2678 u124 124),(R Z7405 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z550,(R (R Z4734 u8 8) u72 72),Z550,Z550⟩,⟨Z1382,Z5373,Z1382,Z1382⟩,⟨(R u56 Z2042 56),(R Z6779 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,Z7554,Z2942,Z2942⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4816 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3216,Z7738,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3268,Z7773,(R u65 Z25 65)⟩,⟨(R Z908 u17 17),(R (R Z4850 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1506 29),(R (R Z6002 u44 44) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z7028,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3498,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1042,(R (R Z4999 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1752,(R Z6326 u80 80),Z1752,Z1752⟩,⟨(R u49 Z2528 49),(R (R Z7275 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z480,Z3758,Z480,Z480⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨Z1940,(R (R Z6604 u44 44) u108 108),Z1940,Z1940⟩,⟨Z2769,(R Z7458 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z576,(R (R Z4757 u8 8) u72 72),Z576,Z576⟩,⟨Z1410,Z5457,Z1410,Z1410⟩,⟨(R Z2157 u44 44),Z6812,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2999,Z7611,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3315 u120 120) u124 124),(R (R Z7799 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R Z957 u17 17),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1553,Z6092,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z7120,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z264,Z3543,Z264,Z264⟩,⟨(R Z1116 u24 24),(R (R Z5054 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1801,Z6386,Z1801,Z1801⟩,⟨Z2575,Z7345,Z2575,Z2575⟩⟩,⟨⟨Z502,Z3826,Z502,Z502⟩,⟨Z1328,(R (R Z5265 u60 60) u124 124),Z1328,Z1328⟩,⟨Z1966,(R (R Z6646 u44 44) u108 108),Z1966,Z1966⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7478 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4777 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,(R (R Z5585 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2203,Z6845,Z2203,Z2203⟩,⟨(R Z3048 u124 124),Z7697,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,(R (R Z7823 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R Z985 u81 81),Z4931,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1591 93),Z6156,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2433 u103 103),(R (R Z7156 u44 44) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R Z299 u72 72),Z3619,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u88 Z1137 88),(R (R Z5099 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1834,Z6444,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z7376,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z522,Z3876,Z522,Z522⟩,⟨Z1354,Z5333,Z1354,Z1354⟩,⟨(R u39 Z1996 39),(R (R Z6741 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2857 56),(R (R Z7524 u44 44) u108 108),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4799 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1468 29),Z5718,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2239 u108 108),(R (R Z6865 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3182,(R (R Z7714 u44 44) u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z150,Z3454,Z150,Z150⟩,⟨(R u88 Z1020 88),Z4957,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1641 88),(R (R Z6268 u44 44) u108 108),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7208 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z421 1),Z3686,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u88 Z1182 88),Z5176,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1868 u108 108),(R (R Z6544 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z556,(R (R Z4738 u8 8) u72 72),Z556,Z556⟩,⟨Z1388,Z5381,Z1388,Z1388⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z6786 u44 44) u80 80) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2964,Z7582,Z2964,Z2964⟩⟩,⟨⟨Z776,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z776,Z776⟩,⟨(R u93 Z1490 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z6982,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3237,Z7743,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u56 Z3278 56),(R (R Z7777 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z924,(R (R Z4858 u8 8) u72 72),Z924,Z924⟩,⟨(R u29 Z1510 29),Z6012,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z7060,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z194,Z3505,Z194,Z194⟩,⟨(R Z1065 u17 17),(R (R Z5009 u60 60) u124 124),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1757,(R Z6348 u80 80),Z1757,Z1757⟩,⟨(R u49 Z2532 49),Z7281,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z486,Z3762,Z486,Z486⟩,⟨(R u93 Z1287 93),Z5220,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1947,Z6614,Z1947,Z1947⟩,⟨Z2779,(R Z7463 u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4763 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1414,(R (R Z5478 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2171,Z6829,Z2171,Z2171⟩,⟨Z3019,(R (R Z7617 u44 44) u108 108),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,Z7803,(R u65 Z68 65)⟩,⟨(R Z962 u17 17),(R (R Z4903 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1557 29),Z6118,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7130 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z272,Z3575,Z272,Z272⟩,⟨(R Z1121 u24 24),Z5062,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6414,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),Z7351,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z506,Z3847,Z506,Z506⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨Z1971,Z6656,Z1971,Z1971⟩,⟨Z2831,Z7491,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4783 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,(R (R Z5605 u60 60) u124 124),Z1445,Z1445⟩,⟨(R Z2212 u44 44),Z6850,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3105,Z7701,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,(R (R Z7828 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z991,Z4937,Z991,Z991⟩,⟨(R u93 Z1595 93),(R (R Z6206 u44 44) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2456 u44 44),Z7166,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u39 Z319 39),Z3635,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨Z1847,Z6504,Z1847,Z1847⟩,⟨Z2628,(R (R Z7381 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z541,Z3880,Z541,Z541⟩,⟨Z1358,Z5352,Z1358,Z1358⟩,⟨(R u39 Z2001 39),(R (R Z6757 u44 44) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2895 49),Z7538,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z722,(R (R Z4804 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1473 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6869,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3199,Z7718,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3460,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1024,Z4964,Z1024,Z1024⟩,⟨(R u88 Z1650 88),Z6278,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2507 113),Z7242,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1187,(R (R Z5190 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6560,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z560,(R (R Z4744 u8 8) u72 72),Z560,Z560⟩,⟨Z1393,Z5389,Z1393,Z1393⟩,⟨(R (R Z2082 u72 72) u120 120),Z6793,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2979,Z7588,Z2979,Z2979⟩⟩,⟨⟨Z783,(R (R Z4827 u8 8) u72 72),Z783,Z783⟩,⟨(R u93 Z1494 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6987,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3245,(R (R Z7748 u44 44) u108 108),Z3245,Z3245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3259,(R (R Z7753 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z793,(R (R Z4837 u8 8) u72 72),Z793,Z793⟩,⟨(R u93 Z1499 93),Z5976,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z7012,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z175,Z3467,Z175,Z175⟩,⟨Z1030,Z4978,Z1030,Z1030⟩,⟨Z1730,(R Z6300 u80 80),Z1730,Z1730⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7255,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z459,Z3733,Z459,Z459⟩,⟨(R u88 Z1229 88),Z5199,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1917 109),Z6580,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2736 56),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z565,(R (R Z4750 u8 8) u72 72),Z565,Z565⟩,⟨Z1401,(R (R Z5416 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2116 109),Z6801,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,(R (R Z7598 u44 44) u108 108),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3294,Z7782,(R u1 Z41 1)⟩,⟨(R Z932 u81 81),(R (R Z4871 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1531 93),Z6052,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3530,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R (R Z5026 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1762 u97 97),Z6366,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2553 113),(R Z7306 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z495,Z3773,Z495,Z495⟩,⟨Z1309,(R (R Z5255 u60 60) u124 124),Z1309,Z1309⟩,⟨Z1954,(R (R Z6632 u44 44) u108 108),Z1954,Z1954⟩,⟨(R Z2784 u120 120),(R (R (R Z7469 u44 44) u80 80) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z605,(R (R Z4769 u8 8) u72 72),Z605,Z605⟩,⟨Z1421,(R (R Z5500 u60 60) u124 124),Z1421,Z1421⟩,⟨(R Z2183 u108 108),Z6834,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3041,Z7688,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z88,Z3328,Z7816,Z88⟩,⟨Z971,(R (R Z4918 u60 60) u124 124),Z971,Z971⟩,⟨(R u29 Z1568 29),Z6138,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),(R (R Z7145 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z291,Z3591,Z291,Z291⟩,⟨Z1128,Z5073,Z1128,Z1128⟩,⟨Z1821,(R (R Z6424 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z511,Z3857,Z511,Z511⟩,⟨Z1345,(R (R Z5310 u60 60) u124 124),Z1345,Z1345⟩,⟨Z1976,Z6672,Z1976,Z1976⟩,⟨(R (R Z2838 u103 103) u120 120),Z7498,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z682,(R (R Z4788 u8 8) u72 72),Z682,Z682⟩,⟨Z1456,(R (R Z5660 u60 60) u124 124),Z1456,Z1456⟩,⟨Z2231,Z6857,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7707,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3403,Z7838,(R u65 Z126 65)⟩,⟨Z999,Z4943,Z999,Z999⟩,⟨(R Z1628 u24 24),Z6223,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2461 u44 44),(R (R Z7181 u44 44) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R Z347 u72 72),Z3656,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1173 u24 24),Z5146,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1856,Z6518,Z1856,Z1856⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7398 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z546,Z3885,Z546,Z546⟩,⟨Z1370,Z5363,Z1370,Z1370⟩,⟨(R u39 Z2035 39),(R (R Z6772 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2933 113),(R (R Z7550 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z748,(R (R Z4813 u8 8) u72 72),Z748,Z748⟩,⟨(R u29 Z1483 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),Z6880,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,Z7733,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,(R (R Z7769 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z905 u17 17),(R (R Z4847 u8 8) u72 72),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1503 29),Z5992,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),(R (R Z7020 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z182,Z3493,Z182,Z182⟩,⟨(R u88 Z1034 88),Z4990,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1749,(R Z6318 u80 80),Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z7266,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z475,Z3739,Z475,Z475⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5207,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1931,Z6592,Z1931,Z1931⟩,⟨Z2754,(R Z7455 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z570,(R (R Z4754 u8 8) u72 72),Z570,Z570⟩,⟨Z1407,Z5441,Z1407,Z1407⟩,⟨(R Z2133 u97 97),Z6809,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2996 u124 124),Z7606,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3312 u120 120) u124 124),Z7795,(R u1 Z45 1)⟩,⟨Z942,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z942,Z942⟩,⟨(R u93 Z1535 93),(R (R Z6076 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),(R (R Z7088 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z244,Z3538,Z244,Z244⟩,⟨Z1101,Z5045,Z1101,Z1101⟩,⟨(R Z1789 u33 33),Z6378,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2557 113),Z7323,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z499,Z3799,Z499,Z499⟩,⟨Z1322,Z5259,Z1322,Z1322⟩,⟨Z1961,(R (R Z6640 u44 44) u108 108),Z1961,Z1961⟩,⟨(R u56 Z2794 56),(R (R (R Z7473 u44 44) u80 80) u108 108),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4773 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1430,(R (R Z5518 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2187,Z6840,Z2187,Z2187⟩,⟨Z3045,Z7692,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3337,(R (R Z7820 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z982,Z4922,Z982,Z982⟩,⟨(R u93 Z1582 93),Z6146,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),(R (R Z7152 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3615,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 Z1134 88),Z5086,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1828,Z6434,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z7371,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z516,Z3873,Z516,Z516⟩,⟨Z1350,Z5320,Z1350,Z1350⟩,⟨(R u39 Z1987 39),Z6692,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2846 56),Z7517,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z696,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),Z696,Z696⟩,⟨(R Z1463 u124 124),(R (R Z5695 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2236 u108 108),Z6862,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3179,Z7711,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,Z4952,Z1009,Z1009⟩,⟨(R Z1632 u24 24),Z6258,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7197 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3680,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u88 Z1179 88),Z5163,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1865 u108 108),Z6536,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7410 u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z551,(R (R Z4735 u8 8) u72 72),Z551,Z551⟩,⟨Z1383,Z5375,Z1383,Z1383⟩,⟨(R u56 Z2044 56),(R Z6780 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,Z7579,Z2946,Z2946⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4817 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),Z5800,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R Z6941 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3232,Z7740,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u56 Z3272 56),Z7774,(R u65 Z28 65)⟩,⟨Z920,(R (R Z4852 u8 8) u72 72),Z920,Z920⟩,⟨(R u29 Z1507 29),(R (R Z6004 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),Z7032,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3500,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1044 29),Z5000,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,(R Z6328 u80 80),Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R (R Z7276 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z482,Z3759,Z482,Z482⟩,⟨(R u29 Z1255 29),Z5215,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,Z6606,Z1943,Z1943⟩,⟨Z2770,(R Z7460 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z577,(R (R Z4758 u8 8) u72 72),Z577,Z577⟩,⟨Z1411,Z5458,Z1411,Z1411⟩,⟨(R Z2158 u44 44),Z6813,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3011,(R (R Z7612 u44 44) u108 108),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3316 u120 120) u124 124),(R (R Z7800 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R Z958 u17 17),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u29 Z1554 29),Z6106,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7121 u44 44) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z267,Z3564,Z267,Z267⟩,⟨(R Z1117 u24 24),(R (R Z5055 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1811,Z6406,Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R (R Z7346 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z503,Z3827,Z503,Z503⟩,⟨Z1329,Z5266,Z1329,Z1329⟩,⟨Z1967,(R (R Z6648 u44 44) u108 108),Z1967,Z1967⟩,⟨(R u39 Z2804 39),(R Z7485 u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4779 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1441,Z5587,Z1441,Z1441⟩,⟨Z2209,Z6847,Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R (R Z7698 u44 44) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3352,(R (R Z7824 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R Z986 u81 81),(R (R Z4934 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u93 Z1592 93),Z6184,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,(R (R Z7157 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨Z300,Z3620,Z300,Z300⟩,⟨Z1139,Z5100,Z1139,Z1139⟩,⟨Z1837,Z6496,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z531,Z3877,Z531,Z531⟩,⟨Z1355,Z5340,Z1355,Z1355⟩,⟨(R u39 Z1998 39),Z6743,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2861 56),Z7530,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4800 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2240 u108 108),(R (R Z6866 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3183,(R (R Z7715 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z156,Z3455,Z156,Z156⟩,⟨(R u88 Z1021 88),Z4959,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1643 88),Z6270,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7220 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z429,Z3688,Z429,Z429⟩,⟨(R u88 Z1183 88),Z5177,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1869 u108 108),Z6548,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),(R Z7417 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z557,(R (R Z4739 u8 8) u72 72),Z557,Z557⟩,⟨Z1389,Z5383,Z1389,Z1389⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6787 u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2965,Z7583,Z2965,Z2965⟩⟩,⟨⟨Z778,(R (R Z4824 u8 8) u72 72),Z778,Z778⟩,⟨(R u93 Z1491 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z6984,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3242,Z7745,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u56 Z3279 56),(R (R Z7778 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z926,(R (R Z4859 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1527 93),Z6020,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R (R Z7061 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z5010,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1758,Z6350,Z1758,Z1758⟩,⟨(R u113 Z2549 113),Z7292,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z488,Z3763,Z488,Z488⟩,⟨(R u93 Z1292 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1948,Z6616,Z1948,Z1948⟩,⟨Z2780,(R Z7464 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1415,(R (R Z5491 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2172,Z6830,Z2172,Z2172⟩,⟨(R Z3023 u60 60),Z7618,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3320,Z7807,(R u65 Z69 65)⟩,⟨Z967,Z4904,Z967,Z967⟩,⟨(R u29 Z1564 29),Z6120,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z7136,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z281,Z3581,Z281,Z281⟩,⟨(R u88 Z1122 88),Z5066,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1815 u97 97),Z6416,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2588 49),Z7352,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z507,Z3848,Z507,Z507⟩,⟨Z1337,(R (R Z5295 u60 60) u124 124),Z1337,Z1337⟩,⟨Z1972,Z6658,Z1972,Z1972⟩,⟨(R (R Z2834 u103 103) u120 120),Z7492,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4784 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,Z5606,Z1447,Z1447⟩,⟨(R Z2214 u44 44),Z6851,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7703,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3376,(R (R Z7829 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z992,Z4939,Z992,Z992⟩,⟨Z1604,(R (R Z6208 u44 44) u108 108),Z1604,Z1604⟩,⟨(R Z2457 u44 44),Z7167,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R u39 Z320 39),Z3639,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1167,(R (R Z5135 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1848,(R (R Z6506 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u56 Z2647 56),(R (R Z7382 u44 44) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z542,Z3881,Z542,Z542⟩,⟨Z1359,Z5353,Z1359,Z1359⟩,⟨(R u39 Z2002 39),Z6759,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2901 49),(R (R Z7539 u44 44) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z724,(R (R Z4806 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1474 29),Z5742,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z6871,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3202,Z7719,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3462,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1026 88),Z4965,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1655 u80 80),Z6280,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),Z7243,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3718,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1190,(R (R Z5191 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u45 Z1879 45),Z6564,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),(R Z7438 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z561,(R (R Z4745 u8 8) u72 72),Z561,Z561⟩,⟨Z1394,(R (R Z5400 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,⟨Z2982,Z7589,Z2982,Z2982⟩⟩,⟨⟨Z784,(R (R Z4829 u8 8) u72 72),Z784,Z784⟩,⟨(R u93 Z1495 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,(R (R Z7749 u44 44) u108 108),Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3260,Z7754,(R u1 Z12 1)⟩,⟨Z796,(R (R Z4838 u8 8) u72 72),Z796,Z796⟩,⟨Z1500,Z5978,Z1500,Z1500⟩,⟨Z2329,Z7015,Z2329,Z2329⟩⟩,⟨⟨Z176,Z3488,Z176,Z176⟩,⟨Z1031,Z4979,Z1031,Z1031⟩,⟨(R Z1735 u33 33),(R Z6306 u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2522,(R (R Z7258 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z465,Z3735,Z465,Z465⟩,⟨(R u88 Z1232 88),Z5201,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6584,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u56 Z2748 56),(R Z7452 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z566,(R (R Z4751 u8 8) u72 72),Z566,Z566⟩,⟨Z1402,Z5430,Z1402,Z1402⟩,⟨(R u109 Z2121 109),Z6803,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2993 u124 124),Z7599,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3300,Z7784,(R u1 Z42 1)⟩,⟨(R Z933 u81 81),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1532 93),Z6064,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),(R Z7078 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),Z5027,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1763 u97 97),Z6368,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2554 113),Z7309,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z496,Z3793,Z496,Z496⟩,⟨Z1311,Z5256,Z1311,Z1311⟩,⟨Z1956,(R (R Z6634 u44 44) u108 108),Z1956,Z1956⟩,⟨Z2785,(R (R (R Z7470 u44 44) u80 80) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4770 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1424,(R (R Z5506 u60 60) u124 124),Z1424,Z1424⟩,⟨(R Z2184 u108 108),Z6835,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3042,Z7689,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3331,Z7817,(R u1 Z89 1)⟩,⟨Z979,Z4919,Z979,Z979⟩,⟨(R u29 Z1569 29),Z6140,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),Z7148,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z292,Z3596,Z292,Z292⟩,⟨Z1131,Z5076,Z1131,Z1131⟩,⟨Z1822,Z6426,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z7364,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨Z1347,(R (R Z5311 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u39 Z1978 39),Z6676,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2841 56),Z7513,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z693,(R (R Z4789 u8 8) u72 72),Z693,Z693⟩,⟨Z1460,Z5661,Z1460,Z1460⟩,⟨Z2232,Z6858,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7708,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,Z7841,(R u65 Z127 65)⟩,⟨Z1003,Z4945,Z1003,Z1003⟩,⟨Z1629,Z6228,Z1629,Z1629⟩,⟨Z2469,(R Z7191 u80 80),Z2469,Z2469⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3672,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1175 88),(R (R Z5154 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1857,Z6520,Z1857,Z1857⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7400 u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z547,Z3886,Z547,Z547⟩,⟨Z1380,Z5364,Z1380,Z1380⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6775,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2934 113),(R (R Z7551 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z750,(R (R Z4814 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1484 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z6882,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(R (R Z7734 u44 44) u108 108),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3266 56),Z7770,(R u65 Z21 65)⟩,⟨(R Z906 u17 17),(R (R Z4848 u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1504 29),Z5996,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),(R (R Z7021 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z187,Z3495,Z187,Z187⟩,⟨Z1035,Z4991,Z1035,Z1035⟩,⟨Z1750,(R (R (R Z6322 u44 44) u80 80) u108 108),Z1750,Z1750⟩,⟨(R u49 Z2526 49),(R (R Z7272 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z476,Z3741,Z476,Z476⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5209,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1936,Z6596,Z1936,Z1936⟩,⟨Z2759,(R Z7456 u80 80),Z2759,Z2759⟩⟩,⟨⟨Z571,(R (R Z4755 u8 8) u72 72),Z571,Z571⟩,⟨Z1408,Z5443,Z1408,Z1408⟩,⟨Z2136,Z6810,Z2136,Z2136⟩,⟨Z2997,Z7609,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3313 u124 124),(R (R Z7797 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z943,(R (R Z4887 u8 8) u72 72),Z943,Z943⟩,⟨(R u93 Z1536 93),Z6080,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z7091,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z247,Z3540,Z247,Z247⟩,⟨Z1105,Z5046,Z1105,Z1105⟩,⟨Z1799,Z6380,Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z7324,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z500,Z3813,Z500,Z500⟩,⟨Z1323,Z5261,Z1323,Z1323⟩,⟨Z1962,(R (R Z6642 u44 44) u108 108),Z1962,Z1962⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7474 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4774 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1437 u60 60),(R (R Z5529 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2188 u108 108),(R (R Z6841 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3046 u124 124),Z7695,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,(R (R Z7821 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R Z983 u81 81),Z4926,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1583 93),Z6148,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),(R (R Z7153 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3617,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 Z1135 88),Z5090,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1830,Z6436,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z7373,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z518,Z3874,Z518,Z518⟩,⟨Z1352,(R (R Z5324 u60 60) u124 124),Z1352,Z1352⟩,⟨(R u39 Z1989 39),Z6694,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2851 56),Z7518,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z714,(R (R Z4797 u8 8) u72 72),Z714,Z714⟩,⟨(R Z1464 u124 124),(R (R Z5705 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2237 u108 108),(R (R Z6863 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3180,(R (R Z7712 u44 44) u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z139,Z3451,Z139,Z139⟩,⟨(R u88 Z1016 88),Z4953,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u88 Z1637 88),Z6260,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7199 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z352 u103 103),Z3682,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1180 88),Z5164,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1866 u108 108),Z6540,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7412 u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z554,(R (R Z4736 u8 8) u72 72),Z554,Z554⟩,⟨Z1384,(R (R Z5379 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u56 Z2047 56),(R Z6782 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2952,Z7580,Z2952,Z2952⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4819 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),(R (R Z6952 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3234,(R (R Z7741 u44 44) u108 108),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u56 Z3273 56),Z7775,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z921,(R (R Z4854 u8 8) u72 72),Z921,Z921⟩,⟨(R u29 Z1508 29),Z6006,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z7049,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3501,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u29 Z1056 29),Z5003,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1755,(R Z6334 u80 80),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R (R Z7277 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z483,Z3760,Z483,Z483⟩,⟨(R u93 Z1281 93),Z5216,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1945,Z6608,Z1945,Z1945⟩,⟨Z2777,(R (R (R Z7461 u44 44) u80 80) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z579,(R (R Z4759 u8 8) u72 72),Z579,Z579⟩,⟨Z1412,(R (R Z5461 u60 60) u124 124),Z1412,Z1412⟩,⟨(R Z2159 u44 44),Z6815,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3012,(R (R Z7613 u44 44) u108 108),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,(R (R Z7801 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z959 u17 17),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1555 29),(R Z6110 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z7122,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3566,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1118 u24 24),Z5056,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6408,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),Z7347,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z504,Z3829,Z504,Z504⟩,⟨Z1330,(R (R Z5274 u60 60) u124 124),Z1330,Z1330⟩,⟨Z1968,(R (R Z6650 u44 44) u108 108),Z1968,Z1968⟩,⟨(R u39 Z2807 39),(R Z7487 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1442,(R (R Z5595 u60 60) u124 124),Z1442,Z1442⟩,⟨(R Z2210 u44 44),Z6848,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3050 u124 124),Z7699,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,(R (R Z7825 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R Z988 u81 81),Z4935,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1593 93),Z6200,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2449,Z7158,Z2449,Z2449⟩⟩,⟨⟨Z314,Z3632,Z314,Z314⟩,⟨Z1140,(R (R Z5112 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z1844 u44 44),Z6500,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2617 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z536,Z3878,Z536,Z536⟩,⟨Z1356,Z5341,Z1356,Z1356⟩,⟨(R u39 Z1999 39),Z6747,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 (R Z2864 u24 24) 56),(R (R Z7532 u44 44) u108 108),(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4801 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),Z5723,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,(R (R Z6867 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3195,(R (R Z7716 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z161,Z3456,Z161,Z161⟩,⟨(R u88 Z1022 88),Z4960,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1645,Z6272,Z1645,Z1645⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7221,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1184 88),(R (R Z5180 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1870 u108 108),Z6552,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),(R Z7422 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z558,(R (R Z4740 u8 8) u72 72),Z558,Z558⟩,⟨Z1390,(R (R Z5387 u60 60) u124 124),Z1390,Z1390⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6788 u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2970 u60 60),Z7584,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z780,(R (R Z4825 u8 8) u72 72),Z780,Z780⟩,⟨(R u93 Z1492 93),Z5852,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R (R Z6985 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3243,Z7746,Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3280,(R (R Z7779 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z927,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z927,Z927⟩,⟨(R u93 Z1528 93),Z6024,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z7064,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),Z5014,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1759 u97 97),Z6352,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2550 113),(R Z7296 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z489,Z3764,Z489,Z489⟩,⟨(R u93 Z1293 93),Z5234,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1950,Z6620,Z1950,Z1950⟩,⟨(R Z2781 u120 120),(R Z7465 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z593,(R (R Z4766 u8 8) u72 72),Z593,Z593⟩,⟨Z1416,Z5492,Z1416,Z1416⟩,⟨Z2179,Z6831,Z2179,Z2179⟩,⟨Z3025,Z7619,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3323,Z7809,(R u65 Z70 65)⟩,⟨Z968,Z4910,Z968,Z968⟩,⟨(R u29 Z1565 29),Z6132,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R (R Z7138 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z282,Z3582,Z282,Z282⟩,⟨(R u88 Z1124 88),(R (R Z5070 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6418,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z7355 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z508,Z3850,Z508,Z508⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨Z1973,Z6660,Z1973,Z1973⟩,⟨(R Z2835 u120 120),(R (R Z7494 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4785 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,(R (R Z5650 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2215,Z6853,Z2215,Z2215⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7704,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,(R (R Z7830 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z993,Z4940,Z993,Z993⟩,⟨Z1606,Z6212,Z1606,Z1606⟩,⟨(R Z2458 u44 44),Z7168,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R Z321 u8 8),Z3641,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1170 u24 24),Z5139,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1850,(R (R Z6508 u44 44) u108 108),Z1850,Z1850⟩,⟨(R Z2652 u60 60),Z7383,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z543,Z3882,Z543,Z543⟩,⟨Z1360,Z5354,Z1360,Z1360⟩,⟨Z2030,Z6766,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R Z7546 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z729,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),Z729,Z729⟩,⟨(R u29 Z1475 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2300 45),Z6873,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3205,Z7722,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z165,Z3463,Z165,Z165⟩,⟨(R u88 Z1027 88),Z4973,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1712,Z6288,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z7245,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3719,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1193,Z5193,Z1193,Z1193⟩,⟨(R u45 Z1880 45),(R (R Z6574 u44 44) u108 108),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2726 113),(R Z7439 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z562,(R (R Z4746 u8 8) u72 72),Z562,Z562⟩,⟨Z1395,Z5401,Z1395,Z1395⟩,⟨(R u45 Z2084 45),Z6797,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,(R (R Z7590 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z787,(R (R Z4831 u8 8) u72 72),Z787,Z787⟩,⟨(R u93 Z1496 93),(R (R Z5926 u44 44) u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),(R (R Z7002 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3254,(R (R Z7750 u44 44) u108 108),Z3254,Z3254⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38824 ok38824)
