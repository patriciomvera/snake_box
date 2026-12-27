import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26067 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 3260711) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 91276186993368266130636814) (lf 9298077834343338311710) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128656552321162) (lf 1130533261996294212) (lf 128656552321162) (lf 128656552321162)) (lf 16040943787)) (node (node (lf 5167489035) (lf 3309923) (lf 5167489035) (lf 5167489035)) (node (lf 101716973740181) (lf 7527172396562072010796) (lf 101716973740181) (lf 101716973740181)) (node (lf 131956429430984) (lf 8707908112678497615880) (lf 131956429430984) (lf 131956429430984)) (lf 7584161841)) (node (node (lf 117108525670533) (lf 1835104) (lf 117108525670533) (lf 117108525670533)) (node (lf 499755) (lf 9298276018015710412876) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 9076734911060837531662) (lf 1728667) (lf 1728667)) (lf 113038991888536552793096246)) (node (node (lf 1315106070263595045) (lf 139651667968076) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1581121) (lf 936826793187565582) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 127556503011396) (lf 7047258149) (lf 7047258149)) (lf 140204310388959))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 131404458745999) (lf 139649654702126) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082829) (lf 1044949473161969744) (lf 114912724082829) (lf 114912724082829)) (lf 130307900154029)) (node (node (lf 918828892453707914) (lf 3449251) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857884217955877012) (lf 9298023799943902789678) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509879316) (lf 8560027917512914272268) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1085498367919390896)) (node (node (lf 118209782145159) (lf 139649520484396) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056371) (lf 85221681618958) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 8707745990788493377558) (lf 15101305037) (lf 15101305037)) (lf 9372063017957968363734)) (node (node (lf 127005875364007) (lf 139654889193596) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 16845553686) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 135253889826896) (lf 1892455) (lf 1892455)) (lf 8389599345))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 7583703085) (lf 131954818023496) (lf 7583703085) (lf 7583703085)) (node (lf 5436399631) (lf 1130534363923857512) (lf 5436399631) (lf 5436399631)) (lf 9298240007367613317292)) (node (node (lf 95668115988614) (lf 100066027552796) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107859607) (lf 9150666024534118629430) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672278) (lf 108861046964236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 112434676557187077582389300)) (node (node (lf 10478164980977407000588) (lf 117659824472116) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559221) (lf 16845438984) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 134151425392676) (lf 1040479) (lf 1040479)) (lf 136905775554793)) (node (node (lf 26941055082509) (lf 9298077833243826683932) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789254) (lf 1130534359494672422) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577781959) (lf 3482023))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 138553498501216) (lf 12282388627) (lf 12282388627)) (node (lf 7584096337) (lf 78074452492296) (lf 7584096337) (lf 7584096337)) (lf 1144046262788374702)) (node (node (lf 1543675923) (lf 112160789856286) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 9298239982621621616704) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 82472901722126) (lf 1007709) (lf 1007709)) (lf 139104664461493)) (node (node (lf 12819095695) (lf 117660629778496) (lf 12819095695) (lf 12819095695)) (node (lf 4228309039) (lf 16845471756) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 129754184122416) (lf 843877) (lf 843877)) (lf 2089211)) (node (node (lf 130304812916909) (lf 8855220868584682405918) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614601) (lf 1071953478740197424) (lf 114912455614601) (lf 114912455614601)) (lf 136905372803301) (lf 3473693)))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 97318524510351) (lf 9372026940224896368670) (lf 97318524510351) (lf 97318524510351)) (node (lf 42336231399437) (lf 936857584546742342) (lf 42336231399437) (lf 42336231399437)) (lf 68726792478797)) (node (node (lf 5167751181) (lf 3309929) (lf 5167751181) (lf 5167751181)) (node (lf 134702322573461) (lf 9298077842039919706156) (lf 134702322573461) (lf 134702322573461)) (node (lf 7718215763) (lf 7305550241306580729868) (lf 7718215763) (lf 7718215763)) (lf 132507192107217)) (node (node (lf 954848892909928580) (lf 2080894) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 417835) (lf 9372026969911710318676) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 135249460641806) (lf 1810525) (lf 1810525)) (lf 140204444672231)) (node (node (lf 125906229502117) (lf 139652204838996) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526449) (lf 10403037198) (lf 12953526449) (lf 12953526449)) (node (lf 6778560549) (lf 8707908145663846449220) (lf 6778560549) (lf 6778560549)) (lf 1148555359906676926))) (node (node (node (lf 13221568645) (lf 3391803) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715651726) (lf 131953610063926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 1130534362313244752) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091597)) (node (node (lf 3154239499) (lf 3416479) (lf 3154239499) (lf 3154239499)) (node (lf 31339772796951) (lf 9298276001523035996206) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330671253) (lf 91268860657676) (lf 121510330671253) (lf 121510330671253)) (lf 16577896691)) (node (node (lf 963870385950048390) (lf 109962840309806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150015983770) (lf 1130480481410842632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 114359276273686) (lf 16980353237) (lf 16980353237)) (lf 9372063017957162926262)) (node (node (lf 126456052375686) (lf 94568469331996) (lf 126456052375686) (lf 126456052375686)) (node (lf 954875284611965060) (lf 11007123492) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047274535) (lf 134156391448686) (lf 7047274535) (lf 7047274535)) (lf 8389533761))) (node (node (node (lf 4765048839) (lf 3375437) (lf 4765048839) (lf 4765048839)) (node (lf 132503030849709) (lf 116561923440716) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449862215) (lf 1130537662727225452) (lf 7449862215) (lf 7449862215)) (lf 7584210991)) (node (node (lf 5435940877) (lf 116558702215196) (lf 5435940877) (lf 5435940877)) (node (lf 135801968418983) (lf 9150503900445091135552) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 9002947933666353479692) (lf 135804653068487) (lf 135804653068487)) (lf 136905641320661)) (node (node (lf 10537312397) (lf 139650057355316) (lf 10537312397) (lf 10537312397)) (node (lf 12685058221) (lf 1130537656016338952) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 7674737338654227218470) (lf 17114603743) (lf 17114603743)) (lf 136905708437736)) (node (node (lf 90671650296583557193433100) (lf 9372062967922403770396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 882802294390292528) (lf 57729259987013) (lf 57729259987013)) (lf 1908841) (lf 3211529))) (node (node (node (lf 109960357789828) (lf 3391835) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638579237) (lf 139654083887216) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 101164197019656) (lf 5436448841) (lf 5436448841)) (lf 62129856946281)) (node (node (lf 14161191059) (lf 136350046027806) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058262908980) (lf 9372081002112122585152) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 104576584825608356753915930) (lf 91268994875406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9298276040563618513076)) (node (node (lf 15100797085) (lf 138551351017536) (lf 15100797085) (lf 15100797085)) (node (lf 8523341871) (lf 1130534357749841932) (lf 8523341871) (lf 8523341871)) (node (lf 1594336947366314084) (lf 107764488110136) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 8389566573)) (node (node (lf 6936768500368374268044) (lf 7822230222052832739358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 16845832248) (lf 128107132035209) (lf 128107132035209)) (lf 9150666052579048063176) (lf 3408159)))) (node (node (node (node (lf 1089541) (lf 3408175) (lf 1089541) (lf 1089541)) (node (lf 131403519221927) (lf 105564659515436) (lf 131403519221927) (lf 131403519221927)) (node (lf 59929625468997) (lf 1130531063107223622) (lf 59929625468997) (lf 59929625468997)) (lf 68726792233005)) (node (node (lf 112711552835723) (lf 3309933) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 9298239971626505338924) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 8707502790911056789516) (lf 14295916691) (lf 14295916691)) (lf 132507191877809)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 9372026976508780085344) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 8560117993903508357140) (lf 6510321693) (lf 6510321693)) (lf 136905775440055)) (node (node (lf 125355869642884) (lf 139652339056726) (lf 125355869642884) (lf 125355869642884)) (node (lf 46734143692805) (lf 1130533258372415502) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 8707800060372300988486) (lf 15638241445) (lf 15638241445)) (lf 8523849825))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 131954281152576) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 16846225512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127590573)) (node (node (lf 385039) (lf 3383707) (lf 385039) (lf 385039)) (node (lf 30239992635415) (lf 9150449850652492824628) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 7674638245168773726220) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577880243)) (node (node (lf 253979) (lf 131953073193006) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 1130494775062216712) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 135249997512726) (lf 16980353181) (lf 16980353181)) (lf 66528440393833)) (node (node (lf 11745468587) (lf 9297933718055750565916) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 891803996086911014) (lf 1630279) (lf 1630279)) (lf 6912794663) (lf 8120967233))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 131953275027628) (lf 139651667968076) (lf 131953275027628) (lf 131953275027628)) (node (lf 12322920481182422974478) (lf 5239505895649074839560) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 132507192090799)) (node (node (lf 3288440841) (lf 139648446742556) (lf 3288440841) (lf 3288440841)) (node (lf 135801968320663) (lf 9298113881832055013440) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 135249326424076) (lf 999917328870719638) (lf 999917328870719638)) (lf 134706483601589)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 1130484879725854732) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 130853024677926) (lf 17114587295) (lf 17114587295)) (lf 136905708339384)) (node (node (lf 90673421238057828838834188) (lf 136350046027806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259986953) (lf 1130512369932877872) (lf 57729259986953) (lf 57729259986953)) (lf 13282196226605860044900) (lf 3457297))) (node (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 7084333445201925619756) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096337) (lf 7674737322161552801800) (lf 7584096337) (lf 7584096337)) (lf 7584211049)) (node (node (lf 7748434236364146507923) (lf 1425454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 9298239987019668127816) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056413) (lf 8781442890692871716878) (lf 2056413) (lf 2056413)) (lf 9298276040562678857908)) (node (node (lf 15033680028) (lf 131954818023496) (lf 15033680028) (lf 15033680028)) (node (lf 12953575583) (lf 738675560569667598) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 130854232637496) (lf 1925351) (lf 1925351)) (lf 1139548161054703836)) (node (node (lf 8707709974640019669132) (lf 9297969747952281223198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 1130538758749208632) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1117024664621465800) (lf 3178789)))) (node (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 96218744414351) (lf 105564793733166) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 1130537660177088582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057873101)) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 9372080991117006307372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 82472767504396) (lf 1744981) (lf 1744981)) (lf 132506789224625)) (node (node (lf 118209782145171) (lf 117659287601196) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 9298276037806919712880) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 7305703369191469744150) (lf 8389369933) (lf 8389369933)) (lf 140204310323415)) (node (node (lf 1324114368627269638) (lf 138554572243056) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11953940565910847266820) (lf 1130494775867523092) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443547845) (lf 127557308317776) (lf 16443547845) (lf 16443547845)) (lf 8523817025))) (node (node (node (lf 1006706695) (lf 3506497) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446959) (lf 112163608428616) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854107422429315212) (lf 16375513115) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368016167084)) (node (node (lf 783713206178758790) (lf 1277980) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957927) (lf 8855392017465150701620) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 7305793435686459179020) (lf 1761367) (lf 1761367)) (lf 68727597867093)) (node (node (lf 1269907) (lf 100067638165556) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 891797947497889800) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 8560181053094384680996) (lf 8523620447) (lf 8523620447)) (lf 66528440295481)) (node (node (lf 15772016811) (lf 9371810766343270563868) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 16845684774) (lf 127008023044231) (lf 127008023044231)) (lf 15638257831) (lf 3219847))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 76974940848136) (lf 6510223437) (lf 6510223437)) (lf 140203773485231)) (node (node (lf 1225023080049508360) (lf 98966650126366) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076626847213796245654) (lf 9150593972437638709312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 9003074034455920082956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641205973)) (node (node (lf 10551960982613777399822) (lf 139650191573046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 1130511268005314572) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 8707755012281399296048) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1040507)) (node (node (lf 130303739125925) (lf 7527046288075924013086) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 16845766704) (lf 57729796874249) (lf 57729796874249)) (lf 13282196226605860028488) (lf 3277079))) (node (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 8855247897879028072492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353737) (lf 8707800026287440527368) (lf 132506252353737) (lf 132506252353737)) (lf 62129722695729)) (node (node (lf 99516339626131) (lf 1638472) (lf 99516339626131) (lf 99516339626131)) (node (lf 136351858475188) (lf 9298113888429124780108) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056415) (lf 107761669537806) (lf 2056415) (lf 2056415)) (lf 66528440148023)) (node (node (lf 15033958556) (lf 117661435084876) (lf 15033958556) (lf 15033958556)) (node (lf 17114325175) (lf 882790748645785614) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 108864805060676) (lf 1876069) (lf 1876069)) (lf 9335178535360133824700)) (node (node (lf 61026184060967) (lf 7527172388865490616350) (lf 61026184060967) (lf 61026184060967)) (node (lf 630859) (lf 1130517868833275972) (lf 630859) (lf 630859)) (lf 16040960235) (lf 3309861))))) (node (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 9298113863140357341214) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 1130534361507938372) (lf 1679437) (lf 1679437)) (lf 9224444023324234301610)) (node (node (lf 5167489029) (lf 3178857) (lf 5167489029) (lf 5167489029)) (node (lf 134702591025331) (lf 7822338316140471222316) (lf 134702591025331) (lf 134702591025331)) (node (lf 1080987069898653896) (lf 8781695088973470040072) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 62129454063665)) (node (node (lf 117110136348821) (lf 1966192) (lf 117110136348821) (lf 117110136348821)) (node (lf 499739) (lf 9372062994310682837068) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 127552879132686) (lf 2056395) (lf 2056395)) (lf 140204444672243)) (node (node (lf 1315106069726666756) (lf 131955623329876) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4362543153) (lf 936833944174329870) (lf 4362543153) (lf 4362543153)) (node (lf 7315693637) (lf 129755526299716) (lf 7315693637) (lf 7315693637)) (lf 1148555360443678942))) (node (node (node (lf 9463472261) (lf 3178809) (lf 9463472261) (lf 9463472261)) (node (lf 7010555477762724118670) (lf 109963242962996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871749) (lf 1130531063778312272) (lf 130305886871749) (lf 130305886871749)) (lf 139104396091621)) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 7822338317239982850094) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 8707601870102859120652) (lf 134704470319301) (lf 134704470319301)) (lf 1085498367650955440)) (node (node (lf 819742003734659206) (lf 98967723868206) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1400987) (lf 137999849668635) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 8707754997987748134934) (lf 16980386013) (lf 16980386013)) (lf 9372063017957968363702)) (node (node (lf 100067236438150) (lf 6346391615862070296604) (lf 100067236438150) (lf 100067236438150)) (node (lf 117111747289221) (lf 792723704772952100) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 129757942218856) (lf 7449944167) (lf 7449944167)) (lf 8389599329))) (node (node (node (lf 4764852231) (lf 3342661) (lf 4764852231) (lf 4764852231)) (node (lf 7583834161) (lf 136352864600136) (lf 7583834161) (lf 7583834161)) (node (lf 7449747471) (lf 1130537662458789992) (lf 7449747471) (lf 7449747471)) (lf 1957999)) (node (node (lf 783713206178758790) (lf 105563585773596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 9298276005921082507318) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 8560181039900245147660) (lf 135804116164807) (lf 135804116164807)) (lf 112434676557187077582258228)) (node (node (lf 10478164998020038606868) (lf 131953475846196) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 1130531058946473992) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 96768163708966) (lf 778271) (lf 778271)) (lf 136905775554745)) (node (node (lf 59926672416805) (lf 9371864809538799108124) (lf 59926672416805) (lf 59926672416805)) (node (lf 126458200121478) (lf 1130537658029604902) (lf 126458200121478) (lf 126458200121478)) (lf 16577781927) (lf 3514795))) (node (node (node (lf 4899020807) (lf 3359063) (lf 4899020807) (lf 4899020807)) (node (lf 16308953267) (lf 139653010145376) (lf 16308953267) (lf 16308953267)) (node (lf 794705) (lf 90169080578056) (lf 794705) (lf 794705)) (lf 1144046262788341934)) (node (node (lf 82814444134824463330082835) (lf 116558836432926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279136309) (lf 9372026958916594040896) (lf 66524279136309) (lf 66524279136309)) (node (lf 778315) (lf 6493992582353198022670) (lf 778315) (lf 778315)) (lf 139104664330421)) (node (node (lf 14966579343) (lf 123158187999296) (lf 14966579343) (lf 14966579343)) (node (lf 4228309023) (lf 1130531059214909452) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 130853695766576) (lf 942181) (lf 942181)) (lf 2056435)) (node (node (lf 130304007577741) (lf 6715425577628246376478) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 1130534360165761072) (lf 128107132035269) (lf 128107132035269)) (lf 132506789388489) (lf 3490077)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 131403519221931) (lf 9298275992726942973982) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162629) (lf 1130517868967493702) (lf 59928820162629) (lf 59928820162629)) (lf 68727060930637)) (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 9371864818334892130348) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151123) (lf 7674485122781442850828) (lf 5839151123) (lf 5839151123)) (lf 132507192107185)) (node (node (lf 954862087519248530) (lf 95669054717996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558540946620442) (lf 9372081013107238862932) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 8707908115977032499214) (lf 6510321749) (lf 6510321749)) (lf 140204444672215)) (node (node (lf 125905692565637) (lf 131955757547606) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 16845488142) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 9003074065242245660740) (lf 15906709733) (lf 15906709733)) (lf 9408965512754617893054))) (node (node (node (lf 10000375941) (lf 3473723) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715618958) (lf 136351656640566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 1130537660848177232) (lf 130306155323533) (lf 130306155323533)) (lf 139104396091565)) (node (node (lf 3154239495) (lf 3473789) (lf 3154239495) (lf 3154239495)) (node (lf 34638441930775) (lf 9372080992216517935150) (lf 34638441930775) (lf 34638441930775)) (node (lf 134704470204565) (lf 8560036924712169029644) (lf 134704470204565) (lf 134704470204565)) (lf 16443662547)) (node (node (lf 963870386419851398) (lf 112161863598126) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548349) (lf 1130481580922486792) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 9076734915458884042774) (lf 14832803997) (lf 14832803997)) (lf 9372058511608756486326)) (node (node (lf 1035927981531652230) (lf 109961632350236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026932878649892996) (lf 1130500274633703462) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449927719) (lf 8389402689))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607919) (lf 131955086458956) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375923727) (lf 1130537662861443182) (lf 6375923727) (lf 6375923727)) (lf 8523735087)) (node (node (lf 3288457225) (lf 131951865233436) (lf 3288457225) (lf 3288457225)) (node (lf 135801968418967) (lf 9298077853035035983936) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 127552744914956) (lf 122609976533143) (lf 122609976533143)) (lf 136905641320629)) (node (node (lf 14832345229) (lf 105565330604086) (lf 14832345229) (lf 14832345229)) (node (lf 12685058205) (lf 1130538755527983112) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 108862791794726) (lf 15101321375) (lf 15101321375)) (lf 1121531563521933496)) (node (node (lf 90673421238059478307651620) (lf 9372080982320913285148) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 1130511270421233712) (lf 40136939708425) (lf 40136939708425)) (lf 66527500738633) (lf 3293449))) (node (node (node (lf 109960357789828) (lf 3440987) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638579221) (lf 138555109113976) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223437) (lf 7674728314962298044424) (lf 6510223437) (lf 6510223437)) (lf 7584211053)) (node (node (lf 12013723795) (lf 138549069316126) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058732695604) (lf 8855355999663247949896) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1827037) (lf 7674638246268285353998) (lf 1827037) (lf 1827037)) (lf 9298276040563618382004)) (node (node (lf 15101075615) (lf 139650862661696) (lf 15101075615) (lf 15101075615)) (node (lf 8523341855) (lf 1130537656284774412) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 108863999754296) (lf 1892581) (lf 1892581)) (lf 8389500989)) (node (node (lf 8707709976289488486564) (lf 7896017198347805163550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249747652) (lf 1130531062167699512) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1117024664621465828) (lf 3440927)))) (node (node (node (node (lf 872488965) (lf 3457327) (lf 872488965) (lf 872488965)) (node (lf 105015240155279) (lf 109962706092076) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 1130533262130511942) (lf 59928551661581) (lf 59928551661581)) (lf 110016382146554406048989228)) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 9372026947921477763116) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 6051198665889813790732) (lf 16309215443) (lf 16309215443)) (lf 132507057856721)) (node (node (lf 47832447049751) (lf 109962706092076) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 9298276029010826690656) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 129752305074196) (lf 6241820749) (lf 6241820749)) (lf 136905775308983)) (node (node (lf 125356406513796) (lf 131956428636256) (lf 125356406513796) (lf 125356406513796)) (node (lf 55531042086981) (lf 1071941932995690510) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 127556637229126) (lf 16443613413) (lf 16443613413)) (lf 8523849793))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 136352327729216) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 15838961772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130307497500845)) (node (node (lf 3154370575) (lf 3408255) (lf 3154370575) (lf 3154370575)) (node (lf 65424633159703) (lf 9298023803242437673012) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 96766418878476) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16309182643)) (node (node (lf 221203) (lf 136351119769646) (lf 221203) (lf 221203)) (node (lf 8389140541) (lf 1130500272620437512) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 96768029491236) (lf 1826911) (lf 1826911)) (lf 66528440393785)) (node (node (lf 11611234443) (lf 8855301932278463594524) (lf 11611234443) (lf 11611234443)) (node (lf 5839069255) (lf 1130512369261789222) (lf 5839069255) (lf 5839069255)) (lf 16040927463) (lf 7584096321))) (node (node (node (lf 10134610055) (lf 3408207) (lf 10134610055) (lf 10134610055)) (node (lf 1080969475564880044) (lf 131955623329876) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12322920488879407054862) (lf 5460866824533992112136) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 140203907735783)) (node (node (lf 5435924489) (lf 1294366) (lf 5435924489) (lf 5435924489)) (node (lf 7010591510958326464662) (lf 9371900858127027437632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 8707908114877520871436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104933028069)) (node (node (lf 10551816850382935736334) (lf 131953610063926) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091037) (lf 1130494775330652172) (lf 16980091037) (lf 16980091037)) (node (lf 1144037465621446814) (lf 107763951239216) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 136905574121656)) (node (node (lf 90673421238059478307602444) (lf 138549069316126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 936845489918836784) (lf 57729796874309) (lf 57729796874309)) (lf 13282160193960349040712) (lf 3490065))) (node (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 8855220876281263800364) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 108860778528776) (lf 123709085556937) (lf 123709085556937)) (lf 62129856913457)) (node (node (lf 1220629) (lf 1474612) (lf 1220629) (lf 1220629)) (node (lf 136902151184565) (lf 9298276015816687157320) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810587) (lf 9002803819577788989454) (lf 1810587) (lf 1810587)) (lf 2023543)) (node (node (lf 123158188507292) (lf 136352864600136) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114341567) (lf 747682759824424974) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 134152767569976) (lf 1990887) (lf 1990887)) (lf 1139548161054703804)) (node (node (lf 8707709976289488437388) (lf 7527136360068471586846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249747592) (lf 891820488761327684) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1117024664621449416) (lf 3195173)))) (node (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 109962840309806) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 1130538759688732742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057873069)) (node (node (lf 774704907278172292) (lf 3277173) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 7379562416274619760686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 6125057699778824273932) (lf 46734814781461) (lf 46734814781461)) (lf 1085498367919587536)) (node (node (lf 100615985488007) (lf 131952938975276) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 9372063014101892137072) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 96767089967126) (lf 6241755165) (lf 6241755165)) (lf 140204310323383)) (node (node (lf 1324114369164140550) (lf 139654083887216) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 117111747322053) (lf 1130511268542185492) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 129756331606096) (lf 16443547813) (lf 16443547813)) (lf 8523751521))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1543577607) (lf 1543577607)) (node (lf 7583703087) (lf 116561655005256) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 16846323828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8855504637150434525356)) (node (node (lf 86871016292486) (lf 94568469331996) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669491) (lf 9371900851529957670964) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 107761535320076) (lf 65426780905495) (lf 65426780905495)) (lf 68727597867061)) (node (node (lf 1269899) (lf 105565196386356) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 1130512367248523272) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 114360215797796) (lf 6510338079) (lf 6510338079)) (lf 8121131113)) (node (node (lf 1053937981860438154) (lf 7527172387765978988572) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 126458200129735) (lf 1130531060959739942) (lf 126458200129735) (lf 126458200129735)) (lf 16577847527) (lf 3293443))) (node (node (node (lf 13355901063) (lf 3375445) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (node (lf 7583965261) (lf 8559919828922833928200) (lf 7583965261) (lf 7583965261)) (lf 140203773452463)) (node (node (lf 1225023082331226124) (lf 100066161770526) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9076653869361651826838) (lf 9298167925027583557696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 8781316789903305113614) (lf 778333) (lf 778333)) (lf 136905641205941)) (node (node (lf 86441664369572064459407374) (lf 109964048269376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 1130512367516958732) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 9002902917461288992816) (lf 15101321425) (lf 15101321425)) (lf 1007731)) (node (node (lf 130303739125901) (lf 9150359766565317345310) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 1044931880975925296) (lf 114912455614661) (lf 114912455614661)) (lf 136905372803303) (lf 3375389))) (node (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 7527091331768779194412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 127552476479496) (lf 123159329734856) (lf 123159329734856)) (lf 7584194641)) (node (node (lf 117108525670547) (lf 1671244) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 9371900864724097204300) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826971) (lf 7674737325460087685134) (lf 1826971) (lf 1826971)) (lf 69826975260727)) (node (node (lf 1351717) (lf 131955086458956) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 1130511268139532302) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 114362363281476) (lf 7315726437) (lf 7315726437)) (lf 2089087)) (node (node (lf 61026184060943) (lf 9371846796239801221150) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 13154607172) (lf 15772262603) (lf 15772262603)) (lf 15906726091) (lf 3326245))))) (node (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 9150666011339979096094) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388921925) (lf 1130537660042870852) (lf 44535388921925) (lf 44535388921925)) (lf 1941613)) (node (node (lf 3020136461) (lf 3211625) (lf 3020136461) (lf 3020136461)) (node (lf 99517816152213) (lf 8855355984270085161004) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 8781713103371979554824) (lf 1728595) (lf 1728595)) (lf 111225344864161882050265136)) (node (node (lf 117110136283269) (lf 2031736) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007677) (lf 9372081008709192351820) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 129751902421006) (lf 1663131) (lf 1663131)) (lf 136905775538391)) (node (node (lf 1315106070263537668) (lf 136353669906516) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11806208975238779568176) (lf 936826796073680910) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 130855037943876) (lf 7852564549) (lf 7852564549)) (lf 1148555360443678910))) (node (node (node (lf 10000343173) (lf 3211577) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 131953475846196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871693) (lf 1130533262801600592) (lf 130305886871693) (lf 130305886871693)) (lf 132507057823949)) (node (node (lf 918828892453707908) (lf 3219847) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 9371864819434403758126) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 9002749775282748817420) (lf 117112149942421) (lf 117112149942421)) (lf 1085497268139327664)) (node (node (lf 963857191810515078) (lf 100067235512366) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056363) (lf 96767426125872) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 8781541974282720559126) (lf 15101304989) (lf 15101304989)) (lf 9372063017957968232630)) (node (node (lf 126456052433063) (lf 7526983236581629083676) (lf 126456052433063) (lf 126456052433063)) (node (lf 125908377182341) (lf 882795697320525860) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986815079) (lf 134156257230956) (lf 7986815079) (lf 7986815079)) (lf 8389599297))) (node (node (node (lf 2617434119) (lf 3162439) (lf 2617434119) (lf 2617434119)) (node (lf 11216124835161333678124) (lf 138551887888456) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449698375) (lf 1130538761970434152) (lf 7449698375) (lf 7449698375)) (lf 8523751535)) (node (node (lf 1006739465) (lf 109961632350236) (lf 1006739465) (lf 1006739465)) (node (lf 135802102669463) (lf 7822338327135587500096) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 8707754992490189996044) (lf 118211661586583) (lf 118211661586583)) (lf 112434676557187076642734132)) (node (node (lf 10478164998020038606860) (lf 136351522422836) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 1130533257969762312) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 107763280150566) (lf 8523603999) (lf 8523603999)) (lf 136905775456441)) (node (node (lf 59926672416781) (lf 9150666010240467468316) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 1130538757541249062) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3547567))) (node (node (node (lf 1188989884648439812) (lf 3424599) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1089971177462849682) (lf 136355548954736) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 925777) (lf 7674638242969750470664) (lf 925777) (lf 925777)) (lf 1144045712696983726)) (node (node (lf 10134659219) (lf 117658348077086) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 9298276011418640646208) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 90169483231246) (lf 680011) (lf 680011)) (lf 134705544077493)) (node (node (lf 8191210140077751713934) (lf 131954281152576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 1062926485121359884) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 135251742343216) (lf 942183) (lf 942183)) (lf 2056427)) (node (node (lf 130304812884133) (lf 7084360459103108497438) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 1130538758212337712) (lf 114912455598217) (lf 114912455598217)) (lf 136904835899593) (lf 3522845)))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 1204363) (lf 1204363)) (node (lf 105015240155303) (lf 9372062969021915398174) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 13288824902) (lf 44535388872717) (lf 44535388872717)) (lf 68727060930605)) (node (node (lf 95118293049483) (lf 3195245) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447573) (lf 9298113870836938735660) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 78074720927756) (lf 14430150867) (lf 14430150867)) (lf 132507192074449)) (node (node (lf 954862087049461892) (lf 98967589650476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 9150666047623862812768) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 8781695092272004923406) (lf 6510321741) (lf 6510321741)) (lf 140204444672183)) (node (node (lf 98967590576260) (lf 136353804124246) (lf 98967590576260) (lf 98967590576260)) (node (lf 1613893) (lf 1044920335231418382) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 114362497499206) (lf 16443580645) (lf 16443580645)) (lf 8523849849))) (node (node (node (lf 11074117765) (lf 3506491) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 109964048269376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 1130538760359821392) (lf 130306960629957) (lf 130306960629957)) (lf 132507057627309)) (node (node (lf 3154370575) (lf 3539325) (lf 3154370575) (lf 3154370575)) (node (lf 31339772698647) (lf 7822284277342989189172) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 8707610877302113878028) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443662515)) (node (node (lf 1269787) (lf 116559910174766) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 1130484879457419272) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 129752439291926) (lf 16980353229) (lf 16980353229)) (lf 2039929)) (node (node (lf 1400875) (lf 7379472334386467536924) (lf 1400875) (lf 1400875)) (node (lf 1026937276696404100) (lf 1130504672680280102) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7986798663) (lf 8121098337))) (node (node (node (lf 10134560903) (lf 3457357) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607917) (lf 136353133035596) (lf 132504104607917) (lf 132504104607917)) (node (lf 12322920488879407054918) (lf 1130538762373087342) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 110621361578709332567834670)) (node (node (lf 5435940873) (lf 136349911810076) (lf 5435940873) (lf 5435940873)) (node (lf 105015642742935) (lf 9371864829330008408128) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 129751768203276) (lf 135804116066455) (lf 135804116066455)) (lf 139104664576213)) (node (node (lf 14832607389) (lf 109963377180726) (lf 14832607389) (lf 14832607389)) (node (lf 16980091061) (lf 698136016963354636) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 114360350015526) (lf 17114587351) (lf 17114587351)) (lf 136905708437688)) (node (node (lf 90673421184014633310388236) (lf 95668115193886) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874311) (lf 891809487940616219) (lf 57729796874311) (lf 57729796874311)) (lf 66528037642313) (lf 3375377))) (node (node (node (lf 13422895238) (lf 3473755) (lf 13422895238) (lf 13422895238)) (node (lf 29140480991253) (lf 139654620758136) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 107761266884616) (lf 7583965261) (lf 7583965261)) (lf 62129856946257)) (node (node (lf 14161207443) (lf 139648580960286) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 9150593976835685220424) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 96766553096206) (lf 1810643) (lf 1810643)) (lf 9150688575524852891828)) (node (node (lf 15101075613) (lf 112163608428616) (lf 15101075613) (lf 15101075613)) (node (lf 12953575607) (lf 1130538755796418572) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 114361557975096) (lf 1925349) (lf 1925349)) (lf 114852565098911132447113276)) (node (node (lf 8707655931444491223180) (lf 8855247890182446678046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936859236700815496) (lf 1130533261190987832) (lf 936859236700815496) (lf 936859236700815496)) (lf 1080992019110461640) (lf 3473695)))) (node (node (node (node (lf 1409359877) (lf 3506479) (lf 1409359877) (lf 1409359877)) (node (lf 131404458762415) (lf 123156845821996) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344237589254090412032012) (lf 1071965573368102982) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 110016824868412175078228012)) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025301) (lf 9298276000423524368428) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 6493920523659648335884) (lf 14430134419) (lf 14430134419)) (lf 132507057856689)) (node (node (lf 10256777044238822162438) (lf 112161729380396) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056381) (lf 9372063005305799114848) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 7305658333195195957270) (lf 8389369941) (lf 8389369941)) (lf 140204310421719)) (node (node (lf 1368103) (lf 138553498501216) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 1130534357884059662) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 129755660517446) (lf 15906676933) (lf 15906676933)) (lf 8523817073))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (node (lf 62125695688749) (lf 138551351017536) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 16846258284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127393965)) (node (node (lf 96217938911371) (lf 3506559) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 7822338320538517733428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 8560081960708442816524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056519836713138)) (node (node (lf 1286299) (lf 138550143057966) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 882790748243132424) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 107763145932836) (lf 6510338135) (lf 6510338135)) (lf 8121147497)) (node (node (lf 15772000427) (lf 9150449837458353291292) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504451858438) (lf 936839992360697894) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16577798375) (lf 3187075))) (node (node (node (lf 11208351879) (lf 3440975) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685166) (lf 136353669906516) (lf 131954281685166) (lf 131954281685166)) (node (lf 12322920488879407022094) (lf 6493884492663606050824) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 132507192058031)) (node (node (lf 5436219405) (lf 94568603549726) (lf 5436219405) (lf 5436219405)) (node (lf 9076653869361651925158) (lf 9371909865326282195008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 8781695091172493295628) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104933028053)) (node (node (lf 10551960965571011592206) (lf 136351656640566) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9298023808193998979228) (lf 1130500272888872972) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 7674737344151785357360) (lf 1843297) (lf 1843297)) (lf 2056315)) (node (node (lf 97318390292645) (lf 6641602572536254922782) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 1130517867491098672) (lf 44535120437257) (lf 44535120437257)) (lf 13282196222757368004680) (lf 3522833))) (node (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 7527082324569524437036) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 114358336749576) (lf 132505178579145) (lf 132505178579145)) (lf 7584194665)) (node (node (lf 29139004465171) (lf 1490998) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565532897460) (lf 9372062992111659581512) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 101164599672846) (lf 1827027) (lf 1827027)) (lf 69827109511283)) (node (node (lf 123158188507292) (lf 138551887888456) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292335) (lf 1130494775464869902) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 135252279214136) (lf 1990891) (lf 1990891)) (lf 1139548161054572732)) (node (node (lf 1433647) (lf 8855301933377975222302) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 1130512371275055172) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7449976939) (lf 3227941)))) (node (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 105015105872015) (lf 131953073193006) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 13959913552) (lf 114912724082885) (lf 114912724082885)) (lf 139104127639757)) (node (node (lf 918820095354028164) (lf 3252619) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759956) (lf 8855301942174068244526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 7305649320498383061004) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919587504)) (node (node (lf 118208171532423) (lf 136350985551916) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 9372081028500401651824) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 9076590800270807924758) (lf 8389369885) (lf 8389369885)) (lf 140204310192311)) (node (node (lf 10847144912193109417990) (lf 138555109113976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 1130512368053829652) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 130855843250256) (lf 15369543845) (lf 15369543845)) (lf 8523751489))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 4362477613) (lf 117661166649416) (lf 4362477613) (lf 4362477613)) (node (lf 5436432455) (lf 16846340214) (lf 5436432455) (lf 5436432455)) (lf 9298240007368015970476)) (node (node (lf 95667109314694) (lf 95667980976156) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015777091751) (lf 9150666023434607001652) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248672326) (lf 8560172032700990390284) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 66528305913909)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 936833943771676680) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 129753378816036) (lf 778327) (lf 778327)) (lf 66528306077753)) (node (node (lf 1417261) (lf 7822338307344378200092) (lf 1417261) (lf 1417261)) (node (lf 117661167575174) (lf 1130533259983028262) (lf 117661167575174) (lf 117661167575174)) (lf 16040911047) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (node (lf 663629) (lf 6493893499862860808200) (lf 663629) (lf 663629)) (lf 1144046262788374758)) (node (node (lf 1225023082331226120) (lf 105563719991326) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9076653868811560468630) (lf 9371954901322555981888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 7305586271203111387150) (lf 761939) (lf 761939)) (lf 136905641074869)) (node (node (lf 10671546511) (lf 112163071557696) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 1130517865075179532) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 114361021104176) (lf 15101305041) (lf 15101305041)) (lf 1007723)) (node (node (lf 97318390243469) (lf 7084333437505344225310) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 1130531061630828592) (lf 110514274869385) (lf 110514274869385)) (lf 132506789404873) (lf 3391773))) (node (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 7379562415175108132908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 131955422757064) (lf 129751499767816) (lf 131955422757064) (lf 131955422757064)) (lf 7584194609)) (node (node (lf 117110136283283) (lf 1736788) (lf 117110136283283) (lf 117110136283283)) (node (lf 136352328261812) (lf 9150593979034708475980) (lf 136352328261812) (lf 136352328261812)) (node (lf 1728715) (lf 108861181181966) (lf 1728715) (lf 1728715)) (lf 65428660084791)) (node (node (lf 29140078338053) (lf 136353133035596) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325167) (lf 891797947900542990) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 8560226106682844512324) (lf 7852597349) (lf 7852597349)) (lf 8523800687)) (node (node (lf 25841409253391) (lf 7822338308443889827870) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 16845930564) (lf 13758980235) (lf 13758980235)) (lf 15906726059) (lf 3162407))))) (node (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 97318524510375) (lf 9298239963929923944478) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 1130538759554515012) (lf 59928551710789) (lf 59928551710789)) (lf 68727060930667)) (node (node (lf 5167620109) (lf 3228009) (lf 5167620109) (lf 5167620109)) (node (lf 134702322573477) (lf 9150503889449974857772) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 6493893502061884063756) (lf 5839167571) (lf 5839167571)) (lf 132507192107241)) (node (node (lf 810733704834072708) (lf 2064508) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516139) (lf 9150666041026793046100) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 130851414065166) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905775538359)) (node (node (lf 99517413499013) (lf 138552693194836) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575601) (lf 1130517865209397262) (lf 12953575601) (lf 12953575601)) (node (lf 7852564517) (lf 134153572876356) (lf 7852564517) (lf 7852564517)) (lf 1148555360443547838))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 8781442908838841073806) (lf 109963377180726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 1071971070926241872) (lf 130306155323589) (lf 130306155323589)) (lf 132507057823917)) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 9298113871936450363438) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 7305658327697637818380) (lf 134705007206597) (lf 134705007206597)) (lf 7986913395)) (node (node (lf 963870386419851410) (lf 105564793733166) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056347) (lf 2056219) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 9076689879462610255894) (lf 14832804045) (lf 14832804045)) (lf 9150697582724241866934)) (node (node (lf 126455515504774) (lf 9150296715071022415900) (lf 126455515504774) (lf 126455515504774)) (node (lf 1026937276964864197) (lf 891802896575283236) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047274567) (lf 135255768875116) (lf 7047274567) (lf 7047274567)) (lf 8389533793))) (node (node (node (lf 4764917767) (lf 3293511) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783085) (lf 139651399532616) (lf 106114751783085) (lf 106114751783085)) (node (lf 5033746447) (lf 1130534364192292972) (lf 5033746447) (lf 5033746447)) (lf 69826572574767)) (node (node (lf 3288457229) (lf 112160655638556) (lf 3288457229) (lf 3288457229)) (node (lf 100617327796375) (lf 8855355995265201438784) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 114358605185036) (lf 135804116164759) (lf 135804116164759)) (lf 139104933028083)) (node (node (lf 85837127663780156267462668) (lf 138550545711156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 1130534357481406472) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 8707745999584586399782) (lf 15101321431) (lf 15101321431)) (lf 136905641238713)) (node (node (lf 59926403915789) (lf 9298275991627431346204) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 828759096714264624) (lf 44535120453701) (lf 44535120453701)) (lf 9076870068535266164902) (lf 3178761))) (node (node (node (lf 9195012228) (lf 3359067) (lf 9195012228) (lf 9195012228)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 96766150443016) (lf 62127843418185) (lf 62127843418185)) (lf 1974385)) (node (node (lf 12013707411) (lf 131951999451166) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 9372062987713613070400) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007699) (lf 8781388847497343172622) (lf 1007699) (lf 1007699)) (lf 9298276040563618513108)) (node (node (lf 12953313437) (lf 136352327729216) (lf 12953313437) (lf 12953313437)) (node (lf 4228243487) (lf 1130533258238197772) (lf 4228243487) (lf 4228243487)) (node (lf 942187) (lf 9076843016143592292400) (lf 942187) (lf 942187)) (lf 2072701)) (node (node (lf 130303739076749) (lf 7527082316872943042590) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 1130511270958104632) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803273) (lf 3359007)))) (node (node (node (node (lf 80273610948740) (lf 3359023) (lf 80273610948740) (lf 80273610948740)) (node (lf 97318524477583) (lf 95669054717996) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 16845946950) (lf 59928820162573) (lf 59928820162573)) (lf 62129722466349)) (node (node (lf 112710479093899) (lf 3244397) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702859493557) (lf 9150666019036560490540) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 8559928838321111941132) (lf 16309199059) (lf 16309199059)) (lf 132507192074417)) (node (node (lf 954862087519248516) (lf 100067101294636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548467) (lf 9298240000213807661152) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 8781713106670514438158) (lf 8389402717) (lf 8389402717)) (lf 136905775440087)) (node (node (lf 125356406571173) (lf 138552827412566) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 1130531059349127182) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 8560226107782356140102) (lf 15638241477) (lf 15638241477)) (lf 8523849841))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 15570526312) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590605)) (node (node (lf 253967) (lf 3359103) (lf 253967) (lf 253967)) (node (lf 65424767508519) (lf 8855301945472603127860) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 7305703363693911605260) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577880275)) (node (node (lf 237595) (lf 117659421818926) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 1130485978969063432) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 130851950936086) (lf 14832738461) (lf 14832738461)) (lf 8121147509)) (node (node (lf 3154485291) (lf 7527046286976412385308) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276964839556) (lf 1130511269750145062) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7986798631) (lf 8121098305))) (node (node (node (lf 11208302727) (lf 3490125) (lf 11208302727) (lf 11208302727)) (node (lf 105564995961004) (lf 138552156323916) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322848423588385046542) (lf 1130538762775740532) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 140203907735787)) (node (node (lf 5436219407) (lf 138548935098396) (lf 5436219407) (lf 5436219407)) (node (lf 135802505322663) (lf 9150539929242110165056) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 134149814779916) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104664576181)) (node (node (lf 8117414155484147122316) (lf 112162400469046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 1130481581190922252) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 129753513033766) (lf 14967038111) (lf 14967038111)) (lf 1121531563521933496)) (node (node (lf 90673421238059478307651596) (lf 109961766567966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 891809493645049904) (lf 44535120453641) (lf 44535120453641)) (lf 108807751488355205487820872) (lf 3408145))) (node (node (node (lf 13422895236) (lf 3539291) (lf 13422895236) (lf 13422895236)) (node (lf 64324987412517) (lf 139654889193596) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 8707745983091911983112) (lf 6510223433) (lf 6510223433)) (lf 62129856946225)) (node (node (lf 14161436819) (lf 1409068) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 9150666034429723279432) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810635) (lf 8707655914397899292686) (lf 1810635) (lf 1810635)) (lf 9298262528114529304756)) (node (node (lf 12886196380) (lf 116561655005256) (lf 12886196380) (lf 12886196380)) (node (lf 12953575599) (lf 675618017685717006) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 129754720993336) (lf 1990885) (lf 1990885)) (lf 139104664527037)) (node (node (lf 8707709976289488486540) (lf 9150395795362336374814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 1130534360702631992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1117020816129425608) (lf 3490079)))) (node (node (node (node (lf 2483101701) (lf 3522863) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221903) (lf 131952938975276) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 1130534361642156102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104396091627)) (node (node (lf 112711552835717) (lf 3457393) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 9372062976718496792620) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089988771796639890) (lf 7674512144379207122956) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 132507057660081)) (node (node (lf 118208171532435) (lf 116559775957036) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 9372081019704308629600) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 91269531746326) (lf 6241820701) (lf 6241820701)) (lf 140204310421687)) (node (node (lf 56628540203047) (lf 136355548954736) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940561512800755716) (lf 1130537656418992142) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676901) (lf 134153707094086) (lf 15906676901) (lf 15906676901)) (lf 8523817057))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 4362477615) (lf 139650862661696) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 16846274670) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298240007368016167116)) (node (node (lf 96217938911367) (lf 86871887822876) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 8855355988668131672116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 8707655913298387664908) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2007157)) (node (node (lf 1302683) (lf 139649654702126) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 1130511267736879112) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 108862657576996) (lf 794719) (lf 794719)) (lf 8121147449)) (node (node (lf 11745452171) (lf 9298023790048298139676) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 1130517866820010022) (lf 127008023060679) (lf 127008023060679)) (lf 15638257863) (lf 3195139))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 131954281685164) (lf 138552693194836) (lf 131954281685164) (lf 131954281685164)) (node (lf 1712209) (lf 7674476113383164837896) (lf 1712209) (lf 1712209)) (lf 140203907735727)) (node (node (lf 5436219401) (lf 95668115193886) (lf 5436219401) (lf 5436219401)) (node (lf 9076653869361651925142) (lf 8855446067257749012544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 8781713105571002810380) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104933028021)) (node (node (lf 10551960982613777399830) (lf 138550679928886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 1130504670935449612) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 108863462883376) (lf 6510321745) (lf 6510321745)) (lf 1024123)) (node (node (lf 130304007577771) (lf 7379472335485979164702) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 11812429872) (lf 57729259970569) (lf 57729259970569)) (lf 13282196226605860044872) (lf 3358995))) (node (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 7822230229749414133804) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 8560226073697495678984) (lf 132506252353741) (lf 132506252353741)) (lf 62129722695761)) (node (node (lf 46732801187861) (lf 1572928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120780468) (lf 9150539935839179931724) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827019) (lf 8781478919489890746382) (lf 1827019) (lf 1827019)) (lf 69827109511255)) (node (node (lf 15033958558) (lf 116561923440716) (lf 15033958558) (lf 15033958558)) (node (lf 12819292319) (lf 792718756098211854) (lf 12819292319) (lf 12819292319)) (node (lf 133056612319460) (lf 7674737355146901635140) (lf 133056612319460) (lf 133056612319460)) (lf 1139548160517701820)) (node (node (lf 26941189316623) (lf 9150449838557864919070) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 936856485035114564) (lf 1663051) (lf 1663051)) (lf 7315742795) (lf 3260709)))) (node (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 138550143057966) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 16846028880) (lf 130306155323595) (lf 130306155323595)) (lf 139104127639725)) (node (node (lf 918828891447050372) (lf 3342711) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 9150449847353957941294) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544200348022960848916) (lf 90169349013516) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8892402629997261095088)) (node (node (lf 118209782210711) (lf 138550008840236) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 9372081032898448162936) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 101165136543766) (lf 15101305045) (lf 15101305045)) (lf 135805189939383)) (node (node (lf 100617059360903) (lf 139654620758136) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 16845537300) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 134154378182736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 8523620417))) (node (node (node (lf 4764803079) (lf 3195205) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446957) (lf 123158724870216) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747527) (lf 1130533264412213352) (lf 7449747527) (lf 7449747527)) (lf 9298226494919463764140)) (node (node (lf 95668115988618) (lf 98966515908636) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802505339063) (lf 9298276004821570879540) (lf 135802505339063) (lf 135802505339063)) (node (lf 12617996332616565440534) (lf 8707745985290935238668) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 68727329169461)) (node (node (lf 10478020865789331144716) (lf 112162266251316) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107741) (lf 10402988040) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 130852890460196) (lf 6376054815) (lf 6376054815)) (lf 8121032761)) (node (node (lf 59926403964965) (lf 9150503880653881835548) (lf 59926403964965) (lf 59926403964965)) (node (lf 126457260597382) (lf 1071947981182058534) (lf 126457260597382) (lf 126457260597382)) (lf 16040911015) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 131956428636256) (lf 16308936883) (lf 16308936883)) (node (lf 663625) (lf 7674485120582419595272) (lf 663625) (lf 663625)) (lf 1080995317913796782)) (node (node (lf 1225023082331209736) (lf 109961766567966) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1515577) (lf 9150666030031676768320) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 7674521152677973508110) (lf 761931) (lf 761931)) (lf 139104664461525)) (node (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (node (lf 8523358271) (lf 10403020812) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095056) (lf 127555160834096) (lf 123709958095056) (lf 123709958095056)) (lf 2072827)) (node (node (lf 130304007577765) (lf 7379481342685233922078) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 1130533260654116912) (lf 128107132035271) (lf 128107132035271)) (lf 136904835915977) (lf 3440925))) (node (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 8855301941074556616748) (lf 101716973740197) (lf 101716973740197)) (node (lf 131956429430988) (lf 134149546344456) (lf 131956429430988) (lf 131956429430988)) (lf 62129722499121)) (node (node (lf 99516339626117) (lf 1753174) (lf 99516339626117) (lf 99516339626117)) (node (lf 499763) (lf 9150666036628746534988) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 114358739402766) (lf 2056403) (lf 2056403)) (lf 69826975031351)) (node (node (lf 55528894341157) (lf 138552156323916) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 1130512367651176462) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 8707800059272789360708) (lf 7047258181) (lf 7047258181)) (lf 115457101795695841518534718)) (node (node (lf 61026049777679) (lf 9150503881753393463326) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 1130531062973005892) (lf 15772246155) (lf 15772246155)) (lf 16040943819) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p26067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc4ac4e9583d607cc0d9809c9d271c8c39082d109a13a4616284d09d1f01c404e4e8d827604d404e448f891e1ad2745c07101753a260d9800e9d0f0abc0cd4e8580920ed2688c2f71a21226e44a889a9d07096c194489d8b7e15da40cc89d10313a062e98e7f833239f633188829c67002c7194e7b8362088a42fc8a110bd39e62bb87630d5e141a451c5b30bd5211645188449cef01340344e758446197a355c7630d5539ce2bf83d3072d39c632f81b10651208e0eb83288d571aac28347fd85d21ff445188229cdf1b8c3ba4e6d81ca0422735c3f90a1a1052052c55106fe1e22050c0a1000a0292734c46b01b5399e293839b086539963b0854d0e3a1e1a731c13106ce02cc0ac4e618bce11d43524e5f86e61d8438187869cbb1b7c36685768eef1d841b985490f0e16ec1a385230eee396e2fc8d549cb31524721441b8362091c1144417882e137c20d4e438ec20dcc3c44b11898226563df87ea9327264c586878d1621264e3c787a11629258e4c989950f52258a703c52d0eed35563af87750eee1aa42c98576821f092c34e410b8216001c0874d4b804e166c037c293032501b6037800300d9352626984d10b820efa3dcc00d0016153c05d47b78f9200043dc87b69a4f17fc2004d1980b63462692c7610e061e1c27a86b49a3313347034d1786fa1e2a68ac58f074d2f362c885ec90af19cc2d185d6894f16040c140c1858206a2031c0d1007600f401f8039006e018c0608cdd1a32345410784a702aa3492253c0630076030401f8037007a34540688d19007233741078643034e068c2e18d270efa2424251c3790f0905362e281a6818303040318d168183171401b81a70182018c01d8039041e3382060c06301a200ec68d406381a2034c01e803f007200dc0a6806319f635546a4815d0181087625184a70a0d018e0a6806304391f062aa8174843b00f401f8d4a843308440aac5bf034d018e0a6803f007233f401b815d018200dc0a680d101a6018c01d803f00722f3c5e88bcd02a9030610780c082ab05747218e2104320874163832911f2234c2a181550fda1f0442b844f07f223ec239817709970d140b8414d81a600f40a684cb1a9938ce00680ba9c1705dc292816e8997132c01e8039029a33a2265c14d01a200f401b815d1c86377405d8e33001a049426584cd098a3964283855d02ee05c42978d431c16022447d4e598ec22eac5e2821717821df44844e5784c60ca2717c6dd0e9d33e612d82d4829b00dc2e2814d034d1026019810c829b1024069814d0072083c67f48258fe62092204c0d301a235740a6c409029a38bc031803911f20f6c67c44098b8a00dc20483c29cab03940944409899a132c0a685c5006e0efc0d380d3007600fc01c8211041a1e2c72a811f11a62424098854302aa1fb43e0885708aa113c3228409120611d447d4e55806e06a23c5c7610f1538be1078e42829b00e40688ced0b8a034401c803702ba390c7198e29077e0f0c10c821d07b6132c2628e2f1796141c2ae8e21058e05340b84e2f806e17141df83db02ba38cc06880d300fe00ec01f803911a604c42a181550fda1f0442b844f081223ec6ff817117b238ba68bc03d0076345a729c035001d394624685069c9f25ac3cd89649127228c4494e4d972a2e4c2834e4b8fe62212724c59d006a0eaa420c8711081391e2de83c29c8b1a6412a47f3914a1fca721c15d017d05360a683289c830b844794e3f87be38f62db83be9c771e744904e3981ce0ca2710c15d1c411fee0c187bd8f7a1fea03ec13b00f938de1068207065138d66ef83989c6701e405d4e3187860fc2717c52f026a00dc1e184cb098a141c1fe80bb19d938b62e282249c571e6c3c88a909c5337745bb4e27952e1e8c54c4e1186de0e2a3f3ce110fcd38962278e239bde1fb2710c0bb001a048a70fc7610f1138762fc865c9c3717141df4e198b8606a270bc0eb0245385607281229c2723740b488c290a32144708c8b110e5383e08080fb001d383629384ae9c17091c4774e0993361e9c4d04e078b820f0a702c1671171380e0b5816d116d38062e283c2835717140d54dff8a4211cc2194dfd891a12d26f3cde711d937ee4588850911f22744474df98a4637de1a68df58ebe1dda41fc8a5107d37ce2e281a890c722c44314df18fa621d26f7c7c110ad37b643a8809915220223dfc7bf10c937ae4768de992d6379e0b388d09bcb210443887f89bc70d0c6e84de1903a22843ef47858ec21e126efc83f114a22126eec137027602ea6edc5f90c7117ce0d882248be317c42b585f29bb315cc2ba865c9baf15ac2b6865c9bab16ec39148978f82225a6e9c2dd063e08b23e2c4df0faa114c3e288589ba306c40f74dcf8ffa228c41e4dcd8ebe0d4431a87789b97001405d4db986b236e26e4c0a71b8f1f043e880da8fbb20cc3e9c8a90fb91f0e3e187d2903722a440d4dc5890e12826e1c487098137062de805b077d36fe12d8dbd83620d241944dbb825e14740a14db984b20ada43fc5990759198e45187fc8cc319842b88662817f02fc00480c0902f1f1440b47b58f6a21fc2b448139132204a407c8b1101d36de24684b0914f22a44534db5906236ce45887e6916b22d43f7c87b0fdd22be45888ae9b6304bc04281451b5f036c6d6c7dd11521f3a6d5c3fb08611186230845915fd) (q (ReplayFast.packedGroup 6 0x3dbe1f080688d0716a4341443b804e019a21ac43509de10ea772c5b10092198c7724efd8afe3bf47374155843e0552764cec91cdd3db6442883f08ba39ca7b5c6c70aed3da61b6838a9ecf202c3eb4f658e6a173a7b1c1b90aed03c6078800e9ec31b7436d83ae895712ac1d740738c0201cc0dd4db98b7636e27afc6dd09593d262d9858b0d0e17aa672cf4919c93d760b78e0b029d3d2669d84411e913d6e0f1869a9e9334ec69b80511e913d662058e729eaf1a3c4514f558b1a16d43a085ea9ea714842af4f5186f20ca27a7c55502e13d360f1868b04a13d2e29187709e1701147854f4988860f0c2de8d3e9cfb147c25746839d6a1a0c73e4f478afa1cf42ea4e6f803639ba7a2c73f0ac134e62d485b11a713d0e2da87450bdd176612e80f08baf13d42af45618bb215842eb4f41895621fa79fc051077922a639c88a89e5b15440b24f198a92157a78bc3fd00f9374e1ba8dd29d9b1a1c2f64ec99bbe39fa73ece7d1cfd38d673f857f003e38d275ac0411d993a4e2d481989cff15fc2e94e6f881a39ca735c7530d521d42710c57d0e7a1762709c595075536e66ec87209047164c4114db18b863a4a458c5bb1e2d22a62d48eb48f970f443e548a1867636c244cc02b1e5922062d48f1890f716a473f47fd807a1ff243cc0531c4119be0258066822b19bc08a487180923b22437c75f1cdd1dde3bb8e5890db116473548699c06384a0a1c12f0285054e098815282b304c40ac476d8eae1db20a2c12f0289051e0978146827f04bc09f4141825e050241dc2e11b71056e098815a82af04c40ab477f8eb21dfa3f2c83b0fc91f5641d87d490cf21ec43c484f90f6213a000c8710001211e4388846909b226442647d191321f4240ec8a1103920a645488288f7722a43dd484b9152212a415c8b11055038e45880e2903f22c440f4569910215a2274c86f09d120b643684e89057219c274482990d213a2185c82d06151f5e415830a8f7720a418540e38fae038a000c7bb00013cf62de83ba9e7701347784ecf80923b3a247c763091d1e262a487889c0f1d7c7034f398a86398a060c05901812f362dc8bcc81e304e407846b58ec61ad23c1c7610f051e1e3b08786829f04d40a746038eca180a3bac75f0ee91dce3af87728ee31d7c3b84165826e05923bcc75f0ef10b4602c82d09df7170477d4e6586f23992052c761014906ae02e81aa9b9b14b46e64f3788520eaa79ac31f06320b52799c48d099d3866354872a83e70b1444a419b8b5238640cd41ed83da0c440f94f3180a2019a797c05100d13cb60a481071e57003404d4f2980a23c9e2de83be851b16541464f2584aa36f412b4dbf86ea36fa3f1c7e3061621ec4164f2382ba02e2790c2b906513c7e02680669cff215c0fc8e7e9e3b012c0338f1b800a02f278cc1f90ce63a0278bc6a91d7a19643954f15809e019a432c4e910ca130270cce7d0ba90b461688e189b97372c0334f138b860692788c6710ba13c3e43a885d915221723eec01900c912a63ee838481db03b424b42bf89520afa786c5c507813c2e2d48ee690d7016c1de486590ca22844354f09858237ca766c5a91d993c1e02b83c29e0b15fc2d186730ba53c0e1e888f89e031cfc5214eff8bf6141a0edc1db0651380602e8e009dfb377c75244c98af619e42e944c38992130a77dc05b099a0f02743c5270961229634785ec911b229444647fd855e1ff47434115838a160c20981149df30574092482f805201a2413c8b1104e0c2a402c5b707751c062ba865e8b0b161424e8398896f1c044178804896712cc27684b69def1c4c26a4ef58ada197a779c02500cd3bc601180669dcf0ab40cd428d805e3b9a140c28d05020ca2777c77d03f2288208ac5f50c25038607081149ddb05240b74eeb82ba02ea764c2b31d6e3b3c76488469dd3057474547c98f920192773c42f0755130e26185069dcb06640fa80bc9dc701dc0dd489f8e0615da167c6ad06510b2616482cf065120be417889e904718dc31d876f10453b8603880bc9dbf00f4743c5af1d0d3b762fc863a9db700641cc4ed98bf2197a76bc6870b66197a76ac7d30fd13b4e0dc83289da316bc159819a9d9f16c40cd4ecd83ee0662765c3c500d9222e44588049d9321c44014ec789ee10c2762c019072d3b0e2dd872b1d8315d433244d783f2066226ac4d509ea135a70dc05d1c353afe24684d29d7b1aa42cc85769d7700ac0a48e8e911720bc44585d09d730e240b74eb78b5a12ec1da47cb9d4a00fc444806505b721c43e542d985b20c5c16d4eb5855e066c73e85d69d67001c00181229d63000c09248958d521d0c39347d9912a1f62757c057077d0a8e385870d024d0a7e151830f053d37ce02e8df294c329843d5879f14dd2986530879314c53ab627884eb06f21e1a095c02300ce002404f41278256002c0934eab8e1a128a4e6c02d03191bc605780b113991bae07281068c831bc42b786ea8c7b19042b6863c8f130c5418687889d5311cc290843a915722ac405c89910152b4635d86bd15a13a9e232845d12f53a962d385d4894b06bc10242bf894a141a15dc2bf05760ca2751c0e502493a8639f8d029b3b36746cc86691b353a7e2fc863e9d3b01c404f4e9b8d620992394c6a90dd91c9639285730e51106e1b7841a9d33147c29083ae904322844104e978df2) (ReplayFast.packedGroup 6 0x169c61981350ce62c8485c8e8d01420044017802d037a2e942c090549643169c01f807f025a04dc00c8f050afe2214441883f108a0e5c1da8403089211147468fa700063a2c5904ba7986604d460a8c090856423484e80a1002200b45f981bd174e3c1472584a6a1773a3485cc42b085e2fda051c0110032005c5e48ba3085e079c05150b78006377285acd5509f60c6c3c350b3880642c62bf8396a0cf0f6c83350af97b60f5c5e450ab87b642aa856c5f90b7a1a2432f50ab884e3922852c02d214942a601a90a0a14f1a2c2df82111db142962cb81e7032142362158e8c96ef2f4c8468b76a14716ec32f50a183be407a75cc137026a3ae27bbc5911eed427e01087fb9f3a1fec421509d805e10a4746509b86460c4c09a813b013a028401681eaa13304e409d805d001d01be0378193052212c284bc54502b142562bd85d2a1272f4c61384d71769424627d831b1c3d423e5e9843f179d423622184411829053602e814ca1170e144058836a11304d409b816ea10f04d409b81709d9b16cc7664e2d96be38b45eb80d1167d42162c78fbf8d1a3efa716cbd7169a012c7168b5e97532fec61783c918192d361898323169a421401381e917ae2ea447781c116bd2ea60138ba8a10b019c5a64ed78bf23b5a841c44116f14166191831b20b142066ee8e4ca0ff1b1c35a507d97f60f5460e507b8d8e1dd282cc22520b141e611481a6967330341e58bfa966b0f147938b3507ae2fea59acb3907922cd283bc0cb17052cf659e83d707b22fda59ecb3d07a62cd2716c0c71711030e191831b027604dc0618e2d1d5d3b762ca8edca0eb37745b850738aea18fa5a6cb3f1bba2f5c06580d116991bae01986ea9dbb109c76e5071807e0ed2837c5f91139419e2ca9066a0db134c1e1506b881a23ea834c57f0b022f2401a8ba29353021c4d45067884e0eaa832c6d50ee9418e2b8863ea0c31a4c2f6505b935a021c5404bb196fa416c5d8505f8f462a1a82ec13b026e416e10f80c291232244420839681c300ec0704bbfa0b607ec0fb8bbea0b7141427d84f30a022dcc0fc8e4ca0b304ec09b80c2a0af377411150559f0a129a829c1390276003a437c529069a21ba828c10305e9063e149818ea09f022c0a246198c3218942bb4fdd88b2143404581451fba410a826c5950b2612b2825c54f0e26047c269483586a614c48068df50d8e4102410c821106941263b290478bfe141a822c117023a003a821c50d0831410631186170aed40fe36786e10aed2b5629a853915a940f62b9856b0dd921f62888d7c8fab1f5443e503b8b323d041d68d8f812a053a0e9c4fd09ee134a0e6c1d3060207326bec33b010a051263bcd7d18ee0f2c6c74edd8d123b7281ac52b0daa40361a987749f733ee428344e58a62403224fc32f046240d2202c4e5080a127a81cc37d206f1c2c115c54d0f0d089e1158319044d40d60d781cea067195c81750318a9240be1be8e1ea05b192c102502b909a1fb2814c5231be9409e35f827aa04b0d1c6fa502389da134a0adc54506d61bfc0ad50218a9a390a80fc5970321205e102881708a540763578496916b1ac47e9415b82261dfc45a815aa037405410250198b2e063a80bc70d0f0d40563f78814a027203c1025011835e08d40e7500f8c2214643b6500d86a637d2805c6571d5510661fc8418a0131b5c3ba45698a921e2a000c0010ad1401e313861b0aed401629183510a920de46fa87871c3e187c7fb4ff986a23fe2801c3b1099d400627b84369fff16541d64ffd86a2148c3ba4ffb90421faa7fcc5231fd906962df81a49fef16ec6aa48618fca21827fac1e90b2e064a7f9c48d09a13fc61fc84529fdf01540074fed8c5637d27f5ce2308a53fa62e083ba9c4b150c08983b31c4a056a7f3c48d09593f9627184189fc70964413426f84de07427f0c0f7028d3f7e7ee814690b3375c7df4817902e21627eec84d0fc13f6e42684189c2700cc709418d806206327ecc2f10be139a604480ad046605647348fd78fa21fb2174c58704e60ba26c5c58d0b1e362a7eac5b103313f4e07382649fa33edc19447d7840a204c3eb4fcf86fe15443c34fcd8a921e1a7e5c0571e4d3f266f7882c82ab01540aa4fc7932e26743c7899e8e0315cc3804fc58b36063a7e1c59d006a06427e0c02d03213efe2d985ec9f5f16747d74fa380623e8a356c6ad04c93ef601783a89f77167401a83ae9f7301d46934fb78c0206ea7a2c6671e893ed62ba856d0dd93ece072829102193ec601882971f213ebe01a83ac9f5b0e240bc4fab83fe3a4a79bc3db1e6d3e9e2bf8fa69dd7014c7754fa98b1e0f8c79b4f4180663d0279bc02f1e6d3e9e1cc83971f4b144c2d5c4870832213441644d78b56135a7d1c5911f430a440c9458784e6161a7cfc05b1c793e762c483968b0f161c0c2482587f6180a174c82505d13e6e48189070f1e2422791c0531e453e6634c825683ab07541944f978aaa05e278dcf1b00d13e5601381909f27007c13881849dcf01147734f918b36064a7c7c04f08753e3627584d29f1715ac1df4f89869237427c3c59103213e163f98f83910a174a7c0c0271e3d0bae41282ea9eff009c0344f7d8b7216440d481a7032636fc0c84f7b8b3a064a7bcc31903dd3dde34c85ec80d700a41f2806a9eeb07740c84f73809610ea7b8c00d0219))) (q (q (ReplayFast.packedGroup 6 0x1fe614487f8895716642554bf3868e40a25f0c53120192f6e02e8f0c97af146c82744a98a3612a4827428d9c920a340f44bd38202053a5e7c7070e2218625e4c54906f21e1a5dfc52108ee157a5dac32f047a0e125d8c3a70a5e40ea5d4c5171af92ce628d8b38974f040c5d2c6dd09612e8e32b80a497272d845af850696232c440ab40dd82b23f5c06e4b89848222825c1c6d70ee52df6112822900e23fba5bcc51d02892dde1fb8b2496e70dcc4ad4b7188da036a5a6c6351c0d2cf62aa81769673021c0a24b3586fa195c3c24b258a861e1c3c183570c863fac0ac489f8e12227a590c37f0aa202943c38653113d210e1bf8f2c885b0d6411881af070a0c2c153c2a70401108e211842d0a0d21062c9906e82c305841be80be8c9b17d4326482d8eb61d743da4303860a0c0c41647fb802e16043e547f981ce1ab23e4c03d1d2512ae01984aa8b4b013472a45058bf2129e2de865c888b169439885d48333000c1df41958ce239fa051c65d0e163fa201cc58b0b6e418201bc039167e028c5a681371d16028c5a688411866111401b83c51d1a10bc0cc813b026a026c0de8403211a1fe425387c8814700dc1e28841186613ec2808051009601342688e2d032a3a34222842f0ff6339201bce2d108230cc09a84fb0a0204ec846809b088a0a340de80a320a600dc028804f009601342688ce50ff62ea42d9850516ed1fee09d8135013606f47468403094e1fea051cc3310820a3442180a300d1129e2c4909e814721047468c33027604d404d8621037a1114051908d006e0144027804b1752129c2828198908730cc42080a31d1a04ec09a809b0c6617b2420c00300462d323fdcbf321062fda0cccba3179200840cc45058a0a30cc09a813b0136079c3fd45058a0a13ec2798501184e30542208e4c8ff71f243fc812d0fe2198c26b9093019e2dca3fccbf7019e2de23e4cd3b019e2dc2096c0210b12060a051c1350276026c316809c807338b401c83c518660a3483e8c33025a423201cc12d00721fe4716403980722f5c05180d71811129e191831b1ce9028e096813b0272003c5eb80570ff500e67168c33025a00e400b8019094e028c5d244a7986604b4222c1350276129a01cc12d186638b484680391c5a2f5c22287fb026e1f1e02a8e8a888b0c8c18d8137044a02fc3fd40399c5a2f5c61980390b1617e434384450c6e18e421581e70f8e30cc21585b30d0e17e432f81f50f92087c3fdc0d720ed1f26619842b080600fc06b8bb521723f546e78f9c8f8f035c69d4445986638b409681350276027431a809a833330cc09a813b013a026c20181bd03ce2e8c2c487fa832b4234716412d97ae000c01c8323063606542dc819920f2000c0968b4c833300e40ca85b900062d34619858b0bf21a1c3e44195832a000c5a68c330072162c590800320b2032c5b94195888a000c5a6802f007230cc0ca803d167221044219059177e2c943e3866309ae06642d88c14964b004403248438d26000c5a6858b0bf2210a420c003169a00bc2228c330072162c030884107da3b32590c5f90d0e210e2d987c98f9217e418984f3216a1972420c195000641640658b7d170610fc5c947c98c6e025c31c44458072000c71f80d71839030e2c48f92807301846198e2d00720f1414690af088a0f441eb8b3d17e61fe40018b350186210a224c02d001d00e601c84459c5a2f6c09b84450006032c7458b8c888b30cc06b908d1841028e2178e8c8073028c01c8e2d088a11243e488410892426482e802f16411f2671680390146111422487c9213200bc59247c99c5a00e40518445089230cc09c813b164a394c3e48d3b184e2f4c5da85810f792c966ee8b219792210e0658b788f93165479b4449986642e40018e8c888b028c01c8e2d186611140018057211a1f22222c449014600e42228841908621046ee9076908330cc191831b1081210e619832306362f4c420d05721591116224857f088a2f5a3fcd08d186511166ee80cb16e611143dec03d1101112601c844900ba41743de47c9a0ee2f4a3decb8901962f5a224c05d06460c6c6ee82290299111628284fb09e61404840412d826e3a2a051c0a30006035c0668e288147028c716812d186604d409d80d701361ef46f287f8825b3a3471640a39c5a30cc06b80a2807338b4222812d0072004400c80d7217630ca01ccc33026a04ec01c80d7013a423404d87c9037a079c42184491a751f2620190b12171129e0f3809a807330cc00184a71082100c01c883f2162035c85c44a7805a000c0de80390fe6129c065907480731f2409d8137007e00f401c8bb0908304d4050412d825a2f3a3fcc403085610bc5e98e7317911ef661981bd03ce129c5d140a3826a04ec051412d807e30cc09a813b014630cc09a813b025a0274846809b080610bc5e981bd03ce2f247398ba3108611263de84a6825b169c592807f025a04d4017802d20d22f245d18449014206f425387f10ff2211442083b5072e0fe429e845d1f4d11260178bc90b4e30cc2158bd31eda119473f44459c5a30cc5908bcf17c200fc2248011088911265f0908d211d11162d38b2500fe30cc0968135005e00b45e48ba3087e2f4c21580a1037a129c3f887f9108a21041da8449088a3e9a590cc330a0a13ec27985010196035c5d38b211c9a309c85b908c9643) (ReplayFast.packedGroup 6 0xac14c46c39daa30822b1c6c50ac61b0a0e5c32f03953e9e32c8fa6a2bf0cbc0e7515d869a44f43bc515b99fe331c0628c74a0d339b48345159853a00c414d4fc182923f028abc0090006027a8aac0851fa9425e2a2836b02ad38361a686e30a521de21d1c36b212d04161d181051c19454e0db808f1e2d45462c8858d053d453e2ba85710e4d45361cd8e0ca2930d2c0d581031f811f1e11487c7044941a614c8b15032118e62cb86389cd3096c36d86cb1cd13b4e3b28ed29fab02bc2328dc71ca13ede1a08e109ca30d8c8064cb18ec641a2632c229044616fc0d44adb869a402256bcfd515ae2b6a56ec5271ca101de03b8fb695b32b6456e4c5d98ca317406280cd196140ee298914909c92c5e2968e070c3a3fda589d03b00d103fe297834b01fd2b7658b8b1315b52b6656c8adca2973bcc778814ea2831b7429591409f832c547e08298a29302942fc8ff6a05740ac7ba501786f2405a58ac2990b360a7256ecb1515b9451e1b480b10c96150422e83f9102d2b663c98ad891570cf40e788ab0ed93b3612d8ecca27f44fc8304533835e14ca8a2c0ad0a65450e14d832902f606b40e550f9815a43e28a0c1031b6d43e687c9060a27f1fbc185513d8536165c8564ce399de071c671501b8c86406a89dc1af015a192c809513987160dc40b85137a18a073a85ed0bd0fc144d62a78164a2671c3416b51318bce1d4a816c369016240b2897c52708613c4e2a7811f02c914ce3249012840b0d9c6d9880f02b208142998f1289831be4243811309811ede3db8064854f1fa43f687bb10260a9a882c7e5220944b61b9838aa257194c3c242a98552209a894c4ff09e212ba893c7db06d236cc830512588ba448e05880daa2431be488fc487162314fc588511d911e221a88dc04b009e088a7fbcfcf1fee029214bc349052e321e0f3814e83b71d7c1a4853117c2139414a828303b6053a13fc34904fe321a88cc36f048e0e2a88bc6d717c205c288ac3490dc218c43b951138c561a720a0c0870281444619f8b389b770cfc6dd510f89261c14365825ea21b1534817510b8bf23f72638c3c918e1442612d82d2a077013481d5107811a024c0075105915a1db2643c1d90651317662e8c8701a633aa632cc5d18aa03246324e758a5639d2881c3290a0601f2880ceb31e3d2b663c68ad8a1ff096c38682d49e27190c70f41a5834a3c4c3c250fd8452088c2df804f035143c66598c67018a33b284ac37d21293eae3868fce9b7b0dec6de4e3f8c4e38fa0d5c52b1f55068e78981ab0346016426a50ef84b6432c6df876321dd438607990f09fab3f5487050fb8e3a1e2a87cc647203543de0d8834d0c5609243bc829303d539360d78e4ca1eb0d3486e50f38c562e0a878c07f027d2c363cc879d161943be12d8dbf06ea1d947344b138f322c4a84ac65b0cb24252876c6d717c143ae232900d015e371a874c84b1ee9439e31584e4a1cb3b5459c50e3810e36ba870cb130f5e2c3a86fc46501b543763148e06a1b718b40f550d986622ce286bc35d2019435636d8752a1a713b427e8438a1a309240d8837d0cae2cd483b85c30be540062759000a19f0c5c14c50cd8eca06d419450cb8692062436d829a840304c46d9880f0402209a830c54520c1424e04c90929b8f371c3f6480d81b61f0c40650af88be0ecc227425d827209746de4d8f816e42ba56bcad70f422b6207fc0ff1b1d432605683671e19431e24f90c590161f82861c4750c5a1a6a7dcc1871d1d2c86052864f1641052e0a580991f71069e02c81a6a183423c3f450bf8dce0a7285ec84d1ee93e4e28c86111f2542ee24e8e34a17317e40f54ef58ad63bd285bc39d205142d618f8311053542be05a800e84bf097c35a50ad85360a740188190a13f097c3658d24a13b097400750998db61d2a84acdbd04be15da809cf3906ce406a427d0130fb50ac611981af067a146430880891e5a20344278f74840308041588152a12714bc0a7508f8fa639ca846d0a50541420e32b86a29f3b1c6c7ce5081a052000c01483c307e541f60528174a0ef089483b8228a0f33d8c1944f87805a3e1a83bc055035141d62f386a2a0d3097c1945061815a056282ec11302a541662b7856b0e4d3f761a48fdca0af0ca40da8576a0ab3c7c16e4db59b6a0e120eac34904fe0752827c02f075d410e0068128a077012c421502987ea0fac02883c2a01f0e6c218500d815e150c0ac4fef9f9e428c0524fdd83d63f5e13f83289fab1e943d48b0c9f57040c0a74fa78cb615da7cec7170aed3e4e0448f7588ba1062796c6111c993c3629f81589dfb0d3c04c81ee9df319644124ecd86ee0ca2764c1b50c052c563d28b149d6f00b47ba4e9382263a3629f81569ceb0d240818099029d39ce28e8d7c9cd315dc72981a105a939560f681f103620952729c7070e2215da726c089039d392e102880f106138fe1a48249031206c40f546518ca219542bb4e2586c63892714c3671cd137962d49094880b137c2024ddd86763f726e7c3cd1df9370e1e98ec88d070f4c3414bb18b322ec25d3c52b174d362e29a8dc2888b15f42224ce588b2410a613c0531df104ce01e8faa81c704cc0714c2186762f5a5c1c34d17052de619f8b78983b00847ce4c1580923f520c7c59b031d30262c58d8a8b0b007c2c24bf7867a403a023c0471d6d)) (q (ReplayFast.packedGroup 6 0x17842f2856d0e8a1d042da920901860aac481878f0546284c52382410e1a289c0b5816d139e45544d542a39206481c7cd88ef0e1a1c2c30688f51fd223fc0b583b311a60a8c0898d2285570aac9038f9a85570d0c1b98e590716091c32f40c3a412030c154c7a71201030e3a085e50bc2162c2c7920908ce297c9088a530e82162c2c792090bc21d142f2859108ce2904907839108060e042bc86f30e5a1e44534870d0e1628a452d80c30d7e1da469e8d6f05d60612061c4870a6a143c3ab858b0b2215e46d28c391a8235cc3b580c30fea223c15584a110b620ac15485f7037e184a155c0f304e2454451242a990c6362c15582a88187121c0618185025a128412c81bf10b6218c41382ab1b15484629384ad09fa1204897446791f2119c47d520f9b0e1da46c1446788ce240a906cc7d0ed231fa233c60b08ce11f46cd520b9be21562904c7410b16481c4834ec78a423b1c2af5207868e1dca902c525029d36de28f8db69dff413431b87651dfd3b566dd8ed502ad480e31490c4a31743147e7861d231548061a390dca3ff0df43c251fd8c3a20928e3c0b31fd5444e19b8142990f04d413f84f1190d43fe17790fe898314fc260505d849a444a0a0c51b02812c363cf8b0c9df30d448e34d9f86c641726a1c1b91df10c8e19180370c0a0c4c0f74d07802e34ea216c815085912a619d84a899d331b41e98c7a83ff367c6c383d518fd07ee0fd8ce91a0e07e467641fb83f607fc6a151fb867605128fcc599075d171e02c85c698af317406580c7019e315a628c0d701aa31428fbc0090006026a8fac5c50aed43c68788c61a3ea31840688c8ca09f10bc82742d185a2133a8f4c50d0a162922643c3490522321a8f3d1e718da47a463d51f5818e032c62c48a9869a1de204fc03d115100360068007013d3ee61a481eb1f7207ba8f9c5310ef147c6287850d149d06ae1a581aaa3df0f5c6bd4ecd826e3b328f6c511114147ae1988144a3cf479c6c083cb1b2547a61e48c72a3cf0f441eb8d78958b14342858ac4954714342858aa2a3cb165c31f51e38b1a164414d51e18b1e0eb24dec5110a1a142c4de51df869a40fc3bc50738ade41ca8eec73d0f95268e04389a29f2b165c7ca50638ad6418a8edc50f0a2214344e040b9800a000c05c50578692415a8eccd8d1b320f4463a51d78b2a0e9a827c595209d466e1bc8717233544260288f7e9faf1f9c0ab4f51811202144d2428b85163f5a6b1c76104b63d4202ac8f5120a0b9447b405380a601548844d33a3aa28641198a1083f707ec0fb8d5083ff07fc6b148ab8c2222aa0e3ccb3038e34ca57cc50f0a1a142c57c50bf962a42fa8eac237047a242a821c0092085473e76a8e9282a70d9c0988152a2c31b248b050c58a5243125ebc08b0c1e2f5a8dcc137239e05928b2c5930c750ad62948e5d0ee907f635e916482a736cc40f882702a607f415a48b38c8e1514098825906ca1d6411a87bb035e22cc3f488110efe46e410151d384b21eea15cc3290572088a8e8c5311aa93a862c58dda8dd3166c3744cf59d4233d28e7c2cb0651342e338866b1a153f4600682611fa140ee1a9903aa38b02f474d42cb85964712410c3591041372e0258dca9ecf00147b351cd800a000c05d51cb801a002c05c51c98e521e1a8e3c6310da61dca8e2c0eb1d3546c612c82b786c60ada808c541016246c27f0c3370a2e3f82135c5930ddd051e097901104d6051a849c34f21252f4e295834f01262f4a70bc0591c2d41861b49060a387388c8c850199f8a40643b94ef39de60094005810ca3830d1c8c9c36d232546fe12c9164a37b0d1c832483b822220ea8ddc03103d146e61598156a36f1c143879006a36b170473c47bb835e0cd43dd51b38c5a3bf28d8c64b232146be19c876c9ee300147b845538aa6141a872d0e5201941ee1a8907aa35b0b846da51ab86a20ca28d4cdad224920861708820a34f165c31b5165866e45948b451a59daa43228d1c07908013fde7fb8df4a3431ab405ec00d001602f2813c70b1d7d3fde30f8ff69fc70d847f14de1866e45a46f09026a33f1acc24a8264a33b18ac3628772a337098c16a4e198ea238643a94b7184762dc287cc23b21f146663e99168969b0d445a6511da23a184a8cbc1ef036a19928cac37105f20e2a8c9c2f1071541962949064a3230fe422e8452a2cb03dc8b2518f8c521dc28c2c2e12309462e44f80f58a5a462a071c0f501c546361a38774a31718bc87dc6d30ee13dae1bc90fa9c0f14b470387750c3a18bc7b550f986ce43e28c0c5b70aed431636a87709ecf000c05e4f1386ee3c4a135c27104d63d9c0e45011866a46025ebd011218a2f5a8c4c6430d39461e10b8252a30b0d645da5183865201de10d8076a3031f6c3f0882710160c261848269039145fe0d78204a2eb07a42cb9174a2fb067c111517b83d600b48bcc59103253cd6364848e840f081c79a51779b8e40328bac027032545ce3028434a2e3453427e8e669043208441d502781ee409a8b7c6d90d923e9a8b6c58d0ddd20864108384a2d71b643a95169866e145c07b81429d270d8c74951678ad61ba27fdc0351ef509e63ef881d04f10ade089853f056e3fec0ab4e11849638428b2cde104f5458e003800b00cd458636c8576a20b147419f910516f11b160f781eb053300b47c8402b805a) (ReplayFast.packedGroup 6 0x26b41d883c50eca140c19384f909e215e42bd85cb0c7246d42e88bfd063a0c847fd8faf09320a4c36e82d517d230f41578a2a935b226c1eb83c5135744245a0489b986222462c8880290af1d943b085bd10ae1606348865c807700ec2c0488f96d63ba45cb488b80323d6231cc7650ec647d20f3c7650ebe18e431b81e708062ca400d90b090c70f242c2485b8ec61d7c42d460d98321cc460d44d797aa3ad426b8c2918163f2c5c344998af615f46248c2b215630621ccc57f0ec61d7c149859b0dde1ba424c872d0732377c306485b85261ba242bc765064a0c743b085bd1f96088c332482f8b3a2f744178b631e6e035c611482f81a22f72416ce33184d200e3b2876323011ff620187f7805a077474e45a98d2e16a23fac7650a060c9c27c84f1180e46d45fa47f18af61f2a009c013002a2d423eec413072d1dae39b87fc8ba32edc5d78bb321562ef22d4c7650ebe077c31c458187ae1f72264c57b0cd21742253cc3107a22d02225cb41181e0f2c5fe44478e7e1cd45f8421f8eca1d842de866483871ce45f441838eca1d8c2ce8576825b1d943b0812d175a2f9c2d48f051cfe2fbc33384a6825b1d942818763064e13e4278812d236a15dc2d085bd0306300c603873910ad060e2bf8f050baa1ce46264181988e3c14600412d8b2e166c09685a9177a2f0c33c8e20825b13247a38c4880d7169c2d48bb280873ebc2398fba803b11dc34680a10fe200743fa8c5a804301242c3401d8fe21dac23b80a10d1211e43338f2900420074025882f008604b46628cad197e169c2bf85d300d6220a096c57b0142010c65485a90ba6220c660806b80963b9400280688087012c417812c803b008423c8f2908ee02843f887f70d1a1a24333801d191a04b401483ab0b32010c2bc8cd9198a32b439d85a711163ad2021cf29025a00a41d585991c9215ec0358c9b1a723ad40218ca4825b33041e48cba80d715ec79481c30302329c2d48eb50ffe1fcc096806b197106062d383c9197601ae01483ab0b3232a46678eb500871cec445401d88ee028423c84570cce010c2c0806b0b5201042e98c91110a070c3f9801c80d716046568ca70386169c7c2801c808711dc23c8667008632b46488ca3008239242bf8cbe8087199c2bd8043194e3224020c04100d5010e646857b0cce010c654806b83ee161a010c4791e5211dc05087f10fee1a24333821f100601ac42d8c9f0b4e028422b85810ba62214441883f0fe62114416801d03862d946488043076a111c225818100420e647d28c1c8303013c4178cbe803b2a044d68181030604b41fc851b066e00747ef841490b7200c6628c9d0386284a035c04f19820f240358cba90a7070c64f4803809e3dfa3fbc69118aa1fd623c806c843f013c10f8f1a8fe311dc050869119661fc423b80a10d1a1a2423c84570c86199c3fb88531006028406585a7007e3334654857b1bca161c4418233108a1fd408a480388f211dc344868d01421fdc429803f0fe2334c6558a130466070c60a8ca11006392416d87dd1979214e1e88cca8fef11dc050868d08f21fdc66085bd1e4e0eec00480031a4e332c1eb854719762d845af83a907560afc2cc8db68fef1fc423b80a10d1a1a2423c866701961fdc6628fcb19211fde03087f71f9631823fbc0cb194e330c644803d0af6161c0fa8233046e02fc0b58a7c8fe311dc050869108f2386c3f88caf0196055464447f188ee1a440508cb308f211dc34886890d1a028433387f107a2169c03084570c86032c3fb857b0ba6220c42290710fea08f41198c6108f2087c05f816b15351fde0aa8c908feb14f42e98883150226b441683f90a36464409788530fa6212c4148141082a121c71a47f1996a05540658c8e8ed711dc0508c588d830bcc70846158afe0f247524285850a3f4a306c5a90ba916c614889cc8b0f16a4740415386ba0cb412c838502a620c22b3c62d0d4114ce05985328acb1d8484a45638b6a17b2237c34d0a464022174c3730f0d0ab600c858307310a66149829884e707747e141ff83ba3e1a08ac5b11d09030e209801b11220452051c5e500da005e3b5860d0b1e162c2f085910bca15b43a287410b6a26ac0618c6d1a6a360c6c3866b0cfa005c6c28d530b0e028c3f88d790cc6197c0fa8211182a3512061c5b50e8a15b42f285e10b16163c306876b135616442bc87410e5a0ab406181ff0cf631d469d8d070ed209cc1e585871b1a1fc43fb8efb0cc6226c69486c10aca0ba477382a51be63532156cd3d18fa369400b83cb1b2a3bec69682e9054a0ab46f98d4e818716d43a2856d0bca17842c5858f0c1a1dac4d580c30b2215e43a0872d08de483463f8c6304e6008433e81850ac6319a237c5b50e8a15b42f285e10b16163c306876b1356030c2c885790e821cb41e5801908de34dc6cb885b0cfa09cc2c38d570ac71fd43fb888f1136158c360838f0ace218c30a446f80321cb477d80a308de19ac6978da905d20a941568df31aa126ae6b78d6918d219ac1e58d71014635aa431c1bd1f31216e6ca87691b2d1dae06185e5145a1dac306858b0bca1d0452287710a461ecc51f476b8c1a030c2f287a912b518362f089028bef03cc259446f9a7a19ac69f446789fa13bc25643918a3e175c25642eb88de11ac57542ab92f6246c04588ca8547149c25640c38b16)))) (q (q (ReplayFast.packedGroup 6 0x12401d83b108962f5433c83eb148115f61c58722876b199c02486050212007c01d86130762112c3528eb70386308c20583eb1471070e2c185a70ba6221441f8f59033a2d72024c03b183e00ec30981c30b36012439683b50eca1d8c3af8c35186218dc2ed8576876b140c27c84f109fe373c1c9cc35214a2e4a0e1c10901e644a401d83b10896070c2e483eb1476127461d41c3821203cc894803b0c260ec4225906b0726127451d83eb03861d943b1875f214a165c5b185770bba18da084c4f109fe2e7c7d884ad02110e562d386771cfd0e4e62490a516d50e0e3b48a4e82130424152412b83ba04aa152c03b183d067600d87dc82132e7c01d86130eca1d7c0ce840b081a04242c881c3214a18dc343843f16d1070e2c887650ec615dc2d9843f188d0426206840b1f62112c0e1810914760e4c1ca806d054a2d5c5b58b630e7a3db430a42a59f6242945f68c3f189247745a24109806200ec1d883ef054a458c08442a5881a00c4033804b029211045a741c39f6200ec1d8844b0ebe126414885971892191c0e183ee833b00ec309875f149e1d84528844b14720ec43b2876307d616442bb85df0f1a29320cdc5bb0aed01262cd86e6808f0a4c89486ee80770ed42258047033a0e0c37b8bfd17d21cf461e8b270afa169c35b83b10ec61d5427c876109fe3d1c4428883111220fc331884505b6218c01d8b9f168201245dc87531b6101260248f0b033604545d082a509721692391ca610e650e0e1c186f7876a30c22d6ca51149a1e345274383870615fc5fe4383833a16b4442883f070500ee2d380191db600ec8388397090e14f41fc851310c91a0633187650ec61d8452385770b8616ec5d78c030c9630521c1c44b062a0c743af876117fa2fa461d859b1f622e7c00f83970baa2f641c58681070628c43978a368bab140c27c84f109fe16a437b45ad8b4e112c3af87610ba617543d0879514dd129e3b187610b860b0c391419d808e0ed41d8844b0ec613e4278876109fe30c45fe8c3d0b4e211c2568c3b094e16b40ce8b9f093215ac3908e910e4506761d8876309fe1d8427c8db1177201242c2849d107a198c4228115097236e43928c37054a06743258649161116b62538847187613fc27884ad17fa30c42bf844b0e5a16b45cf8585107e22142e786750d0230d42d48bd88b5b30c4225875f0932165c61a86750ed22bc40e183f0894f211c61d8bfd1862112c25385ad0ed62e7a423c74310b51dae22584f10ebe13fc7d88291095a30ec323ca4514761afc51145ad8cce42ea253c66717fa30c42bf844b09e213fc1f88d4b095a30ec0e18b9f0b0a20fc442873b0b9d070e013829122c60432023c3b50762129c33381c3008e30c432383f0808f129c33385ad076a112c6188bfd0afe1dac5d08047108e22247b2476b97fa129c33383b51862070c22584f907621bcc27f84cf0b5a1d8473f8a47147a220c37f86631d9e289c1608bb88def30d475b876a8387129c33385ad076a0ec422586f71862070c2bf85cf110621140238ba1135630c40e186f30ea2290a4d5cf8107e11cce3998a36911b291c23c8a628e6728bc398c79114691bde253844b062a0c743af8be70dee1df4601869107162f2c1c1872f945a28d423c8791145d1bde3b089088c8f009c5fe857f0b5a112c27884ff1a9612b461d87310b9e2214441883f108a218c0238b9f1f662e82157cbbb0de60c741908beb05aa0abc51444a78ebe1d847cd449980623e821f4c7350e5e310a1dac64707d216441d8844b0eca1d8c27c831d09e21d8419084ff09321bcc26784a70dce12b45fe8c3b076a2e7c7d18be90e6629b452e86ff0aee28ac2dc82d4876b16b401f8761093a161441e8845076a296437b8a54893316443b28763093230f2373c7630ebe3ec489486e6894f16443b28763094d1dae2098b928c8f223432386990ed611f2323c5911f7e112c192831d0ec226ac5e68225148e29043238a1a9357164422587650ec61d7c3b08a47148a15dc3c685db148522362c88fbf186d0fa65a083e900d9129e2ef8576893316d42bb444b878a126476584a71c92112a417c7630eca15da3b5c6130a0613c42d481ff0871129e1e28ecb0932129c7d7844a8c27140c2788433214a10c2253cecb0932112c3b584a71f463ec47658499078a060c2da882f0852184c3a685f0905f2234607476b894e16441e2876b0be217bc2d98613214a3e1c0ee882f1f521a82446cb41079e307a417cecb0932112a309c50309e2184c7e184330d2610e23b5cecb09321ce47fd844a8e7313c427f8ba48c270c94281831509e218b421b869903dd129e3098ecb0932129c60846139d962d0424c83d1181d17462648e4889330f1424c89aa8b9707e450e4579912220ba264c50309e242a413984368933126444889ad17fe13e427887650a060c9c2ce91b5188a18e45dd83c51f5e39247fd84c90af2310a264c267052613222bcc26709fe1adc743829109931dac5f54499935a0f141ec849909922ff439a84f909e21d9428183270b3a46d461e44d78e5a1ce43988be710b63012264c3b117fa3f0c2ce81831c9206f431c85a10b7a100c2648c3703061684788803d1c92100c7e181bd110a220c446866309ae17d4334861289af0ec42bc8c252152135a2bcd0ab186913262e88bc10bea19a488e84c88933) (q (ReplayFast.packedGroup 6 0x7c6e18bf48317004400f8bf51822009c5e88f8f17661a0c0c5419d88862dfa0cac6a50549055600f8bf50022115c309844b214a00ec0848b5b17a2199c737883f110a031c5bf819502aa3c1460b419580d6370a095c01108ae184c095418f8eca1d8c6008c030b2e03c62de85768187140c27c84f109fe0e4a023cb410037009c79840118302226c60f80110302006c5a04011803e303c0238c1f002215ec0618c370eca1d842de86650cba07d433380f108962ee4096c03d0b0d030e0238c1f018630dc3b287610b7a1602061c047183e1d9418a831d0ebe1d8461b85bd0cba04b423c857c808f030c5ec8c1f0186011c0ca818f0b4600443348b41033a20fc0ee80110af6007c2258be90ba6220c33181e7180a166c31c87f51dbe2eba0f3c44b003242c461d859b0ba9077660f80110186011c5f486b70b921d7c39e87690ea629aa0cec5a30cd215ec2258f82808f06540c785a3002219a42bd844b03ce2214441883f0cc62f6402380f103f22cdc5a4819d0b0a2ca40ee8b2c83f3011c41f80110af6112c0fc8133175e2f0c0ce858516a62e640eec1dd0b6107e60088643107e0a44023857b0896091414c81f90f910a665d78b75033a015c7708b52852315ec2258325063a07d411687c9175e067400c8b530ffa42c2122c57b178609140fa87c8808f1d8c3af859b1f62011a122cc05172e067402b8ee116d507e63af87610ed2192c53741e7802215ec22585cf0e5a216c008844b03ce1cec6278de5094e2f0a0f3c72d10b617241f44195831e168c00886690af6007c2258bf517a22cec0ca81e7107e22146f285cf17661cb4253885b0c19079e225819d16b6077414c89cd18320a442c28b9c832b00642d186690af6112c18a83211cfe221441f819d21622d6c20181dd01423f044e6418f803e006c60740c3983e060400d80c317f903c627c84ff0b8a37cc02e8f09058641b2061cc1f030200440ca8b41089615ec061822f0c0a0c8427f80191e0a221441f90b10806063c01682990196079c5cb805700e23aec44780f083cf112c00c90b1080616145cf8ebb1715063e2258325062a07bc0c78b6b0b0a2d44148818c832b065422585c91e0a221441f8c1f0b460044334864309e213fc1568e35165a3ec4256822f0c0a1a7452941959682112c78288831126221441f8c1f0302168c00886690bea15ec00f87550ec2006485884070822032c0ca8a690c9a1ed444681f503f214dc2278489029a2c8c7e441958ebe307c0088669045e17243028315063a06545338793071628c20cac22f2311060600f8c0e8023007c0088c13214a2d6c2d48bd103022cec01380c7031719bc5bf4181a14a2d6c2d480d117a100464488011187e42942d48b6317ba034400d8b4280231d943b180110b7a15dc2cb8c34825b386c42b4011802216a461a401b87c24422008c12d003606045ef81951bbe00420c0c181188e42947ca8b6901a22d1a0c0c44b1e0a221441f8c350023112c80f8383002242ca096c01f08960c9418e8c0118062f2c2cb86390fea2ebc11284d703f221ec50d803d07c22cda00dc44b0eca140c19384f909e2062c0ca81811e0a42942cb8b690c7246d400d8bc1025a31341cc8445189506562258be30b4606520c5c89108961d94281832709f213c43b0818b17c62f7c852859716aa18e48da801b17562f9439a877d14da1d241cc8750831730dc442883f0afe112c339818b14820f8461a85970212079c2018ec483171d8c0c585c1200e30d20c5c673110e20640de8325063a1d7c3b0818b044a0e545e281f91442287c3c9824483170c943b1831509f20c7427f814d0b8a37cc02e8639200e062c1e181ef16fa04642694395864a0c741128bb90ec23bba1c1c7650ebe4792152c765064a0c743b0865d0cc216fc11141c38e5a0fa439b885b17d504563968bbb0e761cfc5e1885b175904263b2875f234d00ee3b2875f0b2e077c31f401f8076184c00f8bf902122e6c08a8b5908823aec5bd4115803e04245cd8fb1180a00c401d8bf90c261d7c08a8bcb214230042078382822b007c01d80d517f1042601d801f17f2184c3b2875f0212300485285970c7e2d640ef80d517950426079803b003e2fe4309844b0eca1d8c3af87610c0a04245ff85a70af619dc2e988830386291451c8a410c22103c5098b5903ba1a7c1528681113a301c08a8bae854b112c278875f09fe166c0c484b50c8e30120e1c10900760ec41f54115908a198c76781150dfa1bfc3da8a6f0c122942084c01f007616445fc87650ec615dc2d9843f180501262d98576803f00ec309844b0eca1d8c3af87610212007c024858303861644152840b1472293c52883970aee20f42d085df0b6616d42ee8a4d149619b43038c4d0dea1ed20e1c0490212007c079803b0c26112c278875f09fe070c2cd84b5076a169c1ca8c2b093a295c524860b1c690e567ac8ddf07290ed66118c430816127452441c38092160c084801f0076184c22587650ec61d7c3b083b50386308c2058a4f14a20e5c52586070aee20f433685a10cc631043da889d0b762eec62286fb1d9d070e1da80490076184c0e1840b0cee292a0e1c5a70092160c084801f0076184c22587650ec61d7c3b085a51d6e070c5ae8669082606746148a4f14a220f441f86070aee22143da85bb0c2a1bd461645a5876a) (ReplayFast.packedGroup 6 0x16d400b85ec899323dc253c90505ce23ca24ec0071d61126e24d8acd0f622c0a24dc7970f3e2b22244d19b1f4d12062a4878288970de470f44478aa2390a222c2ed19f1100e1b9840288870dbc12385f28883179c3a8443f82621d641b5913e881b0dcc3c24325864a1032202c4051055104e8e1900c83870d040e14411912a1e1a207c5370ab1103600881ea88170cec5eb440780220c9418a824703d5100e1a3838a87d3371c0ac43e78c1e3772066c24701990b4e1a082d287cb0d8c1f0c113223d0bae23882ea87a30f4463543db909a21da1dac84b19c90e661c08f96872f0dfc81b43959bde21dc2ac43939b663a4a1c1c0b123210b6e3f3855885a70bcc1c5406b85da01aa161d0cf07150af631484e4855f1a6424042ad8a2e1af46e242a586a218ac3b9429986a23fb2149d16910c21282148c265230509ce11881af048b02cc809421f8a5207e6315902483cf0dcc81b41dd86a6053a0e1c2ed1ed107062968ada833b096c1bc9132832b096417186f9056d063e12d82ed06da0b4a0c5c5e70d49060e34880a4830346446fd87da82ab1bcc26a413386f243fa096cbf302dd04ae1238de2822b151c26741098a463c6201dc03b1aad034e2a384d0819b0dbc73d40c38a46027e2a3855e80e312ec64c406f83823332035c341225901962ad850680c30f5c638404f84923e22024c179008f0d043604043893620aa020c0af074500fe2a48bbe807b16ec3458ed88077359425d8d1a804f0af479040218bf217f4114401f8ad615c431d401b8a464632008c01b0022307a00ac70f099d004e3c88a6a802300447fd802105263ec42258be900261b74013801508e6109c23b8c35003e30c439f867515dd005601380211f622e7c0088ffb0526060c2d0844b1c920f941f183db08f22d046188c0f0212005401f8c3500ca15ec16d87cb1112111c2e985bb0cd230da013c02100223fec00986dd05262fa40c1844b004e00847d88b9f00223fec1498be9089639241f283e307b62d046188c0f002a00fc03282db11123d1423f40278ebe1d841cd80270e6e1cfc61e85b51861009e5768af50f222bca009c0111ff600841498fb10ec60c543af83211f5e3eec85f83e507c60f6c21484270e5a2d046188c0f186a004c3f8402180223f0c010859d093213c427f84b100863eec8498429084e0c9418a8fad03dd00865f4801100420f8c61880270e7a30ea013c7531209008622588f88037004400d8c35018642a406a8bd8803f1ce42f8401b88ae00440c1859d0c0a009c00f804f00362d0c33b803b00422cea01dcb33064a0c7431c85bd16621a7c5a382250b9500860088fc30c0a0c9418a801f03de112c2ce8183004e013c00d8b430cee15ec0208071076200ec598803d004216ec0fa8b4b10e23c8c597403b804e006c008859d0eca1d8c44e803a80832ccc5a187650ec62cac0208b310b8a22740238b3a8037006c302801f009e115c7b981948037006c7b980468037006c024404f8022009c0c188910b6600f41f3806c808f110421f8b94803f009c22b80110306174400f83e7112216cc01ecb3b007710fc5a3401f88ae13e4278855f00223fec22b84c91f7600f400f86dd0ea5007e0088457099200ec33d801e8077115c0088605030600ec2dd869a8077004422b84c91f7600f41398ffb0a0613e427884ff1c5e157c023803b081e2e4a023c4470386311201dc46315f9009e30284570022060c2ce844b0eca140c19384f909e2018401386670076174413984c90bba3eec1f9803d0c7246d40698b6316a62db404f8b56807700440c1844b007616cc2dc85dd064a0c7411287611436291c06b864b17c500ee22b86a4804f018422b8011030600ec0138579009e01ac1f9804680d716cc61b80d7087e2f42027c67f0cda2f742d98be2804f018422b801103061744027866d00d60fcc2de802680d716cc61b404f8022115c2648fbb007a174401d81830b3a13e4278804f0bbe157c00f404f80c21d94281832709f213c41f98639236a0abc622403b88ae13e4278855f0075011e2258a40807b00442ce803509e213fc037403b8cee118c52f40278cee19b4620401f8ebe1d8400f8b19163a1e5c587401f93261e8c23040118022115c01380610302224400f83f51c35007e00f81811122009c008844b0076011c33b857b009e2f2c5d7803d025a22040fa821f1805013e008801f0896009c0c088910076011c33b888b107e22146f28bb8808f035c5ee403b8076060444880270022115c30980cd01a62e3c3fb8b628077007c013801108ae184c22587650ec219dc2bd803b175e3794096888303ea198c023840f16b23adc3fb856b16f604cc3328c028077112c013801f002219dc445883f110a37940c08891022a158200fc0270022115c3098047003e30042068b6701ae2f7c3fb80cd1721007e02381811122009c00884570c26112c3b190a50b2e00ec0848383200e18e42de801f081a2d8c5b48b5516a615fc3de401f8302165c31c801108ae184c01d8891004e007c2258bff031e1fd45e58baf09ae00f443d4047804e01840c088910022115c1fa801108ae184c2258a38804f004400f80270b22224459d80470093305c7b9819c808f1d943b18048804f007c0238b3b1822009c0958b5b00ce007c0aa8c13009e01ac0ee412b8256062a0eec0110cee))) (q (q (ReplayFast.packedGroup 6 0x481a56dc5291cba1dc235ac3c31a32015c421458195b62e0c1a686d709da13ac31186170b52227c18b86b50b021e0a4d6d0c5135a188c30b8b298e1e1c142bb4b27803e3b62247c5290eea1dc4187862f0c3a3e74251848f1f4d17ee249825e85c717ec6fa41fd84b20b8c0fe4b238c9e1af2588c48d0aa2134a587c54f208a0592303c35309f2381c41a85f90c0d2c2632388630c120df42de865e812b0d4c5878bb116120772047c08f012a003a587c0331e823ffc4484b09a09e2242348c4e517c2185c72e85d98ca61a4207cc495022e03e42ec4afd8ca613e257ac52910892bce2a8883e8ac30d4c298856103ba00cc25583af0b2a2242578c24703852bbe2a38ebe897f265425f460d8d8e19422fac5f50daa1832576c3bb077a15ac00183aa8723147c2af84f50daa43141c88e1309612bae1d483a700063e2a56cc0b1102d2a6e29281350a8e2f8427285930c2e191c2408653208240fc355807508023dc40ee4a81874e475c2cc877094fb0df42ea4a698a46157a452c8a50abd298e1a985d48df7148437d46f98df20d8c0898b1094c30d0474149e1816202bc4f04a5f829246ec08648398a6e20c441c8dfb10ce114c26f855894b72b6452d87ab0f621e7c58f4a5b95b2296c572879715d129763d8899c8dc73834371908c94b71e443d18ae6889306c4187826103d6112444d4a59836209243624a578c3a15da0acc5e708ea0fd206cc3f902b21fa43f6884b0fa237bc20a80d90796113a52ac2e505c624ea529c94505c2259a528c0af14091ca62918a4f1bea1dc4186834d0b321ca47e64a4f884e475a526c62d0255203604481af046620344404a4b835e08cc8a348a18a36228241fc373068e14b441f4a4985e646f4085493d9ff61b747d748c5806245e22e8c93d118a03dc4b745cf8ba2173a522c5930bf615da022c0451da10b3e167877494870fe44414a3fa07605da51ed035021928ee2a383c2945f1a542724a2b869a1bb23fac32d0fe928a604590c71841289e2a38bbe8def147c37b4a258692358a1d2c2bf074a414a0bac52b02e90b466f982d094471a8c2fc86a4943f061c84e42cd859a0b1c1944a1d89ee13d473390e1229926b629486d5218a188c30b87750e920c3c2ed848f0aed26ae051916a932714641fc84e8914b152c0b7489b84923742449c473225d1636294858c91230d4c8f9458d8b1a162c3b8488f800e000c094488d82c605c2445c5b30b222292360c79f0e6110d60f68ffb0869160e36086d50b05208617788208fcf118c3f347358a4e1cd20ecc01103b110ce29784328ef30d8c3bc42ad81ee0ab21e9c1371b7901861e980608a6708d4299488980223df204fc51f013d221e3438ea08c9b153c326444586864462212c36d08890c9628f8fe6833b0bbc0ce4075884a01d218ac3150649051e19d8146854f0d84153420186c20802216c83908590ae61ba82b8829704d40a5488582723f421a5c34b1f8120861ba8e6886130cb441042ff85fe0c220edc13503b509fe008827e910714f48574881867a3cb20eac01103a921ee17790ee85170044145487186a23fda432c54d1a2e19b432348638a9a191c3c3485b8f5a1e5c534485794ca1e6c53648478a9a21161a38373107f19a4721483d86a6373431a809921263ec472a414d829a0b62415c1b12365206611987bc8ffb1d7c8d547f786fa0ca23fac35d235a3a4a3f8c46322451f9e11980b123d91f7629d8e288f970cdc59c47c988da438c86c47bd8c7602b46e343318662146c0a147b5a046157a3c2d1a51ce51e0624381e48efb08c41c24779822644823b5c7db18411d56296918e8e7b08c4254473b810a04fa207c463081d077629881dc82b7192c059815a8e731994350473588ea403a399c0af21bd0ade37f82b68e5f05440b7472388f241d20a9c23702a51bf628f855e8df711cc2af46f788f2157a37acbe1003605ba375c54d204d1b9e2a490328d831c24381904121891af630b86bd1c3e13ac27b8df50622180a35ec30d063237d434fc4ef0c05128e7ce84a28d231c64304468385c246fa340c45b1fe119fe62e8c5718a2317c0688c8a845308a483782228cf719cc63246799be6110a33bcd8f045119ce0048003013906060c08b388cdf14f422f83b308a919b60dc91fc8cd3168c3c3466385020be2326c495022e134a323c7190e2a15da31dc53b1cc518e6042913710f9185624385591e1e1282309c54905d1183625886eb095918262a687828c0f14c42728be10b4e45922fac5230a8e157c86286d51b6e3f9c7f9803320cd17562a485230f0e168c70f4293a38e3ce20f2c51701ee0a4a0ecc1d903ca0ca22e8c5d10ba71e3c3ce8a348ba329bc3d48a368b9f28c453485cb8f26299a2d8cf1f108516a63ba84eb113e1e1a2d3c35120f63be46fa85a58c3e15da2d1c5bb1cb637d22d0c70d1791161e02b83bc81e317e407845858bce1d222c1d065218a0c3c1868d250f0a1606329904088670e7c04a84328aff121c29a84be8afb151c799457b8a763f5c2ac45798e4e358c3904561805e413c1d785990ef101d62fd807508010b0e1a082c28a070efc2b8840089f31534385878289e300a41d4413b8eca1d7c2c5863680a71eec419402b86ea06c412d8dbf04ba04ec191802b001e014c8be44d78f021c8201ac0351f863e247bd40178be2) (ReplayFast.packedGroup 6 0x218c323831b06fa141c4f08b7685c71eac3cf87b300ea2f446288b1c80eb15541718ac100ea05e46259115188a15345628463026a40ec272861f0242191c4ee8c3d0f5a2b2462389f680eb0b8c5608c45189615540bc86ed06a239942a68761026a40ec29884e51852141c3188b090c8e100403a84d9001238540a74ac185c631447274a518f3625aa171c4630aaa1ec43d9879f0f5631545838aff16362c641fc850b05c605e458c91151636153462084e514a2281430f864716490b8e7328ac106a215341fc8b07157a1bb417189c521b2021c34187e10d6e21345c7877285c71d8409a903b0a622f845288a050a0e40f41718b2498ab1e7c3d9899b18a31554627c39702ed311e1fc8b24987b27d46238c3c989b2f8c70a4c4b98961eb43d38ae498972b7c3d18ae0989331243c8879b15c1312657187a715d1311e29d82da988b31143cb879b15bd311657187ad15cd3106620839721da2c72621cdb50c75310658c903b1635013e328804e987b2a7431d89f493bb02bc05889dc91130fac01483f2830f1534819404f849206c41a4804f03d63ee434e8673030e22222b2c6a30d42176c80341218a9a187c31885650c8e345a08cc1210232304a61dc6db0bc21d4a60ac5c10b6a0fca436c6e518291bae38587490bce1baa182c52d23bd010e288812f0a6e2ce404383f902820c14021886c98733e9c43242e385c6355238ec71d05b11bae246854d0e161bac3048dc1099d1bb61a884ed09261dd43768df4805b00b47474435930225243e588d0812f025c21a4c379d361fda609cc130122003a616cfaf1ffe07c2615c1b503dd1fde3b081b10fed2c4652982f71ae52ab638a8761155a09948668646955b15ac2b7856d04ca39c203cc37f0a9a057403c8aad162210047b588b5219930a630f8fb511212b4611b824312612ab62ff91a294a72ab4529408d908602347e74a5394a6252a567d0a31c3d2ab6529895505ce24e235cc6b915622b9435f8ace8d732b4455986b91559186e1bf861b0c4e218a613c5310e1e169a605cc0b1e3d309613285730351308e2768f8c94ab0ebc1f84a5394aa294a60fc25b05b9188631986210aed304e609800e983b43341654c1b80da017a60cc82b017d17961fe8e0e87a31d2414a875080c331dc03083d11aed1026204802507e10b2e2ef85e50aed045e24984d2811b0d3c09a8117023a057c0ae904505963a240469102982f3fec7c884ac982b0e841514c139d123c5a608ce1b1f9617ca605c093180f00940ee4c05821a003c04681dc9807001408681dc907b20ac41e4ab788e22ada376c6310dd92bee2858afa97ff01447b74bfd836209240f449fd8a1614344fe4afb8a1a2bea5fcd007080d2fd6476879111d5281e5fa8a0b0f5a281a5fac7a70f4628125f8ce090f221e6c4cc4bef87d2136c5b24bed804e2e5c328822497d72f8441a87470caa1a8a2a9c0750aa52f965f2898c97cf3e7459a4be58f2e26425f1c00b000604325efc89f0ca610323fcc5310ff12f7612891c0851314c409a83470ebe40945f085930c3e075c41182cf05121bb25ecc51b21792f5e05783e897ab02245cd4bd186a241925e6c0af0a86010432291c29797078c0ee4bc58252088a52cc3510c56296415246bd8cae1af481984eb166a1c24381817d208243ea444c889044d2f0e77c889e9783021c1c7d1a921b105fe286838f0ab20f6c20b417d913e47fa000c17d02fe00025dec0b1066e06025dbcef9014a2ecc7e747f997720df41a981350ebe43b45db8be109ca1b1c369801f1f4e41e475587f904ca2eee00681dc976f0d4c5f080f51c0e1b1c5db4bb99df2169c83d8bb79f4e1c248ff4bb38e063e9a5d8c35321da41940864b3b89222cea357c649094903b635780ec8b4b18c42d246818a6e02c43248680975f37641324bad815e0362399c0af0e652eae19b81448933091c0d88343025607a42cb84991ff612ca5d0c6731d152e7e8d68f3896eb02c422e8b74973b11b45b247c5a24e4442399cb890f8a1cca209c643015e150c2094b9b88ba02bc5b64b998f9a1f3c10287d306022ce25bac08716e92e5e3b18e56850b0df43b081b1212602641a78135050a07c42b78cb10062064a142c135069e02648498329050a07c2427ce730162213a5cacf9d1f9d2d265a483ac972711e478c4b9186d64392092cf2b02492d6e1268b5a971f18147ba4b3786862cda5c5c0af0301145628a86bf235d2e1e023824b068618b40d88a4d22f61a925bfc24d22592df61bd8164910311e40c54677846606bc440425d86f604dc31683490362092471f804f19620c5404b865104ba19da5bdc52108e63c625bacdaf16f12db66e383a296d708cc89d4b698c5a02648004b6787d617048144b65815a036c3e687cf1b66212c7f28e6282b30e6c0ac4b63931e1eac4b0482b849220aa5b0c07f03552d7e11b835b035e392c5da4b43848e2d0a2bcccb10af12d7612682d296b718b47304b598a6207e25abc60514512d56384848096a7150c32480b31e72388c3404b518a722d3e22c8b4b87f23ce4059864b1fd52d260038496825303ac0944b4785fa0b62094c05902512d0e1798fb6967703ec8a64b37849a464a35ac5c10d692cce2a6848d0a521d7c3b88df50dbe0c341898863208e387a598c599074d2cbe1a382b4965b178c3524b2b8c46)) (q (ReplayFast.packedGroup 6 0x3d9c0b38e8f0272075c14386611e3a153c05e8a550a021a240f78e8900ae1352280c6610d4a2a7c31385bd09b214041f7428782ce0dc42a78137068639943c387150e32299c8ca90070c9e3a540c48a6483af02fc23d8fcb09aa16ec0eb8a9f0c361a92115c11d008602fc1b8854f026e3d9c05e807506860934330822b1cca1e1c0da85f9219a2ab40b38e8f03e20a1c3b9871e89070c541a18fdd0715047608e8e650cc2010c2aa848316b226e208ec075023a274e4828797121104760218075023a1a74533834306e644b4327886305f2445453549d193a61e8c4e84a6b920e1e8c4824a67868619843b08373071608ac17c81b5221529961b9886294bb16f454f4a559baa16ec7604a2192fe1e8c4be4a1f836a42e244ec36d172d004e3cb801290b724cc3d18934823b2274021824d00ea0d0c2aa866108fe118c3b0854d06e61e1c115803d0ada17fc7ab885b144205c41a1813702ca0ca41c4811d099a287c79d83f31ada47647808d98943f01f450f81f090b7139438f485790b6215a510d1b902e12276021824d063206d4115c661214608aa43ccdf50ee614a481e471f8e3e1eb43d18a668e3f29943d38a6a87ff06841ff402d848e06c41a1802c8d3b00dc716864d8c0a426a230c50d0a162bda0ebced903ad0a8e86982a287ff1c7c16c4069983205c2026c48d07fe013403443ff8052009425741d79856197a026c04d00a23fca05cc167189a077203ac0430aaa02e40eb807502e10bae0b28655018101d61a181b1048e464c5a1836f026e11842a7807507fe21e417584d316b646dc016c12b005a07aa1ffc54f06de0334168816485d721e417584d080eb0d0c0d88b4306de04dc230854f048e079c1ff887909a6134438790771bae141403a81eb000e064a0ebc0b900860d0c2aa81d72272297477c81d700860d0c179864d113a07e431582a509da13ac36286c70e8e133c0da85770b7a1a7244ec04303ce1ee2411c959129246fc4c447b992121ae63cd89028c9b1c1432646ad8ec6188418a469fa2023acc52a464d8e1e1d0c35645df87d6177c1f941d783ae02e47a745df805247e20ebc043049a079c1a183710d72075c3dc86610d3e177c32687051eaa1ab62d287728c9b177c2d384ed209604dc3a6864d0dae1b1c3568c1c83af010c35c854f049a079c03687b91df2198434f80170bda1d342db86d709aa133c08f81d68d3f3be43a88e6b0e1e2ca42d285a7036a1a7a3dcc043049a22720ebc371026e0d0c276846103ae40921ffc2471e260ffa33cc24703620d0c7fa812a8c6f005483b443b887607a2280c48d075d120e78981708813140423042eb9f9619e2165c5730bd904e60ae817080430dbc0d8834302561bac010863681d704e471c404b80963c6a05cc04314ba46f45a68be10a6215842728c270d8e169c30f80b905960edc1f88c0b09a902e60218a5d068602e48c98be10d8e309c2728ef9169a43b4873813503ce0bac0d8836f04521ff423082650f7203ac26942eb85d615542418d5d120608ec3cd8a208173297402184e50c3e14c42d38be10d8e2d3487691bd21ce1d7c09a83871046078c0ee8be301ce301405c82cb076e102205cc04314ba43b48de84e503c607745a690e71de6059c12380b90aaa120c175915a953f1a8c511866494bb010c0f389b894b714ec16d863a941724dc3c88934937324243c88906913b079c5f843ff86de0d0c20d80cd137237646eb8ed31139052e0da800f07fe052a4dcc36f0362319420d800b175d171e1dc82cb0b8e135205cd1cb017204324dbd11b1de11bae0f7859703d11b66355916c8d730e24021449b972e1882230c4ff233e0ca21cac8e70f4e23aa0a5c00f220e01f203cc931126e235c5e6892a80eb2ca474d90cc809f1e6c55d40438db2010c5a686b90db2010c5a6808c80871b6403a807908c21bac31582a50532445443784e50d9e13cc284814b0936010c0278394808711ac3cb89b915a614dc2ac887310ea1f4c4258042872b11ac5738a9f0a720e5480846eb8db2118435cca330c831e8c4b44609872a4642230c0790db201d43d8879f011a0a9488a86cf133e052e59186470aee194c304408d8f56297203cc0750dd61b6403a855514b615348198e6508c2282c55080790162052c046864320f9052e19c8337136d023629b808d0f462b2c0c089b6811b2b240c089b480f315540bb834f026a155436c8a5b0a9a1d840528641091a14ac5e9814b0a0e053c03c808c8c831b642aa8a5b1cca01d42a6903308c2190435c8b1095432a843d18a9e94172ac43d18ab288c31ec43d58ac316022afc554835905c20cb411b8461070a282c41880a51bf6190c29b83828db301d437586d893bb192c5de46d9967a1b647cb47318d8225aa36ccc510db21cc409e8de88db301d436c86eba1ce3e5a230c35d08c11b663cf87ab18a22682318d1610dd516461fc80af1649118611b8c4282eb0fe40598b2480eb01d45a6817518a20b8e62587b10f661eac58c417598921ecc3cf87ab163901d62aa807505c605d46228c4b0a5221c40bb417585c601d4246855517a231242a6839720721c2c81b84f9099e0c5c1868319063616f479a84610aee05d482444618db21d242c5859104aa07aa171c075091a1ec43d9879f0f560b8c2308b1b16321d842a68529166621c430f8631140a) (ReplayFast.packedGroup 6 0x176c02181670aaa02fc23d845913621d441c481a303ed26c638785db05e21d42326c54f0086059c538454f808604744d88a4700d23d3c2a7864d149622ea326c0690a7204bc4ee8c210fb61f944578dfb0c9927764ee890c948f1b5c8878b8305e6291c820869514e529fe5a588d494e71c3c3a549b18f2201a44d887e7123d26c652589b094e314e43bd8b4f17e9299e1b4875923a504763cb811d14962472326c5390eb20fe422c84e9090a1932532c531108d26f64de91da94c3144428491db108e270a52cc25f14e929563898a54937b46f44de4a5585e211024d1c0891345053638982f1029a3bda526c60b0c1e247a523c3470dae2e0c87982d305e60c5c89e45dd8bba1a8a520c36911ad28fe49b8f3911d9264e46489830816245a376c48d0dd9228611e88a08dc70d3437146158eae264a146c5350c29097612e828c8ff31af43fc4a398ae22f7a50fc36d14c1224e1cd8892911b156c44644d78b76135a171c2e315ad0b1e1638e16941b43cc52c4a0980d223fa4e7c2471f6d054e1708152885b0cbc21646158a1618524dbc3151fb918e619d863880570d2401547cf8a2215623e0c35323a11cc63d887b315fd097e591834d027a40fc27687730c464104323825e80fb01f4007463186b60d7c55241738c6213e2021c463008504f61a6903f0ee9010e02187310f5624d4398879f008624dc39887b3008604f42aa87c102e624c23e0c7310f62010c4994731924e010e09e87c10f3e1eac02189a100861eac3d887158a9a23ac4bf87cf1339010e3d987b10f3e1c54476879f0f66266c4c08f390fd21fb43e987d10086439c39840438f3e010c4688c211241228e3d8879f133d1c564518715206e0c34832870b0a9a26dc57e8581106a273c0ba8976939f3ce40ba87e9118e466449f49b78e1615340ba897a8e2b228c2a6897d132e2c8c79c81750fd21c6438a86470fa6410459984e50876261446691691289228e2aa88e902e6239a3e0c13d0f8118c657e864f0c611f064ae88dd0f821b044b4896b0f4615344b387cf8e1605d23e0c8dd12ba1f045a8896a8f8323743e08be109ca164c3e78b5312c91f3e2a68b230c8e05d20b9cafd106a05ca0fbcd5d19fe07dc6a6473d86b623444c0873d12411a26118891a876b25ac3cb8966827b04f41da879f0f621eac3448aab072e2aa2344c13d0f561e7c1da89a1027a0d6c3d587b1076a0e5c0528b010c8614dc1fc8043152a06bc1188ad8876b04f4344879f126e04f43cf8689130204f43cf86891f2e010c272860512421cc404483b50f9d1f562ac87d50cc51cc633189208d5b242c61088bc8d1340ec7cb4663811208cc892464d86d2192c3bf844d0de6400a30dc1cf0a0337b42ac443b869a1b843b9413d8a0210ec09e892712ba054481d8deb00d2141652589108a0325a43d18967072e1cc221dc8c30876249a224c8c3072e259c3d68e651f9e02944b2894b0e321c54327904115b6257c0fe893b069a40fc3b9443b80d21f9c48844078f3e1eac1cb89a0870f2b1c3d68ac885d728fc0bc428d851a2a741208a70851b08ec1198a7e85130b94492427fa21e1b6c2bb425d848608dc11e8a7284573cbc011c023180d04e601b864d064504868a0817081832d341c384e505122f2a05ac029075d01d650f865e80d3010c2aa8075023a02d409080c100d218b42038a4d01220dbc12381b1068604dc12e80b7065211248ca412180ea010c08e80b5030e04e42aa81208273010c08e80b5030e111403a854f02ce04e4280802c82730dbc20d82eb0199048630d8170818311141b782470686106c06685bf01821ab489a81b1210e05c415c8663212502d63448043023a11141b78247036201d41a1855508fe10ec09c80b5239a05c4115812105f219e473287c71d16375c02b88a307e5048608e81b10086091c1b7855508fe0d0c222843b016a05c4115869d00ea120c64381e9024209fc3e3422b80860474123855508fe118c1a1836f088a10ec09c80b5182201d42f891cd036208ac17c86791cca1f1c6eb83ab00c228e45208a47179a273a115c043023a091c1b7844500ea1a740d8848303b604845f840b580860d0c08e824706de10ec09c855508fe1a740d8807502ce00b411580b51cca227413f84430342169438f427f9e9214141f940b58456010c08e8343048e0dbc222843b0272059c01680b50aaa11fc34e81b100ea0be413f81e9013a00bc090828d088641dc6f985b907dd0a367a4850507dd0486090871e8457010c08e8343048e0dbc21d813902ce00b4231855508fe06c403a8c110be20a34030822a887706c488d843a8273010c08e836f088a033420d85bf018244d4123869d00ea0d0c0d8855502e204e438f443b836226dc21d41398ebe1394298813892e3193c532411d823a01d45a68a6a895f149c1d084ae8d1301d45a6871e8ccb28143cd8a0c8c372d6400945018c56004a143c64b030104760218075023a40844e94013802629b43d18a6e845725c43d6897283af3d9c747419394121eb45064139859e169208ec07500860d0c08e80bf1ece08ac0b38e8f050e04e42d98f49232d04e60218075023a02fc7b3822b050e19842aa834302ce04e47478f1d0a9e075c30d81c30a021a240f78e95036a064c2b586648a03198454f85bb0a01186e2aa8043068601d408e80bf0456))))) (q (q (q (ReplayFast.packedGroup 6 0x396432186130ec225fc2228247036205ac09c82bb11d602044ab40638b9e258c483806312ba259428c860b0f42020c46e81691186444404390bc810711b44b385a112961cc4818864301030fe47288543015e3faa031c7a90f4a265c03188e702d2232c4bd90d90fc221343e887e5010e0e5c4c580a501022b448928930810305a4465897b010e04bc28c8ea707f214f430a8415090a121c1c689830a3e45bc25640638b42254c1ac897b0a321d5c2a4841315a224c4056813106b225ec75383f921ae150c0ba83e90fd21fb406e870b010602044148def00c6262c441848b0f6d271e0568bee935b05a44674413882640c2398cb53124d1c9e38584808ba705a447045cb8ba6172c4b2407389ca188c873853116460d4c09a876106f204f44d680728dc717842bb45fd93e61ec44ff45979f9e1cc4393413d964604f42b589c681831b8c2fe80c10805081e176870d23263aac10386010b7d10ee38b8f9d208210ea223c761069a3b3422382ed1f9e180438d8f9d207e10ec2cb90b4938f194c251478396460a641528ef9178613ac3c149c5901e12923bec32f06b61df24dfc0a51f9e16ec2a883470ebe0dc409b8fab06922f0c5db8ed9036a433490391a1237126ce308833d0d3d26c62aa82ea910b1b4c5954731814a193c5d18fcf06fe04dc3b086a90d620a9419481bb1dc61cc215ac34316fd01ce2518653110a0ad48208b9700e6300c0dd41a784b60de438682ef166a069a304c34d0dae2e0c177825b2279047e3048791023d26b65918be70c4637d24adc37f178a210a3c1c6c70f06194c2bb48af8cae3aac868477f80ee06ec398d043108516fe851865f0b7e109238cc6b10fed1b8e12d81030dc606aa2fecbe10dc2139409a83411ac6070c2fe89bf0d16128a2d4c4e50a6246342c98a3910690d261a486d717063be430f85a880571d7c6df802b09e643da2e3d04d1ec51126075810c88872ae48de8abc870f068422141a78ea20b5c16a85db034d0c9e43d8327136107de197832d14e905fe3988386808723ec235804303ee0dec0bf84cb0b8e1c3c1cb903b08911c3e38787b314a11c3e4cd879f12c9112638c84490d731ec43d989968b8f05fc0fb806902ce171c0f386b902a21c3c3cd860f1bba379a387c8cb139614dc3e046b992361e6c49045c78d721dfc3e988750b8e1eb43078ddd1199171e46585370f9d101e4d987b1138905fe0218187121222bc3cf81f70086061c20383b5135a257c0348911011214e42aa817909ca2f842988353106a158430286170d8e19542ed870f02fe256c1db85c722960fc2203c0130d82101c4b548af80d2010c0c381f702ce271c49088d10a6e22ba4e3c53911de22e4457cc210f831f4c43a87ce8ccb239c3d688e889972fc481b871e83ef010c2aa81f70a9a0df42659039221a1e1c332871e8eff272c3d681548997010c0c381f783ee242224cc9c70ab107de3cd89030aaa05dc02185550496274c26581f71371076617982f106860dbc1918bfd025619e424c81d9000e1b24132441b923e22ec48691bd0f81055648e8c21119903361b58db3115e425c1d18111014e106c06686431be605543bf49cb9236308446549c9892641fa4e3d0e910e91f068b489168ccb196432d87c102e1064e332819283ef46f41a381f68d27155471589c888f727743cb879b151d07de0b88e1109ca20d45f586230d261c3c0fb847a9387389c3c887971529132e2659192938321bc59781a105f1177632a85dc937f14c4272801f027926c6177802a935f28143d889f48e3315546228b0d0f621ecc58d46658ef61e5c332460993961e5c4e344db83622ff419186eb00222fb20fec9310f5a24ca0d1c9370f3624c2021c04311e104764998797126d010e021811d09be142426d850d0a1e155c0d1877b0a9a390c4238a610c86059c1498a0083470474285850d008607f40d191bd12ed068e08e850d00d21824021871902ce068c3cb8980834708cc28681a316051c66286851113861e5c4df460995161e5c54341fda3e204760218069023a079c2a683730f0e390c38c86430c1226c44238af50a6207f442385310fce231a0fece6514f626bc5438a830f5a07f452c8a84936326c411981af048a1f9c4e0816714021e8c4ff49c193821e8c4df49b1a0be2a22304c043023a1534721846b0c8614dc0588608823b04744d8898093bb2a4c3d68a969363047402189b10fba27746f347d588d614dc3ea49dd8fce26c24e4ca9905522a4a4d8c06912411ae648e87ad12351a7e610808b226d09be19e86110eae308404587db0fc24414413880b04dd19363268a910f5a2a52326c7a70f462a3a0a6c4592415047e4e487a3139504763cd811d12f60474021869f0d72291c08f814d0c9a059c470464d8086047434f86b9148e047c4ee81af06d21d644a7893f118e096419a864c829b01a40a689148a9f05447a7414d8262253c49f854f20c1047e02186b9023a26c4470811f02992956231855893bb01a448a49b18d3e1ae402191c105e21c4c2aa815102e2139434a87508fc7118c52d46b980d204743cb8043150e2dac4ff81670fce26fa34fc11d0f2225fa326c12f0fc635f22a7ca670fd1068e89d89fe823b1ae408e854f0c9a20d438785db09ca188c02191bd02ce068c52a81f7876e1a7c26a41a3823a153c32688350e1e) (q (ReplayFast.packedGroup 6 0xa5c22b8089015a45da167c69115350a5e2928f1884e308c4197835b11d623a403984e50112236c30282e52116127a114c793124107de4908799123900b688880870fc221347ba8605025600b433d414783620dbc126834303f218ac15284f309061b1206fd0610fda37bc808408b8c163082029c35b05c20964029877c80f3146c04581470951018e28d860f011607da010c9010042018c14b822902da01e44bd88cb12621ddc4cd851b17e618140b588e720c2021c815407982da0a5c114877701be11bc8de807912562604463893f12ee45a43ed8db303d34184041407981be46f40b6846f02160a5c1148bf30eee05ac33080bf00f21924058823b0726336c67881df0712339c1388cf681bf1ddc0f4829704521ddc0b580de8453006c5f98593068e148c3af836f048e06c422281390ffa0b3c0b5816d050608a45d091cd0cf10a5e14b891b12f62fcc302808902da232c5ec89ca852f23ec3bb88ef121205b41d18bf30c0a2f34701851b03ef30842c887e083d326043ca897c81bf037c474879511d9037e06f879516a624da06fcb531265018e010806301be240a0e6c089047a2e6a06fc0df039a25744938911046a102c30788c306a607a481d85d511ba0d5c2368089138d07a64ae89270816230c0d7896b02d243e446e41cd81be073448a892b03d211bc49f879d130216844a782e10efa20c44198db30fa607dc463916912ee41948628b270f1107de2d0894f02d21394470801f0c0e3a4c4bc41e98c7a073606f81cd08de07a4485890d04720d6c19681f7117638ec2d0890f05c20e1441987d3066245a4079899320ca1b5486284b30f123b7408441f782d207da0f4c0df0c1e08fc14b81e904a60e8c0508cb702de007c76c80a483d30a5c06f81e908161e744684297839a037c291875f026a05a481a8be109ca1b1c00f8a45052e15243038507092e03a45dd4297847e07a432481af048a0a5a0e6c1cd0f5e24720fbcb5311a9073606f81cd09161ebc18341cd847e037c040903b09161ebc0d7914511d1037e06f895d1222183c04481cd0e62230a0e6c0df12ba0d4c0b48a7d11ba2f344b540df8d0611bc06f8915127e07dc11f81cd118e02143ce89810b420df47e6894f1d4e1bcc1ac82e1061205bc1c28111106e372442141cd8ff2144a06fc68308de1bb41d182430f3a037c45d890d12421bac3e485a106fa3f343ed80a7121e1054379881f1076210a06fc243074611bc396860f0f6e1684818903908b6190c47f80df039a106628d8c210fc2213420c41cd917e461446040df88b6183c1d18831106620dc6fd88090fa2225c0e6868507f214f406f87fb08991ede307879d07462344398c51b217a3082376c35302d229f4121879d052e24841ae808921d51a0e34180808dd7146c8f546838c7a29f41a987af123a0554466860f0fc2146c045859187f2116c7ed40639206164401086eb08de3ff436a80630d6e25dc4ae892b127e08e434188c70a2605a4470846f127e0cb41ad9005173e253a341c683129e168428946eb80c6257431ec7af12f918560b488d68b23240c010835114fa018c4ae85138f3a2602281c3ab000a000c28142898b0e0a2214bc8dd0f3a23b2031c063052d0bde461895f01ee24ea14bc9090f3a23da144c5bd1c36089a0f4c9270f3a24da0b0c3f50b6e0fb20a9c927051224ca040c08112ce1e544b540818f3a1ebc4cf406380420d4453e825500420d442918df50c3e1dd42c988710baa29f42a480810c2a018c44f816102a602c4676415391ae11b42c8406386a229f430a85230baa0c6443881e90916018c1a88a7d200a294c17b848b178e148c6fa861f0eea164c43885490f5e255447489450fea054c47f81110c8e1bb426941e98c2a0d446fa86050eea21c4437829703d2122c03f863d0f5e2374289895e8c7b23a44c2851388da144c5b2461584762b44493408186a2148c3ba86b710e229f4802861508de4194040839316a6237445b88e30d06236a30ac52310e20d4453e848b0c2a2d4c47446158f5e018a245c9270f5e24ca1c9cb5311b1020649388bd124a248c341892c80c72d4c46e40219202018c0408021091625ec48a878f0f4226044be816d0b42079c463894f12f239cc0b587db07262382245c063004218f4040848b123605b44e5860b8fc221347c9441782da05ac20b88d68917182c0b683a30142333220ac8d51faa243a1d1c08913510c1e20588cc8043008447d408382d62382010c16d010610540418081119644443ed8db306860c1c4cd878d20c20e8c4cb8931014e0dbc12381b10042464c33d430782a20c1a20ac16b11cd0c1e1838f391261020e040878f0f4205b4041841382d6234a041c60b0a3210540418413010e2342041c373082e020c45c4417917a24cc88885a103ce1f6c4928393125d10560a8860b0686091c183899f11a211b48888b432326021c3ed87e1129225648828db3109a1afc74986b7082e26244c8838d0649104e49b823b17390c1e0b68445048e04e40d8836f06861d8472c86130fee196432d82bb0d6215dc375867317423192040c081134226644bf816b179a23aa040c99912fe05b4467851b0102247c52682411afa0cec34f87db060e05ac6d9900d11d502064bf816d119e11b41b98081126a020c06ec16b11d5020e056823b010e2e645b840818686) (ReplayFast.packedGroup 6 0x7a439888b683d30dac0f48245867643920f4c16d1171073e00e89010042037c0b683a30dce234419d8b390fc22134045816d0dce234428d8b8f17e5037e0e780df02da07a41228269060e0b3c0d78233070205ac43489b311d509a6122816b11aa09a446b424586d609141378935051322f4138c33f21c909be2a282ff11761f1448f42458ece11bc4788545054e449c20d41e9852e0a242d0826e81bf037c0e7c915125606bc119816d118e09144c081cf0fd207a20e7c33b010a1f4c4048e73039e25fc3028bf2848b08cc0d78e590c86091404140df81be05b41388301060f05ac46a430184e20e0418082cf04d32fcc3028381035e21a419d8268860321a4180833b035e08cc34f861101b90b3e0b588d684e315140a882710a8a0b3a180c9350f1a24ca17fce630fd21f4c4048c210cee233a167c8f1054f398c3f487d3184222e2138c90b08ba29fa06fc0df04df09c40b6829705120e8c1b982a704de2de415bc7db1b663ce4158ce5112490a9e45d88bd0562233a06fc0df04e10a26490893711a2268419d8611051109c61c0816b02da21a446a88d7052e0cec11981af11d6184434f40df86da05b41d180df052e22e41378b790fc2202c13889210cee24da138c16d07462de43ed8db31cca23fc29f82711e72242a138c76102da0e8c5bc87e5115a1f84405833f06da18445fb86b704e2070c12d82ed227a08bc619914284e305b41d18b790fb636cc731827084df247c137876a852f1ddc5f98921126e2344302833b051306bc134c2330d3d037e0b683a306da0cac1a3834104d2146c0a287db0fca36cc456826f01be399447f853f1cc6242c5fb8271882e1aec491426f934224d448f8233015a45fa134c3a3117622f446688bf119e06bc11986bb0a3222aa114c78d1199037e0988921126e25240d7836704dd00764808021003a037c47b82290f2609c2118ce4111e9037e06f88fa83cb178431386a481bf037c47b41cd8a7a06020a9c6bf03c9037e4808021003a3fe411881cd0462037c0a9423191e20a241348ff90462234c11b833302d20a5c5ba88d0852f0e5c05288ff0c8602c429e818111710a264788269015a0a2422b847907f2150c86b82930fda190c6f789090e4e23fc52188f8851305440b785251e322422138cff9120d054e7fc82710f2608dc3bd81530a8202c43258301030226b2138cff90f2623aa06fcff901be0732134cff9120e1e94482423191d608dc0b48bc1119d08163218292839b1e4c49a41559f3a2f2203cc1131da900764808021003a23ec47b80790dce24243c989068117268404588d080f323bc11e8155045207341d180a108de23cc1af875908de148c10286050ee243147e2810b117223f403c80f7037e324a102c731117107360b4823d17aa234a0aac1550dce07343cc81f78f2626720e6c99f0f4a26820aac6e703ee148c114835f039a0e8c3cc88cd02aa08f43f084a9109a08143028df5069a129a102c51b1ee907361148169040a0734114c6e7121108163cc88e884030a241dd41cba3ae3454352417584b20ada00ec901004200740ba895d130208040ba891512ba24ac00e89810c62072c4638085025e1d64118832f035e02c4325902d0f322d7c3eb881112fa202423782ff127d072e0e582018f2625fa0e5c4e50c0a174c3ac891504620cbc0d78131015a418421f87e91b661fbc4048831085a1e640e5877d129e25f41348609127d05d600e8175124e242c49b875906be47540448793126a080435688bd0fc21f94097851b095221343cc893308de248c170892507f2150422e8b9b1eea13a445088d70c0a029c78990c511fe121c4964201811224dc5cd861482eb00740ba850512d505d600e8175056208a20bac175071e05d400e81af0462054c00e8523040211bc52583310869080652588d1133e1cf451482e70c0a37dc4a4417582d200740ba892101be23520bac01d035e08c40ba914711d905d60448231035e054c2728605093e201c6d99061147d054e8a389a0803b054c4ae891512560d6c0d78231003a05d447080a502d2190c42788c682eb1d5c118832f035e04c4056817510621df43d2897d0b42253c1538f3882eb08041028379129d00764ae891512fe05d44638085003905d64bf8231207601cc16788e1129e23fc86487f51b6624fc418846f0efa0b944be415382a614640ba89271216184404487a5126609c485e86ac84e3249c2d0892506b2146429281691726235c49484690a862eb20bac15302ea0ac4488417582a605d4158838e82eb054c2a4852502d20ac446a80ad0f4a24742d08b93121e244c23483f902ea389438588fe82a7054c488892704e20d5c4614271846602244b48549207601cc1a982cf11ba252c2ea88ff06ce02b429f830707d2259c234877916e61bdc4af415384e224d448591d50112054c00ec16f014a00740844153a07601cc16788d7124a23fc1ae8e930fea36cc491883108de054c5da427184e202943218169052e0e3e1d188bb046e0e3a1abcc21066336b4331429784620d6c33180b1138a1f32138c271052e0cc448f883502dd0cc6138835b046205bc183c2970e5a14945c9883511d625d404480ad08d20fa438a853f11fd0a5e3298b5484e309c448f88d5123a08dc0b78073059e243c47f87f50ef22434437891684e305bc118835b04e2))) (q (q (ReplayFast.packedGroup 6 0x26d203dc8cb0f4e233a030c5e3216d00f60a0808d00c201a401e834106020744535407788c602c4229406182ce0cf40218537007a0d042a8837f0ec204dc0528fcf0c8616ec35a8579063e01dc300877f10863e740dd90a3088e0bb40e1811b23c62c54002807b23e241a41858183074a0fbc030433d82ce00f42a8883f060f0c1c3d1891d0fce233219cc361056d0cce23a8b2c860b16fc3008a1e807b02942a882e9060a0bfc1bf82d3007a2e0c198c55512060cae154890686173c742d84307923e1f9c467406188c6156403088731bf60e0c4b6430586fe0b4c128830385e630ec590430186fe04dc0528fcf214616ec0da8578856f08cc0d785370162118c2528817102a137c433840e811b023447b41df92d21e9c4b24141828238140468141118625ac36090ed0769050604681df060a21bc02185370a2204bc3f38463028224243ac8797056e43cc5c189151232245c302808707f216aa15bc64b016225f44c6898507f240440c084871bde0c0a0efc7e7056e1e440ef8bf100260c044b442b78fce077c5f8801312420bfc4b541df869a2d340e090dd08f50506288846310ae1c3c36b8b8306e20bcc30282d3045e0adc0ef85390f3625ec0a0891a83bf010c28889811322248429a814183be156414f887501e61f4c0a04305808623fc29a801317e2144418287910d8225fc17f846b010e247c3e091fa860b26044b589a106e20bfc1698921045e184415b4301923e0bfe1b88b5c85d70d341bf86d706921dcc0528b17164d07462c081d0859f1ecc3d58998855b06cc78b408d811a0ab41cc879f0f6240ec4cf408d855a023215cc7ab133905360a68c20856f06bc31c42b1881e214433742ad8f661eac1c082ad128624c44cc834d0dae1c3c5c18be106fe2c5c1a48605119625ec514891a855b0e042aa879f120e0ab41758948855b160487690f303822e0c49b892111a22d5c4c042a78e1a3aac3a5864f0ca6458214bced90ad6376a144cce918e90a1e01983aa84e313cc27d86692121041e001810684df07b40f7859b063247220e8c13d069a02940e886530b2d09b629686290ee21b1c86e830d01ea2c8c44f912b0aed09a6134848f0c3a18bc3668fa7094509a66a1848f15b61b7c32d84a284bf097c30e862f1872191c36785fa84bf14b44548d43060a1b8432d8864848b4054252423986fa03d411c8e07061e09147d3866d0aed09163638d24847315c432d817c845318743178f9c840b13ac0b241e9898226546cf41d996462cd481984eb1aa907462ec825e827b2c8c09e8ead0e3610ea0e7cfe110c20ab20e6c4d5184603c46fa41ad86fa2ee4275902f0f0e19645e1413fa39e308209cc36b1481037e45b81131181037637f895481b30cfc19e88ba819b1e3c3ca899c81170ce419f88be8107020c3448964810708e411a8910805b0d342ea40218cae2cd43849076803b0084480801d01063fe4126816b01161b9c0b68445005a25fc4708981118e01042d687e9008e1f4c49f8b7922d201fc0ec8976805b05ac045816d088a037c126813903620dbc7fc80cd116e23ac28d802c819b111416f816d03620dbc373816b049a0d0c7fc80dd0a8a0dac09f8047035a073404380d916f21f6c6d98e93019a23fa0e6c36b035a151422e88bf07f2010405781750fda23fc6f78547081246442278643076218da0d6c95704e2230209fcff9068609340b586e706de05b422280dd06d609a413880d9810e146c7fc8343049a05ac373836f02da111406e836b0a8a06c422e80af21ca036419b8975128e11e42ee8cb1200e120a06fc24d027206c41b7834309b622745d087c7057219545fc40dd836226844688543015e0cfc0c090e50c860d8c3e384db12b1022e47d816b1ff2037c045816d01ba235c45b88eb01620cfc2a0828681bb15141b58907051211745a5408b82d6022c06e8e0311da235c19f8e5903ce02c432181cd11fd022e0b68b3702d63fe4483808b22221f6c6d982b1147e43240f388fe81bf05ac7fc816d01be09bc1b5890704e208a206fc16b01be234a06ecff901b9037e7fc89070116037c15b911081bf0cfc0a891110fb636cc51f8e591cca190c47f853f1715022e45e88d108ba39641fc85430409020e00e8901004205b409f808b035a037c48a88c712fe39cc3ed8db30082020a06fc08b01be011c0b681cf11760c1c486836b066e43920e7c16d035a022c1c081cf18421f8442681d102d63e4c47541d186762e420e7c8cf1f2621246d9804110d106b606f804702da092c1a391bd17e6006c8e08e110c0a188c35b86c70e8e0b7c32886a308ae073c0d688c7127e25dc8df894e835b0e8c0d641cf9176243448b91bf121d06b620c88b88117037c0b686e713022484045816d0dce2344023824b068e46f400d91c11c221adc16f8822827f0074480802101be1b9c0e785ad122a037c0b688c70676021409786e713021d64125836f068e2fcc00d816b1c221814311861711c20dac02087e90fde1f4c4048ba9027e25dc43786cd138224fc3288225035a0c2c13681d0839f0074480802101be1b9c0e7891d124207a43c6891e83d305b445d851b0dce24841d18bf302d6181446a902b0081073e00e890102da0e8c0e781e9048a05ac137c8eb0f1a23a2122c16d074607a41b5824504d323343c688ce83d305b45f9816b0c0a) (ReplayFast.packedGroup 6 0x61c8198b350a7613d427586f303820d04125912d00d641640d581910b6a3d0c44a839b096a03cc08181430f4626344aa88cd06c601e20a1c957131e473c0a141c183820ae44b341c18f621902035c24b00d506ae0d587a3130a26341f28954835708a44c74143923e050c46741918322092c32b86a302e210ac0d541918cae0d0412581871c860c1489684f7166a043c39a90591e8505de287850b130d058e13380b30aaa007c02381768267007c2aa817704ce02cc00f80c102c60e541b784cb17e223fc0998463120e143c3d3819d12a5058e060801f0aaa445a094c7b312ba24441f388c281f30d741b1894a803f099c05980f9003e2d0c0948ba3141a0a6a094c267016603e400f8b4306f61c3c1a48120803f007c43780f904ce02cc094886f06f604845f882f3014a3f3c84f89ab1f4d04a65d18047053504160e887ce80931944181401f81f2099c05981290aaa05e413380b3003e029c07c80470209007e07c82670166012400f8129a1da059c150401f8aaa05e417982050aaa04dc1bd82f30682058c023804317e21b5c3ba8b83032207ec275801f1c3a08b409481648093096c07c826701660704024816704ae2e8c14dc6c10535012607c826701661554024855502f203e413380b305e60b6c102c55105d2397c0528659113e028c102875285b703e40e08bf084b703e413380b306f60b4c12d90ed05431b040908ba3053726843d5896a84b703e413380b306f60b4c7cb41fba15a07ec1b49098840b1b6c12d41918dae0c4418f913d112245740c8820484b73e9c052423f879e364a0b1c2ef04b621ec0bc834107163b4c4108191053600440b14223847a285a0ffc227044616cc7b141fba3c642b20c8d15920d103e613380b301f22e8c4e940dd9d2e03744cf41419a5212ec6c640f9828203e425c82670166064c1a0885706f604dc0528fcf041606420a1c33b0a22050a0b1c25b068238dc0c741418282059c0c9414182823e5a031c8fb1172018c477414181f212e413380b306f604dc1a0814102c6215c7218fcf0436064632d857882830d0413380b306f60e2c0e180f90972215c3b085511c863f3c42181410cb6416444783d3112a06441508e6d10de1c7a0a0c31f04b6256a082c105117103e613380b302822e8c5f280f90282010c900826701662e8c00941418282010c4c687ad1315050647f814104ce02cc1bd84ca828303e45798856820b240c0a088ee81f3099c059855511fe010c07c817881ff123408240f986f603e407f8d8f22a62c3a059c07711e200f411f81fb0166155488b89b883f708fc01e88f100ee02cc179855506e60b4c88b817111a607ec36e81ab02060a7c0ff875283f707ec287863b1b6621cc29a8a54816702cc16d42ed8f2e26243bc895885b70e0c42b801310de1554900846305b6096c17681c3049a05c41a58be109ca077435b86950d2e03cc6b68d99051a1cfc4c242db8a6a18ec16d84dd0a1a118437c894e870723a43cb88ec845326744c3877912ad030648287ad120502ce2aa8171016621bc53540b3818202cc09e89d103f6143c3f141fb930e118c2858a5a816712e406080bf06e6049c0d281fb13a202cc08989550f46255a0fdc4b924022c8c5f084e50ac240fc329840d03f616d42e0869716ce01b48f3897312de237c3bc894c818315540b8871f10de0e0c11480c08707118c33284b9024e02cc0898a5b0a1625421b4c56f0ad61caa060c2ed018102ce05f80b319c104ce1a08761034e04ca182c2ed04b645240b8422986e61d841a0852d04e24094182822908190bae474899d133e0d3486e813d10de25f42308955022611ac2bd41dfa1ea43cc876860912ba244446186c303bd0b3e4af84870a16237409885350b02069c4b4894b03be1d5c08987e90fd620a42bd87bf087a15fa15bc7a30f2e25a44b5886f027a257c3bc894a83bf2374749894a83271ae44b287ad12cd048616781de823f26bc3d987ad13ed01de47f8193047e23c41b488f1007a010c2aa8077056e010c90080690aaa1f8c28885570242270c40c8b61023d0ade2a68e4305d625c203bc06900ee010c90087e30a1e142c54682b7161501de2a68e430c8614ec73187ed1b6637bc439807709be103a1b8c23309490da61b4806906e21a4c11985332276266a1b8c04306d2070442b43698086153441f81e700d20d9c29d864d2042398c05681af0466406a17fc8250aed064e11f803d05fe064a181c6a10d46176c30c42ff85fe1e440f388ec85ff010c0e088ea856f0da432582b6832708fc01e8193007a010c90089d085d7149c37283a11bfa040c0b84193940e010c296884703250b36887870b15fa13e4327827f0aee17843a442078a1e142c501419d86c6044c2bd4133833a405c099820709f60b3211fc03d167907f60898d308347143c2858aa6811b08fc485403d807a248c046803d034600f404681fd12621e9c175893483a337c443e408d85fe00f4046892303a224d418187a312650bfe01e808d12460dc449589370a1a11ac29c81670f2e24cc2ac82ff10ea1f4c3564371a402282a11ac2350d5d0d7e2b9916686b7251c3d18944828314440a042658d6609921abc46b156d0cf655887ad155d0c2e4a2879712910c064a4879b128506ee11d823314f100f601e88f28307251c3c88948828311c45c4411b8f5a)) (q (ReplayFast.packedGroup 6 0xaa08dcdaf1755038e31d87e906ce04c409f87ba8157079c1b991c105e20b540f182d904c2077424e8bb08153101c3d9811a80030d8412c8337025e21f404281af04661f6c3f08fe3101e202c273875b0eba0dc410181c9014e02a405581971086000408880e28183192419c409d80420302015c90300430704010802b164222140e0802b03ce23fc0108ba31f562c842f080a50c863f3c2dd816702660d0c12682b50c4e076c16f8895013a22e42888177124a24d412c8de102f624b204ec1eb03da167c0d9802f085202720bdc33704ce05ec7fd85f704f105de19b85110a6a02c40c082b111f62d6c47c4133838200840b388b900422e8c47887e711dd00ae0108ba30382059c133802b240204cc2a88af524020d1c0528fcf0b762e8c0b38069049a0ad4152862b03e609bc0eb8842826715444228509036e14dc2ac88750fa604cc45d88c70faa22f2099c1050f962452015c02b03820ad413382f90382008401582b5049a2824052864f0c863f3c0b38b95058a210c0538227066e144429a8181056207440e289730f4625d2015c0211746216c0e0802102ce0c1a010c1c10aaa008401585a902e100ae0e0802124020654015804311c900ae0ca8267038200840bb81a3240214d401584e50c0a06dc46a81a511c100ae90088b7005604cc5d587d310ea103a0cac267038200840bb81a3240214ec7a784e514ca23fc30281b703f20654749891d12fa1fa4286808921d107e6487894f034b14340448498834701a40fc82b482ef00842aa807302e102468b48a8280433d3c53581c1068a0dcc0be81770a5606940488b350cae40cc1258e110e061d1408784f50b8e0082048c1c103ce0d140bb81a5024e14dc47f809111e202fc4698e630fd202b40d188f4834b3aac17891930d1e0a9a0d1c367026209640898b6f0f7623ba048c1c1017e05dc0f3853711fe0dcc0be8b37024e06940ce809116b6424c70783bb183506760db81870ab221cc6d981b911a505de0e081e70a6e23fc1b9834502fa05dc4578b350cae402c1258e110e061d14087806b0c32115c57c855910e621d46d9884b033a3a4c4a7890f1f26255a0cec8e111d63e4c46a417783820d140bb81a30382079c47f8207081e21cc6d981b911ad05de0ce81c103ce14dc47f8345052a14bc2318176840f3aac178870d23261a3c3a84177840e05dc52d4207840e156443a887710ba1f44471848711aa08cc3f8807f029e03cc25086bf11d50a560db8af90de2296c47588e1101a23520cec1c1017e079c47f8b37054206dc57c8295124a067446b42a1849a2d6c04c806d21e10a560db8af914b6234a0e0c9b103822cf45d18fab014a190c47b87ab065a118c4ab893506b20b8411b80b110720e12149c2490be501262578e870d9201220e6c62f0c3a191a0c8d037062e0644186870b09f2073461186d30ee909e613c911285232abc3d88abc84ef004c4a1414d8a220532138c9430f5a2512132c9430f4e251a114c2290f2e096e4688781131108a646687811309089e46687a3119d056e46888b71182056c45e42058c3208120dcce931e722492035d00b00d606e401042258d1a1d1420642058d421a9432786e283fb228c1da4153890e054a0fdc93504e6247a0fcc373068e07e431582a509d621e420841df9d2624e20edc1e5164102ce059803d11b107662a1829283a3288400e41c7a4060e420e2c625066506de231801c835747a400e41a7868e38420c9c31304e1064638289c8830f47c400e417d8ad628e2059c267016501de133807681df03bc132409181220ab20b1ca5f0215050e1a8919c80df01bc0e381c510a501be69e806f1ac104fe12c8952827b03cc76a41338a2214344d2406b8cae420c035858b02f9048664b8277199101862b5806082071c0414840f99ec6180a03cc02f200101ae32b86a08057268c7a889d8803f418c34d401380d6099c059801315e201e4124802b064e0702009c267016601ac00f8013167901e6387819302420df41a440138aaa2d0c1b789cf02e2076c00990d10e3d01ae00f8267016604cc03c8043020640cc27a806b008e1af40d3813d16c603e409f87ab12ae3a4c3f487d3174e050a09fc0f900f204cc13380b300d6011c08186bd206613d44b4895d122218446ee8ba7118503e603c80430266099c059806b008e040c35e8b63034e007c09e80f9166a1bcc16787ab130e0f844ab413d91d61eac46e406b84ce02cc0998103166a1bcc81984eb09ea195c03c8043003e04f40e089d10682092c0358e11229e416431f810f0d4216d47a1889507c612b40d5413d84ce02cc0998103206613ac59a865706fa1dec03c801f0ece0d34437813d03b237d43ba85b50b86181435b813f02c6061c07c82eb0f620ada0c3c4eb069a1dd41258e110d4608941138295036e02ec446915703b9058e02188fe827f195c02188e111d2235447188e50f62377422c88dd116e0a3412580f3044e07748e68e9c820704cc03c8043003e099c0598103008e0a6c876860902c6061c0ef879f130224844ac813f11a1061e4c8879f12c1058e476879f11b9040e09980790086007c13380b300260e0c451886f17ca058c08182b712cd058e5f283830e4a049c17680dd03fa25520a1c97f123e308446741038496070a03cc13302c604cc00f82670166155487a801313a2) (ReplayFast.packedGroup 6 0x10c4788237009e160487a886f00ee17f44fe853508d61564905887521b220244d390e709ca276c302832f1c99013e035800100d200343d8807313de1e0c2c1826d13aa013c3ea89e680e701ac3d5800d00d2000400989f080d7010c00680690002004c4f2406982a2010c59e406385221ecc19e404f8a1a142c55a40438026010c00083010002010c0398063169a0d5c034804f0aaa01ac8de81ad137e27f447880bf0a6e11fc4f689e913d6279c05883f90d02121c5c08b851f9101ce021807300020c02039c06300d600040f380730ff2118c4868941027222fa039c06b00c6013c0218001007a23c44f689d517ba03044f1404f8086000429d806300d601cc5a68a09009e0d5c2858a5b0ab223c443982471b6647040ef404f80f6018c03591bd0e5a010c000804f088501ee0398a0900c601ac77c8b4d237a054402180010aaa06b447880bf08c611fc056854f0a6213942d3907b12861c2411d840d19d603c48538f4d030202ac05c4073800201ec039806300d605442aa87f902e101ce000807300f701ec0218001128501ee3cd894880e7018c2a78be10d6e0004478863b0fda204c02181bb015a0d9c03591bd0e5a079c47f84630f7a01fc0ee80f3051a110c11a8a7680d70004021827080c7010c00082648087004c021806b2402000403188d9127e02cc29b846b141a059c4868105117d018e03180010615010e009806300d648040008043129224fc4a0879706d611ac286894514b615ec47881130496470449c406b8026018c000818280c70004006807b0026018c8738a6509ca23fc29b860500e62364900846303f224fc1b181130a1a15ea031c10300c60004486806b115e23c2035c00100c6040c0f388ff121a2cdc006853703ea067400680bf054201ea031c00d0002236403d834506e6000408181e702fa23fc03188f1166a195c125900b00d63844381907708ae08947b1810f0c4a251c0c3809d127d018e08180010fba24fc03d8345037a08cc0ca86431c8613ac071840d0e0600340fa80bf015a05f42aa806308c62062031c61909ee13ac1a2807f19c6053c031900108720e241578f410ea5040e000835a80f700347a740638c3211d421b400d80022e8c01e4001801a00043dc400d8002018c03d800d020607f4506811c8207003403d800102060af4272860502521e7c090898082532574090c0890121040e0068f968123143467283db081d003603d80630002069c900814705be010c29b8103237a0bc40d5800d1242243c48a891902ea11ac46a855902ce21d445d87d30121003603d8063028e069c0819201237a06ac17880010a6e155484382df049604845f084e502ce2fac36384570252115c35b804311fe14c419a875f0aaa206c09980f303ba003424b855282670a3413d825912a1048629b8463020a22e204ec5351f26212c0944063813a282400080630f3e04cc152862b05321adc272852904b5018e04e8a0900c604cc152862b05321adc272852911861e044af409d800204843cf809d126d04e629a8104824302740318926813b018c000809d023b24443cf8920813b047404e8001046606bc090879f026640d415e84e515f6010c4c0860511fe11ac04485350a02457a090c1af04660cd408e809d00c600040999035057a1394562804312ba181456a846b024104ce03180010535023e2f3847502b20e6c59d83eb00a2023c73385e522e104760318f96813b00040fe806380f6018c04e821f16b20a9450486b7117a1e04496409d80c601ec000809d026604748de8aa3008624dc49588ff0a7211ac2ac887302ce36cc46b81390de23c32099c0630002027445e890b126e24ac29c814c823b018c000811c80c701ec1a3800104ce018c126821f16b20a9450481430d6e0c641c582290e8e41743218177117104a643a855880c701ec04e8103237a018c2728605008606ac47f88fb08d604a452d816711a904a62358535066a08cc0d781218112186a031c07b020646f4000809d137a22e402180910fb61f7c3e9885f10ea23ec090812f1242245c48c87590a7203dc031412188d6242429c810481231f2c43e8090820700044e940e3939a06340a7409da40201ee00089b880c7121c2028558805706b43fc82390251000609f8001136100868e291b88003038c04e80210aaa00044df81328003027407185511cbe02940b3802104ce15540008fa700560d1c8de8af30da6042c0508ea708fe406469d812100c60aaa015c0e3013a059c0f3855511fe14d401582a908e2233c082891e8003038c04e8fab06e600841338001068e02947e78551026e1d847f78601237202f4081400181c60294321809d1f56059c010855502f60aa44ab893500f6000448f417b92a624c403d80011235038e04e81e71e9e23fc010855501c600ac238817b024e04fc3fc853109ca2d3477c907b017e187c23f889f081a03c437881819a02337c25d8cfa82f700ac04e80e31e9e00841788eab0e1a1114380817b0aaa0caa0bdcbe109ca210405540e3813a079c7a788ff004205ec09f87f917c2139407186c70da6079c09382510302100c3a1840d01e200ea071c09d1e9e1fe40f3812711fe00840718952832b18ec05683670489060611d8241141d038e05f89e111ce044c5b7893101c6246a0bdcf4f013a008409f87f917b904fe2aa81338656)))) (q (q (q (ReplayFast.packedGroup 6 0x3b1a128c099003905960d18164849b092c63681e318e5034606881f71975092e66580d118f5090e0aa864f089500be01784291d1d07e656881f88027004c1208243142109162a38adc847f011415984b68477150c2438113035e12fc6cf4235835e3372119cd1f1ad612ec6ba42299b9643f2033c06700f5089e08980df12ae24943c2890e824b12748fb8124828b0514103804f049a092c112816d11fe23c447787851171089600e8223944e013a103c2070039087e0b6804e840f480448341458826013a06ec127119a007401f801d2402267428e833f12aa3a4c3f487d3028a044c23b872501ba34ac6be80d5123a093468e419b8ea61d440cd86a282f305dc3168dab0bb61ce2059c24d05e60b4c18b90cb009e080c18c82b5166e011c00e862d016605e4103893d0e99081e23b8a271d861a82101c723226222042fc844103371aa40cd41fd8c5e166c3b84089863245d404441fb86a2169472a41f9946208ec50c41f787ae23e20fac46911f107ce22f88f883d30f5447c41e7879e23e20f2c3cb11f1078e1e488f883bf0f1c47c41db87b223e20ebc5cd11f1051e124814680c311d4030417b849205ea081c0e90205043e81a810e835b16dc0d640ed898e03b20c9c31b032500b6016804e839311bc027417b86ea136a0bac82f20ad05ce0b987990f4a2c120b9cb030f262c02091c23111ed048679f880500f504762c78286820f002c08340e98e16079c2a681c902f61c9c81c9037072e190c18c81730a4a157c091803f16f604843808ef501d21bbc3a481751dae3bf412e80bf0de233cc677811d0ed207ec475412383ae05ec2a681730a4a157c2d081e70245075e0bd81d7015623e20ebc17b0a9a05cc292855f078a11f20b9c39703ce05ba090c17b206e0c6c81c87270a9a1c2c0b9851f0afa123477a812083a3115427184508393013c0f382cd08de071e47b89070f52240a0e2cdf514561dc208bc705022d07060d8834306de0ca20b3c167038219ac6858c81018a334a0e0cc831a1a031466a416782ce19c433a8d0f018a335a0ddc66f11f10236041808c836f171402e8a3a8027004c4b241b591f217a41dd91e682a3054403dc07b07ea23e20d9c0111c923ebc20e8adc835f0ecc47c41ad87be3dda0d5c169009d069e5df804e834b013c2a58bbe80d701ac53681f7146500d601a81ec8347152c027419d809e1b9c47b8905032f1e64484419582d6013a0c8c477009d04e61f9813911f1060e8f388f882f7079c62741798c5a11dc76341778c5a030203cc3a7075a01e45df412d89da175a06bc5470f69030e60a908081430284314801c81431394050801d2402030c34d847702f1030e2ed85e101421d5486e86c706220bfa050c04f02f61a2c31480d7031a148c0618ff908de190c0bb81c71e7a064409c819503061dbc2d18751025a05b452485d1014104b608485230abe152c09c812d1436284c1398a2c832b148c2af854b0de90646036817782f618a40c685230abe152c37a86d50d8e05dc820417b8a462fcc272818d114904b64ef89f913f6292c4eb40d7831a148c2af854b0bb61a1c41a812c814305ec050806d18a6325406b8c96831b013c23b801c82f705ec82d418789ca481c7a5817883071b4c30641238e1613e4166868d05ea1d42074c5251e3205a409a85a10a921d842378be1206a1394363847d083e10ac28381dd01d22f8c24b8123032106061be856880cf019c036805107d505fe02b8e46828f07943288564804300841944139a3b204e40a38c7282fb20bc83c417b837a0e8c04289ba82ef179c23c85bd0b76177c2c241338ebe04ca0bace450e9105c6565878d1599059e33a8671190905863178a5682b33bfc0f841518bd605842f8414f829e25a43d08966829f1ebc3d4899c829b239c46e87af11d1050e3198142828f0f3463d4143873a3aa209fcfcd00c504e61ec823e82671d840314129920a23dc3d2890682434124584411f983e2d1a08ec96912761afc4af410f88de148c24685f4820b152418c81b1036a2b3c7e6410387763fa42de848081e3123424a810c81c711bc51e40c188ee1a9205cc08516d902ce1a1824d21b502b62c785950d4900060008a1480e70cec39d406985c640c4031c07300d2018a00ec001003902ae0008b7b00390246048809c8153148c2d3409d86fa3f32048cbb3206102261868f78810f10a47de407b851201ec6cc83d51b0101ee1ec91ee80ef3b242bb407380e601dc3d48793163501de56f878f15cd01ce58c8b1f0f3a2b92035c06b0f1a1e6451a406b94de1e9451b40698f4a1e843c68ae280c7018c3ca879915c1018e57487af1639013e0008900808702b40f4403d813220f431a812a8057233c8b489868027090c111400d86e6003432d8386801b06c4123834302560c8c24d4001801a010c38780130f6600340008276802701a40218001002600ac031903b21da2792015c00d00d2010c2aa82e32076047a009c01300c6013c00680690086000455789e5005600f2031c00d0661013e0068069008600042aa82e300c6047c054834d007a029458b86590cb605fc81f808700ee1dca006c013001a0004027879f1291013e0008043127500360348001001a01ac3d88073009e40cc35e84eb13de0a6487a834d13b627fc6fa808900ef1814048404f80d601a400687b100e6) (ReplayFast.packedGroup 6 0x240c0b6807d00ea0034232891f00361ddc037890880eb06f4027816b00fa240c0b688ff08ca14f403a824108ca05b43bb8e59119e23ac32180850e6501f6481816d0f421e3c00088cd11d2003428e80af08ca2e2448e4075921201f400d807480fb11940b6806e80eb240c3c788cf123e23ac120808506d62f5a037c79511d2233448e80af048202e201bc083011a249a006c0170a92007437d8037002e05bc72c86130b761dec76c800c806f005c0b78e590c2616ec1a1877b003a091c037800d0c0a188401b871880df02ac00b405f83620dd46df8448804324240668fc70f1a266200bc01d169a3e6a006c9090a9200742908001002e112c321805f02de003401086e7028a090c056843107ee23c446981f303b1003600e89090002005c02f816f06862f2438d8e650a92112c1bc876108ee041479e800d085201bc1238ef500da06d2037c38b1fb20aec0f1803700a719f4481400d86860004484801d001a07bc0f880bf0de20e24445805280bf2f2438b8379169a15243b0813521260d3c04c8f5308ee041451281f101d61ba4018810d0546107415f4017803a2d3400081291212005c15a802080a733d44824021800200745a6890512061e8448340179212005c00e85490a420e24010855f1212396430985bb06860dcc000801d08ee17c405f86f100ea041414589051206075c5c6402180020be200bc909003a0004142816f048e06c41a181eb02561114818865b1a861b9c1be85490a42157c21482f900da062443181b480032424000804f003a005c01085a1012218cc14280e911fe0274379816f088a2d0c16f88f511a646c44794021804205b400b809d0122028c00e8b7b020640c4373823901d21684093852111fe004c029916f074212b40f184b300da119c24882170422082c0a4810100be01f2029c06f014a1ea44a988e700a6260a052c95711d6014c4c3406f929623744af8053815e08ea010c16f003a005c04e809101462dec0819031004245bc4d583a109660e24179889903c601b40684021870203a400e88ff002e02743798091014608e42d0802105e64352010c053004221a447188eb02a62362010c36302260082029c8c112a2255c0a9893880433a3488f87e9122e23248478986802f03a447f85a1002e234c08988f4802f00745bd81030de202fc07488ff0b42049c11a40019212013c00b801d02d600045a68ba3038d005e027801d000215441bf813701d214842d08b7b014a3f3432188ff0de61c0c384816b0c42014c4218111111e2c4c03781051fde3bd48248485046203b422b81f900421b7400b875304aa26da010c0bd01b60c24010892681b7008449240bd92460086058802080df00742a88bbe80a700742a88bbf01d2029400e8b7b014e0dfc7e6870900021c0c31086f311fe190c2908551026e3fbc77a9049090a08c422b80218a7a06bc0e888550f7e12f2000c01d0042000405e823900de014a05ec0210002007448f8205123605ac3d4891080df0dfc7e680a50a42154409b80e9047202848c58fef017a4074824402186fe03a400e804f16f602947e6802102fe3bec421402180420dfc0278fcd0e0603a400e88ff014a2dec2908551026e1d84037847701b6109c214841d0a0e05ac0b48013046e233c0b08085035e163c6578fa704a508de1bf8fcd0e062dec074918b01ea2d220b0c8cf133202140d78cc30cea331206dc04f003a01bc23b837f1f9a1c2438180a516f605ac00980db02c2221c11b40db809e0074037816b02d211dc22b802106fe3f3438180a50b4209bc3a080a31e963e9c4ab8969119e24d44cc80b101b509be027801d00de11dc5bd826e80df013c00e85211e310086027801d0a423c640278271014a00740108091040a0dfc7e685210aa204dc3b0827308520e8420e859d0a0e03b40b58843230e01ba139c04f06fe3f340108091014603a4052801d16f63cf4102826e84e30dfc7e680210122028c07480a5003a2dec79e82050b2a09be0b58013046f095c0f140218b4205a400e8767040a0dfc7e68709014a2dec2908551026e03a43b0865f1dea3cf414b816b0c0241240098253004208dc2b181e2846f03a4052801d16f63cf41bf8fcd0e0623fc5a486dd035e356c3b48d588463148437e8b491b5508161bf8fcd0e121c0c373847702d6093c1024021826e0d5401040db825e08dc0428b8901b613843e1842c845f319c0f28d5283c7357c6a981e31aad04c604288c280a7152c09b852d014202947e7918b1fde210c07690488037007402780f500360284481805311ee0954048823080a700740278b4d11de0284481801b045e05ac3bb816d11a6242445c808506d643aa00dc04f00a60b7c0e488f3026246f400d91c102da23f435b88f5237e22e2098c1c90142240c47b827105e9014e00e80f5169a0724050890311de090413788f70262234c0b488b9025e014c7d58230826309bc47b81c9003a2d3447780a11206090407a813100a609c62d082318f3a2422029c8f3046223d45e380530f3a23c4048890884df00745a688ef039223cc0508903068e47040b58777071623d4469890906de22cc478426d8c3a3d2a03bd00700ed099623a801c84c3424c00e424d849a033c0a0c1411b4109366848ce1097633f2125cc150e8a3c1c09c40d184960344126423d91ee08f4477425b80f2)) (q (ReplayFast.packedGroup 6 0x2b65f9804e81534014027409f9d32013a04ec777009d02666ff804e812f151c02740938a3e013a044c549009d020e239804e80d3157c02740638aba013a02fc55b009d0176292804e80b3148c027403d8a42013a018cd5303ee319a015c04f003a199c0e380970c5e18740aa8908804f027c0274025800217c200bc115009d00462b583ac80170984027803d0016009410f834f02d204d4751801105fa005c6f981230061005e0278027007a00941a781b1026a0dd416480eb220e02b410c8181069e06c4013837501d600f488380ad0492005a013c04f043e00440b4834f026a0c843b0831d1dda017a008c04f0a4a0d3c01e914b0016009410f802b05ea013c1a781b1026a009c0d081691dda20bc008813503620dd41a78b9702f607c4310813b0b2a164c034402b809e05a4005803d1d4614941a7914b004a087c0d8813500b2048c1ba8b97034200ac16480eb220e02b4107805d012607c202ec04f015201742bb814b0202039202ec58b0b261d3a015c321105e0b5c051805d00560e7400e405d905e028c3b28bdb01763af43a94059809e05a4005803d1d460d3c47f8025036204d470082330b8606a45f482c8807b00941a78135033e098400e882b013a005a018c8ff02320224119400b84c2013c012800b0006017402c80f101a5002e027800b0a8e009410f834f036205a409a9107007a02b410c8249041e083468b80630062043460980e3024900c6027813502d20d3c10f80250016441c0568249041a151c01e82191a2e018c0d88101006207c40738e370ffa13fc3b1808309a6133c13582c101321d3a073c1b103e200f41248321184a098c01381a103f60396135874c80c7013c01e805f184a098c16381a115de043401881fb00c502b61a781b1025604040b1405f83621ff4194801101dd00f60d885c303520b24389801117fa04ca005c025043e0d3c09a80070016125407380fb01ca017c0d480ad0e2600f2077cbfd00c502b6027854709a5017e02785470b86171426c403d836206a41ba8b9700be05f4099862704920c52015ce010175009600e882b002e013c00e882b007a0094015834f026a1d842a487f7050a03bc319842300ca054201ec03d043e007441580ac813b013c04e8089916a1fda012c04f0056087c1a78525026a04a401288ff0112092417a9163229601440918233186e005a044c04f00560d3c0d8816904520944044413180a2391a012c04f005604a4292854704c2009407884d117fe157a094c04f02d2440208cc8ff024e1c94119402b805600f601e801c805700ac13040bb87e2060a034c7490e2201a204cc58b1005024e4628fb10ea501a671883c1030500ae00e802b1056013c2d0801680cb013c2928135083e0192015c04f026a06c41ba834f172e087c0b482fd005600140018093006204a40f8801d0c6602ec116848900c500ae027821f05fa00741a7882b013201a4095821702320dd409f804f013220ac09a81b106ea0d3c5cb821f0b76135c31087211caa00ac4628ffb00da022c0c14119809e20ac29281350a8e03c4824811907fe1c7432e412b83623fd46e8412985261944313889a824b013c1a78525026a151c0788c1702b1044e63381e71aad0446132818a820b06fc13e40f782e605c456440f3828a0bcc61d820281bf288c0cd40dd86fe00b206dc6e7009d036620e8033057e478205cc5b30be217b442c80a3017103462d7823e819b35ec63a81e51b1902f61178d568173120404e8ef480df15ac0378009077d02ce63e81e71b2902be31783a103fa1b7c2c6859e815b172c00040a58a66249a04bc79d0f2a259a046ce1b1fd23cf44358dd281173cf47f4878a810b368c6ca8f0318f9020e2a38df305a2034a03fcc7d00fb360c0fb8da280eb31f46c181e51b2901ce0f48d8280df15b41d084008093063c77d8424808f099483a404182622442015cd4301320a140a18f9c801b0074027800d007e00740069201120e24243c6804f08260074006804f11fe24242a0814502d611dc0b6802b008e233406e81c300821fa43e98e7316f2247403f862d02ee07b404b9178808f013c0068145003a11dc2908049008e01bc3168177170e05e45ad809723c101be027816d00920074006814502d611dc037836d05e2464c187807305ae0b5424e8125105a3c5433f407388ee2f3c06088810bc2096a037c047009224241b5800d009e23fc2a0814502d605b403780df02260104860890e80df055c3f488a700de22fc46488c1015e145411d8605110101be0ab87e90fa63b54739891701ee2432023c04912120dac00e800d2402013c47f8541028a05ac23b816d06820b4c059804705e6070c18b80d9044e06e40ad8ed50fd2147407987d3114e2c54161829d16f2080c7d786b700fe45cc3b6404992120dac00e800d2402013c47f8541028a05ac23b816d0a421bf427a80490166011c0e18ba5044e04f40ad4049801a013c47f8909028a05b4045801d08ee1bf405780410fd21fb43e98def117213d400e8a1d1b7639cc0dd80f30c86192c0248567121500ae00e9201028a11dc0b68521119e267405780410fd21fb43e98def177e04b4015806f128e0cdc50e81af03e606ec227864309be159c6be891e80df007490080b3174a247c07980728057007490088cf130e00ac5d489470166247a006c04f02d6) (ReplayFast.packedGroup 6 0xa0200fc655003d00962f382650022009c0048b6706d20284012824900a244c470c88b1003d00962f3826516ce028408880470d3a288c2ee863f0ca220bc840800b0d62027c0e08069034605ba004c5e704ca16143a880290b320024840809f00d213dc01291f91ec245840288a22804b00242c285990bce1d4447f826500661b2c012842f00a2011c033817f028200ec06a8cd100e23302033c67f07ba093401d4051828a0bd2012c5e7004a0bd2019c61901f100262f387510b0a028413285730caa051c004869b20c60bd40d3842f051e0f440d18f5c8053179c050826500f60fac8148051026215cc34d81471de2418c0d384f70131009e00885e704ca009c44781270346069c09580290b0a47e4033402986d200a45b340278bce09940138d1911123c7c09c402784ca04b42f387510b0a005c1db802700f64404132815309e600ca013c265025a005c1db85850bce1d440a984f3004e088c8fc8eb3006706541bd82f504fe0a3c1418ed28053223c093809f034601a2008c5e704ca004403b807d005204e403f8033073e007203fc5e704ca2974023403384ca01dc2c2807d0b32027c03481a3002205140b7824f028a166404f806916d23d8417a40298b0a1664132812d07ba00a400b809f11fe01a40d18127017e093401d8145006605ba03ec5e704ca0fac03e85bd0012011c34d824f0c5a007203ec5e704ca0fac03d805100ee16140088a9f0786051475c815301ae382c12782f502be443c36d828302e901de11285e704ca0da45b380770346069c09580b501860eba03bcec3008e09942f3800916ce0da40088743025a382c0b780690066305484080772186093a03bc3af20a212c2019c12d049e0bd45b48ba7016900462f3826522621d44019815300d20da47618b670346037c004816f049e1a6c0048b690022078425580e480df1a542f085db00ee13dc0374075812e3522037c5db0d32055403b404d82d20002024c0010f3a240a007c07b010601bc05d813b001e0644075848d0126025c02483fb07fa107c210804d020e0ee410f8e5d000d01ce129825d0061013605d83bf0b8204347938eeb02ce240a024c5070ebe04cc10f835f020e0efa007c0eb0da212340498f5f01fa21b407f80970106064402685f10176386c007806f0a0e1d944178133032a46d41dc80491c2a0432037cb3f185e07dc5fd400f87f60ff42bb83b9001d011600d8018804b051406040119eb60952004c1450d45001600280110012079c6cd4009801200140598d90802300140f98c78800b0024042800900ea001400e81910be100160028741030e163c2da882f0e8a30cc02f80111ade36946898275003a00040038191001a240c0d9878f053e251a003c01d0322071a002c0250012017c00e8063186a36546198191083a141c00280ef035e23fa002cfa9199a4784002800711fe135477580c51a09001e8f080070b1e12e41658496804b00240428045190a00740c889030c8a0092022c00900ea42140424019801a071a008c0d902390026008838d00fe201404b85b71d5e3e7c71e8011071a01bc031800900321a6487840198be211f403e8438801300442db8eaf1a0a30d471e8805012e01bc0318c7d100a025c25c8f9f1c7a386c2db8c330032032c6a78d2d1ac206b434c8d3d0be211f42c4872d00fa002409b84c31b4e011406887ff0d4e1fcc6d2818504ce1b62037c07300d201bc8ad4073871a01cc63e40778d1e03e403b824e80df017401e8672806700f400e4009800600242728b4d013500460088da300660074008806f1866201471e800323c204dc20e8026806700446c485b71f3e348440284b91c36351c00e803d00de30cc01981910be21cb403e84c31b4e17b40b18c0880fb025c08b83fb03a6028c2bb4033806601cc6bf406f987e30042c78802806700446378c810b1e16dc0198199075500ce01e858f168a30cc4028e3d012e000c1d68137083a01a2008cc7d00fa076c6cd801115da161c2148d05018a3332008c1db1b3630d461980970022024c2468507083a01bc281401195d6386c6a78087199a025c25c8c35186600f420e8507098613146d38d2d0566011440087d901c203146898d0500660044757407d8b9201f20b5c2fd183e0bea089c1131ab905a6483879311ed058e35380d082c31d7c10e877082b7357c6338f031aad00c60188d5e82b305640138aec82b334541d384f1075215ac0cc813882af01b4066c0cd02ae31b40ef8c7281ef01b42da85b30246176c34a8699028a15ac0ac8059012600f403c80f703ea03320acc5b50b66048c2ed869900d2068c0a2816f145e01aa0abc0cd03ce07a46bc4091812217c207cc5770ca203e20aac4ef00d1054e04b80688277123409d4151812e1a5401381a70395052e1278a2281e700f4034404f81e6013a05cc0b9009d05266fc804e82871bec027413f8406013a069c0d3009d04f6136804e827739f40274137848a013a09ac1b7009d04b6096804e80f301e402740d781ae013a095c6fd009d040e081804e821f043c027412994c6013a060c0c1009d02ae055804e824b29a402740918122013a091c481009d046653e804e822b1ca4027410d95de013a084c893009d00fe01f804e8203168402740fb8c26013a077c57d009d03ae192804e81cf042402740e5a40a013a071cbc9009d))) (q (q (ReplayFast.packedGroup 6 0x1adc0828684801b1334263800c802f241400e8029003e2d3402188ff021e00dc0e4875f0356139404a842b00ca005c0ee80f1239a318400a80248037006c482401f920a010c00240178392008c11581dd1cee00ea006c017001a2ca41fd801e80130024010403780120492002c005038d00d60028902806700140a6402f801239e200fc0090a0d00660048068801f002401e819301ce003c213841d02c1003e0368019001e00c4402801f005d00c60028009017601cc1be808a801f001407485f1001d00be002825d04a602f2016c003100a3fa43a840298012050a013c00916f9007e06d8090803700b40244019812602ba00ac00504ad004e00285f0801b002427f8015105d002604b800d002600240d18089003a007c0b74013801202240384009800a025c022400780061d4a002c019000e00240ce80048017004c47b4007803600140c6806d02de068c1bd8029005e011c2c780070ae616e407b800b03fd001e2c7818d0bde0144095800680170014014801b02de0dec017806d031a011c0ae80b7004e23fc2ed85b50b72002c08f80550465009e2c7818d02a201d426a85b5004d00be7cf8e3d00ae0592014c01b02de063403681a3034e00a200dc01b0039009e27e803280370014415801b004e00140c68009044601b4100823d0225006e0d5805d031a069c27a84f7012e009c0048003007201b400d806f0ea2013c09c401b8012000c0c6856f0ae615d47358695086e01e4776801a804f0af400280db00d5006e8b08e8680170bec1bb816a800f000c68a8b310ea5001600e81a5003205bc00e82bd000e0024002806a800f007400c816f031a069c5b48d33049e07cc6ae40058032382c0c6808900d1000e01b8003000a01b409c400580da006c00180370016009c017807f00fa02ec031805f02de0dec0b28035084e10742838007218a00840768004805f002c001803700da0e2401a80bb085243c2013c21f000600dc03680bb006a109c27280068017000c01b806d003600bc10f80bb031a06ac01a8429004e002c8e6820904ae0d3c616402f800600dc03680bb031a00bc0ad8035084e014c042402f8712000c01b806d017600bc03e801b031a00d42138031007e009c109825703aa395201fc07f00fa0634187830d1e4a009a018c037000601b401a80bb005e063417a8101004e095c5a685ce804f02ec213818d004e056a00dc01b0096006c05f8195006e000c00d80351ece02ec018842710fe061c0034031803600d400180370176109c05f8195218a001a00dc18d000600dc03680bb006a10a4878838904aa07e40ad4003807e063400d803700da000c0218031009a0bd40e481030b9d00c612a81f9006101362c3808c8087006c006400380360034081801b007e06341dd847d077a15ac2138003075a43142e7403f806e00fc03d801b00863cf42c3804d085e07cc8ad404d8d36240c0f98d9c808700dc014803f9e7e006e0748225003500de3a2802d0172048c00dc01b1f3500b6050804d0033089400640138f322412008c0110026006473287370e7e1cb4481801d0f4201842f8802b14a6071c12f8149169a00dc0e682531acd00ae04e89068023004400cc90900321e34103878d0032065c396808112d1006600c8902802700fc481801300331e544844013801a004c01f801905ca1ebc4a9401980261cb45298087005a0df443780dd007e05344b0895f124e010c4a54013802600341bc8087025205ba009c03f0026037400c4013801a022422580e30e360de401f873f0e5a021c054812911fe023c173801d0026240c02088c30056073c0c3895f1cba09a42ff8253021217c46af408f801a00fc4a187af1275021e00c803f8e5a00fc0068081803a43d4264403f801a0074396803f00d500863af8a4f1502061c20e808e800b04e403180bb01de005c5278493000a1d4401081870b320712010c00502721d440c6800701f60082002c08101de02ec09c8a4f000a0634481867d02b60e240034081817604e40778a4f000a021c26a818d015a02540b7815d0102332c63d80c51a05023e35585990a0e08745a440818cea240a03fcc3116823c0c607407d985e30347818b3e80ef0634009801d169a001a038c0811205002e12a82571cea002a030c08300c1019e0d1805b01e5018601e815280b7020c0364051834e17b2027c1531fd1011e1f680cc807703c40694039801206340908156806b063423e4033892603e2014c07b02b204e2013c1f9006a08f2012c031007202f200fc2bd00d5004601f801c801302ac0048011028a0bc408891310b2604fa008c01104ca04ac0d1816f011e0072008c01d0012179c05082650446069c03084f7034605bc5b48433002216143a882ef0dde15cc131801f06ea009409c8f1520a9009609a83c300b60b7200fc24f153d004638387111ca600cc0a54009844a00440138009003e0da4012814501420132012c1a70346179c132800916ce044402380df085e009410d82210452092a012c0250052331c0678c8c8053031c06a8cfe804b357465980c919d9007e2f382650022009c0048b6706d204b40508025009e007c08880470bba194474f882f21021ac41d783d3174e05ba00fc0250bce0994008802700122d9c1b4812d0142092400f8e19112a20bc395908120e6027c1d7869b00d212c410a820b09f6) (ReplayFast.packedGroup 3 0x39940eb80131a21001e0018b4d000d0026004800d800200d43ca87a100562422004c0350e5e000c0a7801d00022d341a987950f5e242448881190149001e007811480071cb4000c905003a007c0148003007a006402180f52112000436a90c5027a001c3a6841f0b6a00ba000c03d0032016c00084b9005200b4021803d211200640048b4d008608f400a80bc8003007c00e8b4d120a00a402188ff021e006c4af8017000603d401b845703920164844816f05ee00d449d88c3122201040008077025e0cdc8b485170eb2191408d87db0fc21f7c05380b1112e207478989271296009c1b28259001a209c3a8874d0b92)) (q (ReplayFast.packedGroup 1 0x4c003800f006200443d7810b05ee0052005c003001a002a00cc067001100160068004802f007401e801880130024001800d00650056000800300c2) (ReplayFast.packedGroup 0 0xe8009000600040068019000a005c0418035001624245a6903b01ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26067 : (runProg 6 (evenMask 217) (s26067,get4 s26067 0) p26067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  intro h12 h20 h44 h64 h72 h76 h80 h84 h103 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4057 u12 12) u20 20) u76 76) u84 84)
  have u81 := (R (R (R (R Z4058 u12 12) u20 20) u76 76) u84 84)
  have u33 := (R (R (R (R Z4059 u12 12) u20 20) u76 76) u84 84)
  have u97 := (R (R (R (R Z4060 u12 12) u20 20) u76 76) u84 84)
  have u8 := (R (R (R (R (R Z4735 u12 12) u20 20) u72 72) u76 76) u84 84)
  have u39 := (R (R (R (R (R Z4944 u12 12) u20 20) u76 76) u84 84) u103 103)
  have good : Claims4 f s26067 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3503,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1169,Z5283,Z1169,Z1169⟩,⟨(R (R Z1920 u97 97) u103 103),Z6552,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u8 Z251 8),Z3773,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1336,Z5464,Z1336,Z1336⟩,⟨(R (R Z2081 u72 72) u103 103),Z6869,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u64 Z2858 64)⟩,⟨⟨Z503,(R (R (R (R Z4947 u12 12) u20 20) u76 76) u84 84),Z503,Z503⟩,⟨(R u29 Z1470 29),Z5814,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z7150,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3023⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5028 u12 12) u76 76),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1606,Z6137,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R Z7748 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3254⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1194,(R (R Z5339 u20 20) u84 84),Z1194,Z1194⟩,⟨Z1954,Z6606,Z1954,Z1954⟩,Z2770⟩,⟨⟨(R Z297 u72 72),Z3861,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1358,Z5540,Z1358,Z1358⟩,⟨(R Z2159 u44 44),Z6953,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z2890 u128 128)⟩,⟨⟨Z558,(R (R Z4965 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1495 93),Z5883,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z7357,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3046⟩,⟨⟨Z980,(R (R Z5056 u12 12) u76 76),Z980,Z980⟩,⟨Z1755,(R (R Z6268 u44 44) u108 108),Z1755,Z1755⟩,⟨Z2575,(R (R Z7801 u44 44) u108 108),Z2575,Z2575⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1217 8),(R (R Z5378 u20 20) u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u39 Z1984 39),Z6660,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2786⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4909 u12 12) u76 76),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1394,Z5702,Z1394,Z1394⟩,⟨(R Z2212 u44 44),(R (R Z7002 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2968⟩,⟨⟨(R Z693 u16 16),(R (R Z4985 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z6004 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7549 u44 44) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3080⟩,⟨⟨Z1107,Z5163,Z1107,Z1107⟩,⟨(R Z1815 u97 97),Z6436,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2615 113),Z3335⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨(R u93 Z1292 93),(R (R Z5410 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2038 39),(R (R Z6741 u44 44) u108 108),(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R Z2837 u103 103)⟩,⟨⟨(R u1 Z408 1),(R (R Z4928 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z5748,Z1414,Z1414⟩,⟨(R u45 Z2300 45),(R (R Z7061 u44 44) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2990⟩,⟨⟨(R u80 Z758 80),(R (R Z5006 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R (R Z7668 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1136,Z5231,Z1136,Z1136⟩,⟨Z1851,Z6478,Z1851,Z1851⟩,Z2665,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1177,Z5309,Z1177,Z1177⟩,⟨Z1931,Z6570,Z1931,Z1931⟩,Z2742⟩,⟨⟨(R u8 Z263 8),Z3799,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1343,Z5479,Z1343,Z1343⟩,⟨(R u45 Z2089 45),Z6892,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2869⟩,⟨⟨(R Z507 u76 76),(R (R (R (R Z4951 u12 12) u20 20) u76 76) u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1477 29),Z5849,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R Z7156 u44 44) u108 108),Z2329,Z2329⟩,Z3030⟩,⟨⟨Z927,(R (R Z5041 u12 12) u76 76),Z927,Z927⟩,⟨(R u80 Z1649 80),(R (R Z6142 u44 44) u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2532 49),Z7754,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1198,(R (R Z5359 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1963,Z6616,Z1963,Z1963⟩,Z2774⟩,⟨⟨(R u8 Z303 8),Z3875,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1363,Z5584,Z1363,Z1363⟩,⟨Z2180,(R (R Z6964 u44 44) u108 108),Z2180,Z2180⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z562 u76 76),(R (R Z4969 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1499 93),Z5956,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R (R Z7370 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3050⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5073 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),(R (R Z6374 u44 44) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2579 49),(R (R Z7827 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1231,(R (R Z5383 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u39 Z1994 39),Z6680,(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u39 Z2797 39)⟩,⟨⟨(R u8 Z357 8),(R (R Z4914 u12 12) u76 76),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1401,Z5722,Z1401,Z1401⟩,⟨Z2232,Z7013,Z2232,Z2232⟩,Z2975⟩,⟨⟨(R u80 Z708 80),(R (R Z4990 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1531 93),Z6020,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z7597,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z1116,Z5191,Z1116,Z1116⟩,⟨Z1821,Z6454,Z1821,Z1821⟩,Z2628,Z3352⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3735,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1309,(R (R Z5414 u20 20) u84 84),Z1309,Z1309⟩,⟨(R u8 Z2043 8),(R (R Z6832 u44 44) u108 108),(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2841⟩,⟨⟨(R u65 Z441 65),(R (R Z4934 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5752,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2312 45),(R (R Z7100 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2994⟩,⟨⟨(R u80 Z807 80),(R (R Z5010 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1568 29),Z6088,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7690 u44 44) u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u64 Z3169 64)⟩,⟨⟨Z1142,Z5240,Z1142,Z1142⟩,⟨Z1863,(R (R Z6508 u44 44) u108 108),Z1863,Z1863⟩,Z2675,Z3462⟩⟩⟩,⟨⟨⟨⟨Z35,Z3538,Z35,Z35⟩,⟨Z1181,(R (R Z5316 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1941,Z6580,Z1941,Z1941⟩,Z2754⟩,⟨⟨Z283,Z3816,Z283,Z283⟩,⟨Z1347,Z5504,Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6896,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2876⟩,⟨⟨Z512,(R (R Z4955 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1486 93),Z5865,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z7242,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3034⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5046 u12 12) u76 76),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1727,Z6152,Z1727,Z1727⟩,⟨(R u113 Z2552 113),Z7771,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,(R (R Z5369 u20 20) u84 84),Z1203,Z1203⟩,⟨Z1971,(R (R Z6632 u44 44) u108 108),Z1971,Z1971⟩,Z2778⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3881,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1374,Z5605,Z1374,Z1374⟩,⟨(R Z2185 u108 108),Z6974,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4975 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z5980,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),(R (R Z7381 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3054⟩,⟨⟨(R u93 Z1070 93),Z5100,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z6414,Z1765,Z1765⟩,(R u49 Z2591 49),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5389 u20 20) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u39 Z2000 39),Z6713,(R u39 Z2000 39),(R u39 Z2000 39)⟩,Z2817⟩,⟨⟨(R u8 Z365 8),(R (R Z4920 u12 12) u76 76),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1406,Z5736,Z1406,Z1406⟩,⟨(R Z2237 u108 108),(R (R Z7020 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2982⟩,⟨⟨Z724,(R (R Z4995 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1535 93),Z6036,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),(R (R Z7614 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z1120,(R (R Z5205 u20 20) u84 84),Z1120,Z1120⟩,⟨Z1828,Z6460,Z1828,Z1828⟩,(R Z2650 u20 20),Z3395⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5420,Z1321,Z1321⟩,⟨(R u8 Z2050 8),Z6848,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u64 Z2845 64)⟩,⟨⟨Z455,(R (R (R (R Z4938 u12 12) u20 20) u76 76) u84 84),Z455,Z455⟩,⟨Z1446,Z5784,Z1446,Z1446⟩,⟨(R u109 Z2316 109),Z7114,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2998⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z5017 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1582 93),Z6114,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1146,Z5245,Z1146,Z1146⟩,⟨(R Z1868 u108 108),Z6528,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2679 u84 84),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1186,(R (R Z5329 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1948,Z6592,Z1948,Z1948⟩,Z2763⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨Z1354,Z5508,Z1354,Z1354⟩,⟨Z2136,(R (R Z6925 u44 44) u108 108),Z2136,Z2136⟩,Z2885⟩,⟨⟨Z554,(R (R Z4960 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1490 93),Z5869,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z7334,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3042⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5052 u12 12) u76 76),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1736 u33 33),Z6184,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2556 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1210,(R (R Z5373 u20 20) u84 84),Z1210,Z1210⟩,⟨Z1975,(R (R Z6641 u44 44) u108 108),Z1975,Z1975⟩,Z2782⟩,⟨⟨(R Z347 u72 72),(R (R (R (R Z4905 u12 12) u20 20) u76 76) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1388,Z5634,Z1388,Z1388⟩,⟨Z2189,Z6992,Z2189,Z2189⟩,Z2958⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4979 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),Z5994,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z7533,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3061⟩,⟨⟨(R u93 Z1083 93),Z5147,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,(R (R Z6424 u44 44) u108 108),Z1811,Z1811⟩,(R u113 Z2605 113),Z3320⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R (R Z5402 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),(R (R Z6724 u44 44) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2828⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4924 u12 12) u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1410,Z5744,Z1410,Z1410⟩,⟨Z2241,Z7028,Z2241,Z2241⟩,Z2986⟩,⟨⟨(R Z748 u16 16),(R (R Z5001 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z6064,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7655,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1128,Z5213,Z1128,Z1128⟩,⟨Z1837,(R (R Z6468 u44 44) u108 108),Z1837,Z1837⟩,(R Z2654 u20 20),Z3427⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1328,Z5439,Z1328,Z1328⟩,⟨Z2073,Z6858,Z2073,Z2073⟩,Z2853⟩,⟨⟨Z491,(R (R (R (R Z4942 u12 12) u20 20) u76 76) u84 84),Z491,Z491⟩,⟨(R (R Z1463 u76 76) u84 84),Z5800,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),(R (R Z7130 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3009⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5023 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1592 93),Z6130,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R (R Z7734 u44 44) u108 108),Z2522,Z2522⟩,Z3209⟩,⟨⟨Z1155,Z5268,Z1155,Z1155⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6540,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2708 113),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1170,Z5296,Z1170,Z1170⟩,⟨Z1924,Z6556,Z1924,Z1924⟩,Z2731⟩,⟨⟨(R u8 Z260 8),Z3793,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1337,Z5474,Z1337,Z1337⟩,⟨(R Z2082 u72 72),Z6870,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2859⟩,⟨⟨Z504,(R (R (R (R Z4948 u12 12) u20 20) u76 76) u84 84),Z504,Z504⟩,⟨(R u29 Z1471 29),Z5815,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),(R (R Z7152 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3026⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5038 u12 12) u76 76),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u64 Z1624 64),Z6138,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2528 49),(R (R Z7749 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1195,(R (R Z5342 u20 20) u84 84),Z1195,Z1195⟩,⟨Z1956,Z6608,Z1956,Z1956⟩,Z2771⟩,⟨⟨Z298,Z3866,Z298,Z298⟩,⟨Z1359,Z5552,Z1359,Z1359⟩,⟨Z2170,Z6954,Z2170,Z2170⟩,(R Z2891 u128 128)⟩,⟨⟨(R Z559 u76 76),(R (R Z4966 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1496 93),Z5902,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z7365,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3047⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5058,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1756,Z6354,Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R (R Z7818 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1221 8),(R (R Z5379 u20 20) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u39 Z1987 39),Z6664,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2787⟩,⟨⟨(R Z352 u103 103),(R (R Z4910 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1395,Z5705,Z1395,Z1395⟩,⟨Z2229,Z7003,Z2229,Z2229⟩,Z2969⟩,⟨⟨(R Z694 u16 16),(R (R Z4987 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),Z6008,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7571 u44 44) u108 108),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3082⟩,⟨⟨Z1108,Z5164,Z1108,Z1108⟩,⟨(R (R Z1817 u97 97) u103 103),Z6440,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2616 113),Z3337⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3716,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u93 Z1293 93),(R (R Z5411 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z6799 u44 44) u108 108),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R Z2838 u103 103)⟩,⟨⟨Z429,(R (R Z4930 u12 12) u76 76),Z429,Z429⟩,⟨Z1417,Z5749,Z1417,Z1417⟩,⟨(R u45 Z2303 45),Z7083,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2991⟩,⟨⟨(R u80 Z759 80),(R (R Z5007 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1565 29),Z6080,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),(R (R Z7669 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1137,Z5235,Z1137,Z1137⟩,⟨Z1856,Z6480,Z1856,Z1856⟩,Z2666,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1178,Z5310,Z1178,Z1178⟩,⟨Z1936,Z6572,Z1936,Z1936⟩,Z2748⟩,⟨⟨Z267,Z3800,Z267,Z267⟩,⟨Z1344,Z5480,Z1344,Z1344⟩,⟨(R u45 Z2096 45),Z6893,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2870⟩,⟨⟨(R Z508 u76 76),(R (R Z4952 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1483 29),Z5852,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z7158,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3031⟩,⟨⟨Z928,(R (R Z5043 u12 12) u76 76),Z928,Z928⟩,⟨(R Z1654 u128 128),(R (R Z6144 u44 44) u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2549 113),Z7760,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1199,(R (R Z5360 u20 20) u84 84),Z1199,Z1199⟩,⟨Z1966,Z6620,Z1966,Z1966⟩,Z2775⟩,⟨⟨(R u8 Z306 8),Z3877,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1366,Z5586,Z1366,Z1366⟩,⟨Z2182,Z6965,Z2182,Z2182⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z563 u76 76),(R (R Z4970 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1500,Z5960,Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z7375,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3051⟩,⟨⟨(R Z988 u81 81),(R (R Z5078 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1761 u97 97),Z6404,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2588 49),(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1236,(R (R Z5386 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u39 Z1995 39),Z6692,(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u39 Z2807 39)⟩,⟨⟨(R u8 Z359 8),(R (R Z4917 u12 12) u76 76),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1402,Z5723,Z1402,Z1402⟩,⟨Z2233,(R (R Z7016 u44 44) u108 108),Z2233,Z2233⟩,Z2976⟩,⟨⟨(R u80 Z712 80),(R (R Z4991 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1532 93),Z6024,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z1117,Z5192,Z1117,Z1117⟩,⟨Z1822,Z6456,Z1822,Z1822⟩,Z2642,Z3357⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3737,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1310,(R (R Z5415 u20 20) u84 84),Z1310,Z1310⟩,⟨(R u8 Z2045 8),Z6840,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u64 Z2842 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4935 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5757,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2313 109),Z7110,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2995⟩,⟨⟨(R u80 Z813 80),(R (R Z5011 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1569 29),Z6092,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 Z3173 64)⟩,⟨⟨Z1143,Z5241,Z1143,Z1143⟩,⟨(R Z1865 u108 108),Z6512,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2676 u84 84),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3540,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R (R Z5317 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1943,Z6584,Z1943,Z1943⟩,Z2757⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨Z1348,Z5505,Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6903,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2878⟩,⟨⟨Z531,(R (R Z4956 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1487 93),Z5866,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),(R (R Z7273 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3035⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5047 u12 12) u76 76),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1729,Z6154,Z1729,Z1729⟩,⟨(R u113 Z2553 113),(R (R Z7776 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1204 8),(R (R Z5370 u20 20) u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1972,(R (R Z6634 u44 44) u108 108),Z1972,Z1972⟩,Z2779⟩,⟨⟨(R u39 Z320 39),Z3882,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1380,Z5606,Z1380,Z1380⟩,⟨(R Z2186 u108 108),(R (R Z6975 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4976 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1504 29),Z5984,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R (R Z7505 u44 44) u108 108),Z2382,Z2382⟩,Z3056⟩,⟨⟨(R u93 Z1076 93),Z5144,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1770 39),Z6416,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2602 113),(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1251 u72 72),(R (R Z5399 u20 20) u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u39 Z2001 39),Z6714,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2818⟩,⟨⟨(R u8 Z366 8),(R (R (R (R Z4921 u12 12) u20 20) u76 76) u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1407,Z5737,Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z7022,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2983⟩,⟨⟨(R Z745 u16 16),(R (R Z4998 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1536 93),Z6052,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2433 u103 103),(R (R Z7645 u44 44) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z1121,(R (R Z5206 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1830,Z6462,Z1830,Z1830⟩,(R Z2651 u20 20),Z3397⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,Z5427,Z1322,Z1322⟩,⟨Z2067,(R (R Z6849 u44 44) u108 108),Z2067,Z2067⟩,Z2847⟩,⟨⟨Z459,(R (R (R (R Z4939 u12 12) u20 20) u76 76) u84 84),Z459,Z459⟩,⟨Z1452,Z5786,Z1452,Z1452⟩,⟨(R u109 Z2317 109),Z7115,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2999⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5018 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1583 93),Z6118,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1147,Z5259,Z1147,Z1147⟩,⟨(R Z1869 u108 108),Z6534,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2680 u84 84),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,(R (R Z5330 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1950,Z6596,Z1950,Z1950⟩,Z2764⟩,⟨⟨(R Z294 u72 72),Z3847,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1355,Z5532,Z1355,Z1355⟩,⟨Z2145,Z6946,Z2145,Z2145⟩,(R Z2887 u128 128)⟩,⟨⟨Z555,(R (R Z4962 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1491 93),Z5870,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),(R (R Z7336 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3043⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5053 u12 12) u76 76),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1749,Z6196,Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u8 Z1211 8),(R (R Z5375 u20 20) u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1976,(R (R Z6644 u44 44) u108 108),Z1976,Z1976⟩,Z2783⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4906 u12 12) u76 76),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1390,Z5637,Z1390,Z1390⟩,⟨Z2209,(R (R Z6994 u44 44) u108 108),Z2209,Z2209⟩,Z2959⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4980 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5996,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),(R (R Z7539 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z1091 u81 81),Z5148,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6428,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2612 113),Z3325⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R (R Z5404 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2033 39),Z6725,(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2831⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4925 u12 12) u76 76),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1411,Z5745,Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z7049,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2987⟩,⟨⟨Z750,(R (R Z5002 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1555 29),Z6068,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),Z7657,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z1131,Z5219,Z1131,Z1131⟩,⟨Z1845,Z6470,Z1845,Z1845⟩,Z2659,Z3451⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,Z5445,Z1330,Z1330⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6863 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u64 Z2854 64)⟩,⟨⟨Z492,(R (R (R (R Z4943 u12 12) u20 20) u76 76) u84 84),Z492,Z492⟩,⟨(R (R Z1464 u76 76) u84 84),Z5801,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),Z7137,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3012⟩,⟨⟨Z883,(R (R Z5025 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1593 93),Z6132,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R (R Z7741 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3211⟩,⟨⟨Z1158,Z5276,Z1158,Z1158⟩,⟨(R u109 Z1905 109),(R (R Z6542 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2713 113),Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1172,Z5307,Z1172,Z1172⟩,⟨Z1925,Z6560,Z1925,Z1925⟩,Z2734⟩,⟨⟨(R u8 Z261 8),Z3794,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1341,Z5477,Z1341,Z1341⟩,⟨Z2083,Z6874,Z2083,Z2083⟩,Z2863⟩,⟨⟨Z505,(R (R (R (R Z4949 u12 12) u20 20) u76 76) u84 84),Z505,Z505⟩,⟨(R u29 Z1472 29),Z5816,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),(R (R Z7153 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3028⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5039 u12 12) u76 76),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1627 u16 16),Z6139,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2530 49),(R (R Z7750 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1196,(R (R Z5348 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1960,Z6612,Z1960,Z1960⟩,Z2772⟩,⟨⟨(R Z299 u72 72),Z3868,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1360,Z5558,Z1360,Z1360⟩,⟨Z2171,Z6956,Z2171,Z2171⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z560 u76 76),(R (R Z4967 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1497 93),Z5907,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z7366,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3048⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5064,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1758,Z6362,Z1758,Z1758⟩,⟨(R u49 Z2577 49),(R (R Z7824 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1223 u20 20),(R (R Z5380 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u39 Z1989 39),Z6668,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u39 Z2795 39)⟩,⟨⟨(R u8 Z354 8),(R (R Z4911 u12 12) u76 76),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1396,Z5718,Z1396,Z1396⟩,⟨Z2230,Z7004,Z2230,Z2230⟩,Z2972⟩,⟨⟨(R Z695 u16 16),(R (R Z4988 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),Z6012,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),(R (R Z7590 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3087⟩,⟨⟨Z1111,Z5187,Z1111,Z1111⟩,⟨Z1818,Z6444,Z1818,Z1818⟩,(R u113 Z2617 113),Z3339⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3719,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1304 u81 81),(R (R Z5412 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z6821,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,(R Z2839 u103 103)⟩,⟨⟨(R u65 Z434 65),(R (R Z4931 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1420,Z5750,Z1420,Z1420⟩,⟨(R u45 Z2306 45),(R (R Z7088 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2992⟩,⟨⟨Z776,(R (R Z5008 u12 12) u76 76),Z776,Z776⟩,⟨(R u29 Z1566 29),Z6081,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),(R (R Z7671 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1139,Z5236,Z1139,Z1139⟩,⟨Z1857,Z6488,Z1857,Z1857⟩,Z2668,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1179,Z5311,Z1179,Z1179⟩,⟨Z1937,(R (R Z6574 u44 44) u108 108),Z1937,Z1937⟩,Z2749⟩,⟨⟨Z281,Z3811,Z281,Z281⟩,⟨Z1345,Z5492,Z1345,Z1345⟩,⟨(R u109 Z2110 109),(R (R Z6894 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2872⟩,⟨⟨(R Z509 u76 76),(R (R Z4953 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1484 93),Z5863,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z7159,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3032⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5044 u12 12) u76 76),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R (R Z7769 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,(R (R Z5363 u20 20) u84 84),Z1200,Z1200⟩,⟨Z1967,Z6624,Z1967,Z1967⟩,Z2776⟩,⟨⟨(R u8 Z308 8),Z3879,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1368,Z5601,Z1368,Z1368⟩,⟨(R Z2183 u108 108),Z6966,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u113 Z2928 113)⟩,⟨⟨Z618,(R (R Z4972 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1501 29),Z5964,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),(R (R Z7378 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3052⟩,⟨⟨Z1042,Z5092,Z1042,Z1042⟩,⟨(R Z1762 u97 97),Z6408,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2589 49),(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1242,(R (R Z5387 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u39 Z1998 39),Z6696,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2809⟩,⟨⟨(R u8 Z360 8),(R (R Z4918 u12 12) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1403,Z5724,Z1403,Z1403⟩,⟨Z2235,(R (R Z7017 u44 44) u108 108),Z2235,Z2235⟩,Z2978⟩,⟨⟨(R u80 Z713 80),(R (R Z4992 u12 12) u76 76),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1533 93),Z6030,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),(R (R Z7605 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z1118,(R (R Z5194 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1824,Z6457,Z1824,Z1824⟩,Z2645,Z3392⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3738,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1315,(R (R Z5416 u20 20) u84 84),Z1315,Z1315⟩,⟨(R u8 Z2046 8),(R (R Z6841 u44 44) u108 108),(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2843⟩,⟨⟨(R u65 Z447 65),(R (R Z4936 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,Z5780,Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R (R Z7111 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2996⟩,⟨⟨(R u80 Z819 80),(R (R Z5012 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1580 93),Z6096,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3183⟩,⟨⟨Z1144,Z5243,Z1144,Z1144⟩,⟨(R Z1866 u108 108),Z6516,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2677 u84 84),Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3542,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1183,(R (R Z5322 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1946,Z6586,Z1946,Z1946⟩,Z2759⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨Z1349,Z5506,Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z6905,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2879⟩,⟨⟨(R Z536 u12 12),(R (R Z4957 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1488 93),Z5867,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z7323,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3037⟩,⟨⟨Z936,(R (R Z5049 u12 12) u76 76),Z936,Z936⟩,⟨Z1730,Z6156,Z1730,Z1730⟩,⟨(R u113 Z2554 113),(R (R Z7777 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1205,(R (R Z5371 u20 20) u84 84),Z1205,Z1205⟩,⟨Z1973,(R (R Z6636 u44 44) u108 108),Z1973,Z1973⟩,Z2780⟩,⟨⟨Z340,Z3885,Z340,Z340⟩,⟨Z1381,Z5618,Z1381,Z1381⟩,⟨Z2187,Z6976,Z2187,Z2187⟩,Z2942⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4977 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z5990,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z7524 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3057 64)⟩,⟨⟨(R u93 Z1077 93),Z5145,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1789 u33 33),Z6418,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2603 113),Z3318⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5400 u20 20) u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u39 Z2002 39),Z6719,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2820⟩,⟨⟨(R u8 Z369 8),(R (R Z4922 u12 12) u76 76),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1408,Z5742,Z1408,Z1408⟩,⟨(R Z2239 u108 108),Z7023,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2984⟩,⟨⟨(R Z746 u16 16),(R (R Z4999 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1552,Z6056,Z1552,Z1552⟩,⟨Z2435,Z7652,Z2435,Z2435⟩,Z3105⟩,⟨⟨Z1122,Z5209,Z1122,Z1122⟩,⟨Z1831,Z6464,Z1831,Z1831⟩,(R Z2652 u20 20),Z3399⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,Z5434,Z1323,Z1323⟩,⟨Z2068,(R (R Z6856 u44 44) u108 108),Z2068,Z2068⟩,(R u64 Z2851 64)⟩,⟨⟨Z465,(R (R (R (R Z4940 u12 12) u20 20) u76 76) u84 84),Z465,Z465⟩,⟨(R (R Z1460 u76 76) u84 84),Z5787,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2318 109),(R (R Z7121 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3000⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z5019 u12 12) u76 76),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1590 93),Z6120,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R (R Z7716 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1148,Z5264,Z1148,Z1148⟩,⟨(R Z1870 u108 108),Z6536,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u49 Z2682 49),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,(R (R Z5336 u20 20) u84 84),Z1191,Z1191⟩,⟨Z1951,(R (R Z6602 u44 44) u108 108),Z1951,Z1951⟩,Z2768⟩,⟨⟨(R Z295 u72 72),Z3854,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1356,Z5538,Z1356,Z1356⟩,⟨Z2156,Z6950,Z2156,Z2156⟩,(R Z2888 u128 128)⟩,⟨⟨Z556,(R (R Z4963 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1492 93),Z5871,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z7341,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3044⟩,⟨⟨(R Z962 u17 17),(R (R Z5054 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1750,Z6200,Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R (R Z7799 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1215 8),(R (R Z5376 u20 20) u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u39 Z1978 39),(R (R Z6648 u44 44) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2784⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4907 u12 12) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1391,Z5647,Z1391,Z1391⟩,⟨(R Z2210 u44 44),Z6995,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2962⟩,⟨⟨Z671,(R (R Z4981 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1509 29),Z5998,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7547 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3067⟩,⟨⟨Z1095,Z5158,Z1095,Z1095⟩,⟨(R (R Z1813 u97 97) u103 103),Z6432,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2613 113),Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z5405 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6736,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R Z2834 u103 103)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4926 u12 12) u76 76),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1412,Z5746,Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z7059,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2988⟩,⟨⟨(R u80 Z755 80),(R (R Z5003 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),Z6072,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),(R (R Z7660 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z1133,Z5224,Z1133,Z1133⟩,⟨Z1848,Z6472,Z1848,Z1848⟩,Z2660,Z3452⟩⟩,⟨⟨⟨Z244,Z3764,Z244,Z244⟩,⟨Z1332,Z5454,Z1332,Z1332⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6864 u44 44) u108 108),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u64 Z2855 64)⟩,⟨⟨Z495,(R (R (R (R Z4945 u12 12) u20 20) u76 76) u84 84),Z495,Z495⟩,⟨(R (R Z1465 u76 76) u84 84),Z5808,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),(R (R Z7138 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3015⟩,⟨⟨Z900,(R (R Z5026 u12 12) u76 76),Z900,Z900⟩,⟨(R u93 Z1594 93),Z6134,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z7742,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u64 Z3216 64)⟩,⟨⟨Z1160,Z5278,Z1160,Z1160⟩,⟨(R u109 Z1906 109),(R (R Z6544 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2714 113),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1175,Z5308,Z1175,Z1175⟩,⟨Z1930,Z6564,Z1930,Z1930⟩,Z2736⟩,⟨⟨(R u8 Z262 8),Z3795,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1342,Z5478,Z1342,Z1342⟩,⟨(R u45 Z2084 45),Z6889,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2867⟩,⟨⟨(R Z506 u76 76),(R (R (R (R Z4950 u12 12) u20 20) u76 76) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1474 29),Z5847,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R (R Z7154 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3029⟩,⟨⟨Z926,(R (R Z5040 u12 12) u76 76),Z926,Z926⟩,⟨(R u80 Z1640 80),Z6140,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2531 49),(R (R Z7751 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,(R (R Z5353 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1962,Z6614,Z1962,Z1962⟩,Z2773⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1362,Z5570,Z1362,Z1362⟩,⟨Z2179,Z6962,Z2179,Z2179⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z561 u76 76),(R (R Z4968 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5926 u44 44) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z7368,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3049⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5070,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1759 u97 97),Z6366,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2578 49),(R (R Z7825 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1229,(R (R Z5381 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u39 Z1990 39),Z6676,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2796⟩,⟨⟨(R u8 Z356 8),(R (R Z4912 u12 12) u76 76),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1400,Z5721,Z1400,Z1400⟩,⟨Z2231,(R (R Z7009 u44 44) u108 108),Z2231,Z2231⟩,Z2973⟩,⟨⟨Z696,(R (R Z4989 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1530 93),Z6016,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z7592,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3093⟩,⟨⟨Z1114,Z5190,Z1114,Z1114⟩,⟨Z1819,Z6451,Z1819,Z1819⟩,Z2626,Z3351⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3733,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1307,(R (R Z5413 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2042,(R (R Z6822 u44 44) u108 108),Z2042,Z2042⟩,Z2840⟩,⟨⟨(R u65 Z440 65),(R (R Z4933 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,Z5751,Z1426,Z1426⟩,⟨(R u45 Z2307 45),Z7091,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2993⟩,⟨⟨(R u80 Z806 80),(R (R Z5009 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1567 29),Z6084,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2499 49),Z7676,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3158⟩,⟨⟨Z1140,Z5238,Z1140,Z1140⟩,⟨Z1860,Z6496,Z1860,Z1860⟩,Z2671,Z3460⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3536,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1180,(R (R Z5313 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1940,(R (R Z6576 u44 44) u108 108),Z1940,Z1940⟩,Z2750⟩,⟨⟨Z282,Z3813,Z282,Z282⟩,⟨Z1346,Z5503,Z1346,Z1346⟩,⟨(R u109 Z2115 109),Z6895,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2873⟩,⟨⟨(R Z511 u76 76),(R (R Z4954 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1485 93),Z5864,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z7163,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3033⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5045 u12 12) u76 76),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1723,Z6148,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z7770,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,(R (R Z5368 u20 20) u84 84),Z1201,Z1201⟩,⟨Z1969,(R (R Z6630 u44 44) u108 108),Z1969,Z1969⟩,Z2777⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3880,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1369,Z5604,Z1369,Z1369⟩,⟨(R Z2184 u108 108),Z6973,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4973 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5968,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R (R Z7379 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3053 64)⟩,⟨⟨(R u29 Z1044 29),Z5093,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1763 u97 97),Z6412,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2590 49),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5388 u20 20) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z1999 39),Z6704,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2815⟩,⟨⟨(R u8 Z363 8),(R (R Z4919 u12 12) u76 76),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1404,Z5735,Z1404,Z1404⟩,⟨(R Z2236 u108 108),(R (R Z7019 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2979⟩,⟨⟨Z722,(R (R Z4993 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1534 93),Z6032,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),(R (R Z7613 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z1119,(R (R Z5198 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1825,Z6458,Z1825,Z1825⟩,Z2649,Z3393⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3741,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1316,(R (R Z5417 u20 20) u84 84),Z1316,Z1316⟩,⟨(R u8 Z2048 8),Z6843,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2844⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z4937 u12 12) u20 20) u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1443,Z5783,Z1443,Z1443⟩,⟨(R u109 Z2315 109),Z7113,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2997⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5014 u12 12) u76 76),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1581 93),Z6107,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3202⟩,⟨⟨Z1145,Z5244,Z1145,Z1145⟩,⟨Z1867,Z6520,Z1867,Z1867⟩,(R Z2678 u84 84),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3543,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1184,(R (R Z5323 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1947,Z6588,Z1947,Z1947⟩,Z2762⟩,⟨⟨Z292,Z3829,Z292,Z292⟩,⟨Z1353,Z5507,Z1353,Z1353⟩,⟨(R Z2133 u97 97),Z6909,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2882⟩,⟨⟨Z551,(R (R Z4959 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1489 93),Z5868,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R (R Z7325 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3038⟩,⟨⟨Z954,(R (R Z5051 u12 12) u76 76),Z954,Z954⟩,⟨(R Z1735 u33 33),Z6160,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2555 113),(R (R Z7779 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨(R u8 Z1209 8),(R (R Z5372 u20 20) u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1974,(R (R Z6640 u44 44) u108 108),Z1974,Z1974⟩,Z2781⟩,⟨⟨Z343,(R (R Z4904 u12 12) u76 76),Z343,Z343⟩,⟨Z1383,Z5621,Z1383,Z1383⟩,⟨(R Z2188 u108 108),Z6977,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2946⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4978 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z5992,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7532 u44 44) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R u64 Z3059 64)⟩,⟨⟨(R u93 Z1082 93),Z5146,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z6420,Z1799,Z1799⟩,(R u113 Z2604 113),Z3319⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5401 u20 20) u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2030,Z6723,Z2030,Z2030⟩,Z2822⟩,⟨⟨(R u8 Z372 8),(R (R Z4923 u12 12) u76 76),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1409,Z5743,Z1409,Z1409⟩,⟨(R Z2240 u108 108),Z7027,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2985⟩,⟨⟨(R Z747 u16 16),(R (R Z5000 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z6060,Z1553,Z1553⟩,⟨(R u64 Z2449 64),(R (R Z7653 u44 44) u108 108),(R u64 Z2449 64),(R u64 Z2449 64)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1125,Z5212,Z1125,Z1125⟩,⟨Z1834,(R (R Z6466 u44 44) u108 108),Z1834,Z1834⟩,(R Z2653 u20 20),Z3401⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z5436,Z1327,Z1327⟩,⟨Z2070,Z6857,Z2070,Z2070⟩,Z2852⟩,⟨⟨Z478,(R (R (R (R Z4941 u12 12) u20 20) u76 76) u84 84),Z478,Z478⟩,⟨(R Z1462 u76 76),Z5799,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2319 109),Z7124,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3005⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5022 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),Z6122,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7733,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1154,Z5265,Z1154,Z1154⟩,⟨Z1871,Z6538,Z1871,Z1871⟩,(R u49 Z2687 49),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R (R Z5338 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1953,(R (R Z6604 u44 44) u108 108),Z1953,Z1953⟩,Z2769⟩,⟨⟨(R Z296 u72 72),Z3857,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1357,Z5539,Z1357,Z1357⟩,⟨(R Z2158 u44 44),(R (R Z6952 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2889⟩,⟨⟨Z557,(R (R Z4964 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1493 93),Z5872,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R (R Z7346 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3045⟩,⟨⟨Z979,(R (R Z5055 u12 12) u76 76),Z979,Z979⟩,⟨Z1751,(R (R Z6208 u44 44) u108 108),Z1751,Z1751⟩,⟨Z2574,(R (R Z7800 u44 44) u108 108),Z2574,Z2574⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1216,(R (R Z5377 u20 20) u84 84),Z1216,Z1216⟩,⟨(R u39 Z1983 39),Z6656,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2785⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4908 u12 12) u76 76),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1393,Z5650,Z1393,Z1393⟩,⟨(R Z2211 u44 44),Z6996,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z2965⟩,⟨⟨(R Z692 u16 16),(R (R Z4982 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z6002 u44 44) u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R (R Z7548 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3070 64)⟩,⟨⟨Z1102,Z5162,Z1102,Z1102⟩,⟨(R (R Z1814 u97 97) u103 103),Z6434,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2614 113),Z3333⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨(R u93 Z1287 93),(R (R Z5408 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6740,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R Z2836 u103 103)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4927 u12 12) u76 76),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1413,Z5747,Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z7060,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2989⟩,⟨⟨(R u80 Z756 80),(R (R Z5005 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1557 29),(R (R Z6074 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7667 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1134,Z5225,Z1134,Z1134⟩,⟨Z1850,Z6476,Z1850,Z1850⟩,Z2662,Z3454⟩⟩,⟨⟨⟨Z247,Z3765,Z247,Z247⟩,⟨Z1335,Z5460,Z1335,Z1335⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6866 u44 44) u108 108),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2856⟩,⟨⟨Z502,(R (R (R (R Z4946 u12 12) u20 20) u76 76) u84 84),Z502,Z502⟩,⟨(R u29 Z1469 29),Z5811,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),(R (R Z7145 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3018⟩,⟨⟨Z901,(R (R Z5027 u12 12) u76 76),Z901,Z901⟩,⟨(R u93 Z1595 93),Z6136,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z7743,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3237⟩,⟨⟨Z1167,Z5282,Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z6548,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2719 113),Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26067 ok26067)
