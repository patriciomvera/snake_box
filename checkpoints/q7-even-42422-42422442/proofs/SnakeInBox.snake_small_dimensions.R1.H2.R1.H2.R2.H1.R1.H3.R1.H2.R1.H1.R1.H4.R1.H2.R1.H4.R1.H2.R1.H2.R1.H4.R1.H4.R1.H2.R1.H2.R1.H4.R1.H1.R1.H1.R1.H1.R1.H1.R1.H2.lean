import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956300009) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 123154966773776) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377182341) (lf 7527055295275178770462) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 140746615816200) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 141304358904033) (lf 110510650499207) (lf 110510650499207)) (node (lf 131404458746023) (lf 2031736) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464516) (lf 8855392018564662329398) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905372803273) (lf 7231862349700968775702) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671480971) (lf 3260709) (lf 10671480971) (lf 10671480971)) (node (lf 105015777091751) (lf 112162400469046) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 1130533258909286422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194343) (lf 127555697705016) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269899) (lf 3318163) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 136350717116456) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 138004279394384) (lf 2056413) (lf 2056413)) (node (lf 136905641074869) (lf 1153055658179723332) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 2483101701) (lf 9445854497302812360920) (lf 2483101701) (lf 2483101701)) (node (lf 828755251310133384) (lf 7379454313390888255504) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852101) (lf 9150368779262130241576) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443580645) (lf 118756651761676) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 9482770506746634698944) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 94569274638376) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395921) (lf 9150666036628746534988) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943787) (lf 1153056754604359702) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956873) (lf 3424567) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 139650862661696) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 16845684774) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856913489) (lf 2097232) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12886196368) (lf 3260777) (lf 12886196368) (lf 12886196368)) (node (lf 1135012671898681516) (lf 136351119769646) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369941) (lf 1130538761970434152) (lf 8389369941) (lf 8389369941)) (node (lf 69827109511223) (lf 9076897081329353392216) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 13221666949) (lf 14020088513050675216444) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 7527172381168909221904) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 8855337967672552390696) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 7969669057857863204878) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517816152213) (lf 109962706092076) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1130522262853320712) (lf 16309215443) (lf 16309215443)) (node (lf 110016382146554406048989228) (lf 134151425392676) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283283) (lf 3473729) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614297269) (lf 136353669906516) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769417) (lf 14496784472) (lf 66526963769417) (lf 66526963769417)) (node (lf 140753663525096) (lf 17181818990) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 125906229469349) (lf 3252619) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 112163608428616) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 90169080578056) (lf 1843423) (lf 1843423)) (lf 140204310421687))) (node (node (node (lf 1171591) (lf 14093884496544365527102) (lf 1171591) (lf 1171591)) (node (lf 1062944631225090188) (lf 9298275985030361579536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710789) (lf 7527091336166825705524) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487820872) (lf 17181032462) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 25840603750407) (lf 3457297) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424645268) (lf 131953073193006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 747682759824424974) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127393965) (lf 118758396592166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532435) (lf 3244369) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 92369580261406) (lf 516139) (lf 516139)) (node (lf 1008925627905638600) (lf 1130522266074546232) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 112434676557187077582389332) (lf 9003056044246666379320) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 96218610196615) (lf 3441023) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 139652204838996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401323098192) (lf 130851011411976) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 66528440295513)))) (node (node (node (node (lf 155655) (lf 136905775456441) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 139647641436176) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276696404100) (lf 9371756724247253647390) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876069) (lf 9076842994153359736840) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111941) (lf 141304224751841) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071952929991475342) (lf 94568603549726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 9150503904843137646664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063176) (lf 9076536757075279380502) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11745222791) (lf 3211559) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 131953610063926) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 747687708499165220) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194287) (lf 13153992772) (lf 16175194287) (lf 16175194287))) (node (node (lf 10551960965571011592206) (lf 3473761) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 100067101294636) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 17181139024) (lf 2056415) (lf 2056415)) (node (lf 134705544077493) (lf 1108004263508508752) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483200005) (lf 9445854497302006923448) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468488) (lf 7527046280379342618640) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166948361) (lf 7379508369780556333096) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 882782498147827724) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 105564391079976) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843385361) (lf 138004682096667) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727060930667) (lf 7969741127546529169444) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1543675923) (lf 3277113) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 131954818023496) (lf 35737953558569) (lf 35737953558569)) (node (lf 14967038103) (lf 1044926383417786406) (lf 14967038103) (lf 14967038103)) (node (lf 1657386792662171728) (lf 134154915053656) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 15033958544) (lf 3244397) (lf 15033958544) (lf 15033958544)) (node (lf 4362592287) (lf 117659824472116) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 1130538762775740532) (lf 16980386013) (lf 16980386013)) (node (lf 69826975031351) (lf 1153055660595642472) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1006706695) (lf 141304224653533) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 9150485859658302554128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044953874296242312) (lf 7822338313941447966760) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1908967) (lf 7969732108252646506510) (lf 1908967) (lf 1908967))) (node (node (lf 112711552835717) (lf 3211529) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447573) (lf 131952938975276) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 1130538755527983112) (lf 1744981) (lf 1744981)) (node (lf 139104127639757) (lf 1153022670682914852) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 116560313360530) (lf 3178821) (lf 116560313360530) (lf 116560313360530)) (node (lf 106115288703145) (lf 131955757547606) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691900407449987498056) (lf 15838961772) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16443662547) (lf 7969876246530466807864) (lf 16443662547) (lf 16443662547))) (node (node (lf 1026919682631073957) (lf 3187075) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325167) (lf 136352864600136) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1153011673687425032) (lf 17114587351) (lf 17114587351)) (lf 140204310192311))) (node (node (node (lf 1122313) (lf 9445881521099734106334) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1376296) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 7822320306140008218676) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487591464) (lf 8560262105793049591822) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9961448981879765196810) (lf 3162391) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424767508503) (lf 100067638165556) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771141) (lf 140747891392526) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298240007368015970476) (lf 17181229094) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782210711) (lf 3391829) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 109961766567966) (lf 1548467) (lf 1548467)) (node (lf 1117015867454554312) (lf 107762542051396) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 112434676557187076642734132) (lf 1153055657374416952) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 100617059360903) (lf 1179664) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868503918762827780) (lf 139652339056726) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17248821469) (lf 828737103596027912) (lf 17248821469) (lf 17248821469)) (lf 66528306077753)))) (node (node (node (node (lf 1204357) (lf 141303956283577) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 116557896908816) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646727) (lf 6715389554328785485864) (lf 1646727) (lf 1646727)) (node (lf 7047258149) (lf 78074720927756) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454313395251101828) (lf 141304224555201) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 1958111) (lf 9150666034429723279432) (lf 1958111) (lf 1958111)) (node (lf 9150666052579047833768) (lf 10066984982) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9346855575561) (lf 3391789) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 109964048269376) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1130511269615927332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718439) (lf 135253084520516) (lf 17114718439) (lf 17114718439))) (node (node (lf 12819095703) (lf 3162467) (lf 12819095703) (lf 12819095703)) (node (lf 8389107765) (lf 117659287601196) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 1130537661385048152) (lf 1728667) (lf 1728667)) (node (lf 9150688575524852891828) (lf 140753058463824) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 9463472261) (lf 1040507) (lf 9463472261) (lf 9463472261)) (node (lf 7181033515) (lf 9150368766067990708240) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 9371765736944066543656) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 1098955282677628940) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740152582149) (lf 3285391) (lf 24740152582149) (lf 24740152582149)) (node (lf 64325255864341) (lf 117659019165736) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716465226405969936) (lf 747682759421771784) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722662957) (lf 1153012775078117412) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14161191059) (lf 3391803) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 117661435084876) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348821) (lf 140748629696550) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419363565) (lf 130857453863016) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 55528894341157) (lf 3375473) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341879) (lf 138550679928886) (lf 8523341879) (lf 8523341879)) (node (lf 1135030266232471756) (lf 630578719991365640) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 136905775538359))) (node (node (node (lf 2617368583) (lf 9445872513900345131196) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 9298077826646756917264) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 8855392010868080934952) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 7969741115451901263886) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401546) (lf 3326217) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915996881045) (lf 98967723868206) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 10403020812) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057823949) (lf 1153029267752779812) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836371475) (lf 3293509) (lf 47830836371475) (lf 47830836371475)) (node (lf 1116998273120780468) (lf 131956428636256) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136903762043093) (lf 16375832692) (lf 136903762043093) (lf 136903762043093)) (node (lf 16309182643) (lf 1044936275599687736) (lf 16309182643) (lf 16309182643))) (node (node (lf 1368103) (lf 3416479) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 123158993305676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587295) (lf 8560036922513145774088) (lf 17114587295) (lf 17114587295)) (lf 9372063017957968232630))) (node (node (node (lf 40134926016521) (lf 9408965512754617893054) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049777679) (lf 1490998) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 9371846808334429126708) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404841) (lf 9932767252) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956875) (lf 3326231) (lf 9731956875) (lf 9731956875)) (node (lf 65424633159703) (lf 116560312827956) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 1130504671472320532) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826572574827) (lf 972868784883367974) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 963870386419851410) (lf 3424599) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564851) (lf 138549069316126) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 1130531062973005892) (lf 778323) (lf 778323)) (node (lf 139104664576213) (lf 1062957271447371844) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1035923583082487942) (lf 95667175669776) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 117111747322053) (lf 138555109113976) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 882780299124572168) (lf 876645) (lf 876645)) (lf 13872496543863466164280)))) (node (node (node (node (lf 80273610948740) (lf 141303956185305) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168319113) (lf 139647641436176) (lf 101716168319113) (lf 101716168319113)) (node (lf 1761415) (lf 6641611585233067819048) (lf 1761415) (lf 1761415)) (node (lf 7852564549) (lf 7231862344203410636812) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 141303419248833) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 131951999451166) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 9372081006510169096264) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960235) (lf 1153029266813255702) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851340) (lf 3457327) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653869361651925142) (lf 123158187999296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967054551) (lf 1130537657895387172) (lf 14967054551) (lf 14967054551)) (node (lf 9372026984762366017710) (lf 15838576720) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12953313425) (lf 3424615) (lf 12953313425) (lf 12953313425)) (node (lf 16980123837) (lf 139649520484396) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 140751984877656) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511283) (lf 140753998102608) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 10000375941) (lf 2056427) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 9371765723749927010320) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 9371810772940340330536) (lf 13490495625) (lf 13490495625)) (node (lf 7986815079) (lf 6051198666989325418510) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797121270329483274) (lf 3350935) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 93091568025198314593337364) (lf 139649252048936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 1130511267736879112) (lf 5704933395) (lf 5704933395)) (node (lf 68726792429645) (lf 118758262374436) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242404392) (lf 138552156323916) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 66526963769431) (lf 13154607172) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153054011731837160) (lf 130857722298476) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99517413531813) (lf 3195253) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 117660629778496) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 1153002877594271752) (lf 8523604055) (lf 8523604055)) (lf 136905775440087))) (node (node (node (lf 11208302727) (lf 2089087) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 9150548910053085855760) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 7527082324569524437036) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 118756785979406) (lf 1908841) (lf 1908841))) (node (node (lf 17043571204107) (lf 3162383) (lf 17043571204107) (lf 17043571204107)) (node (lf 9002857885867424759972) (lf 112161863598126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 1130531059214909452) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057627309) (lf 9076843009546522525732) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256777044239291965458) (lf 3391821) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 516157) (lf 139654083887216) (lf 516157) (lf 516157)) (node (lf 123709622493385) (lf 2097307) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727597867093) (lf 8560262128882793775160) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10847144907794660253702) (lf 3539325) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 175926223011896) (lf 123159530176596) (lf 175926223011896) (lf 175926223011896)) (node (lf 12986944728738600517712) (lf 9127460872) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2039929))) (node (node (node (lf 9740205152082650513412) (lf 141304359002305) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 1736788) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 8855337975369133785142) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 17181081620) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938927759) (lf 3490079) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104703966975552176150) (lf 138550545711156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 10403102742) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203907735787) (lf 1153049059096592422) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 3293529) (lf 1269787) (lf 1269787)) (node (lf 1466539) (lf 112161460944936) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 140754334285892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028053) (lf 8707836088069808390212) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31338833174565) (lf 109960827043856) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 7379454321087469649950) (lf 117111478853765) (lf 117111478853765)) (node (lf 1594336947366314084) (lf 1153029265873731592) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141303956300021))))) (node (node (node (node (node (lf 90117) (lf 141303956299993) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 131951059927056) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276964864197) (lf 9150368773764572102686) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1990887) (lf 8560262102494514708488) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111943) (lf 141304358904001) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384938639) (lf 2064508) (lf 131403384938639) (lf 131403384938639)) (node (lf 990904631520952460) (lf 9371846814931498893376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905372803241) (lf 8560027923010472411158) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745222795) (lf 3309861) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1130537656955863062) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 129754720993336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302559) (lf 3375457) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 138549740404776) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 138004682096720) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 1044953867785797712) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630585349) (lf 9445854497302812360888) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468516) (lf 7527028265980833103888) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 9297942731852075089960) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 127552744914956) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 9482770504547611443392) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177462849682) (lf 95668786282536) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62127843418129) (lf 9298122900026426048596) (lf 62127843418129) (lf 62127843418129)) (node (lf 15772246187) (lf 91270471270436) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940489) (lf 3506487) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 112163608428616) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650899) (lf 1130511269750145062) (lf 16577650899) (lf 16577650899)) (node (lf 62129722695761) (lf 127557845188696) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15033680016) (lf 3309929) (lf 15033680016) (lf 15033680016)) (node (lf 1564735) (lf 138550143057966) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 140753058881640) (lf 8389369933) (lf 8389369933)) (node (lf 66528440148023) (lf 1153055659521900632) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13221798021) (lf 14020088513050138345532) (lf 13221798021) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 7822320286348798918672) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502109321) (lf 9150485872852442087464) (lf 119310502109321) (lf 119310502109321)) (node (lf 13208400242012188368934) (lf 6125057700878335901710) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 95117487743109) (lf 3547567) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322573477) (lf 112161729380396) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091627) (lf 135250937036836) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136283269) (lf 3506497) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719529) (lf 138552693194836) (lf 106115288719529) (lf 106115288719529)) (node (lf 103972048137830297584173128) (lf 16846094424) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1990771) (lf 17181868148) (lf 1990771) (lf 1990771))) (node (node (lf 99517413499013) (lf 3424633) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 116561655005256) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 6789140484234552836104) (lf 17114603743) (lf 17114603743)) (lf 135805995245751))) (node (node (node (lf 11208417415) (lf 115457101795695841518534718) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 9372062961325334003728) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 7822239241346715402292) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205487820840) (lf 7969822180245194080270) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 81604190059559036492267526) (lf 3522833) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1499191) (lf 136351119769646) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 10403037198) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298240007368016167116) (lf 127554489745446) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782145171) (lf 3260753) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 95668115193886) (lf 417835) (lf 417835)) (node (lf 1117015867454570708) (lf 1130533261190987832) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 112434676557187077582389300) (lf 9076843020541638803512) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 127005338443943) (lf 3473791) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 131955757547606) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 134149546344456) (lf 15101321433) (lf 15101321433)) (lf 66528440295481)))) (node (node (node (node (lf 1161938600137375748) (lf 136905775325369) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57728185999369) (lf 92368640737296) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276964839556) (lf 7379517371482252951582) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315726437) (lf 1153049057083326472) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 141304224751809) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664260750) (lf 95668115193886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097415308) (lf 9298077857433082495048) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9150666052579048063144) (lf 91269531746326) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745353871) (lf 3227943) (lf 11745353871) (lf 11745353871)) (node (lf 135801968418983) (lf 136351656640566) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003799) (lf 11007123492) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114718443) (lf 118760409858116) (lf 17114718443) (lf 17114718443))) (node (node (lf 10551960982613777399830) (lf 3490145) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 105564659515436) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 1044953871208480856) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513108) (lf 140751984590928) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 4630683653) (lf 9445854496202495295672) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962452104) (lf 8855211853688846254096) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 7822230227550390878248) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 7969876222341210996748) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3195139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 109962437656616) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192721) (lf 138005084799003) (lf 62128917192721) (lf 62128917192721)) (node (lf 68726792478797) (lf 8560036937906308562980) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3422740499) (lf 3309881) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023607) (lf 136352864600136) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577650839) (lf 1130533259983028262) (lf 16577650839) (lf 16577650839)) (node (lf 1657386792662138960) (lf 135254426697816) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1351717) (lf 3162479) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 105565330604086) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 140753864188020) (lf 14832804045) (lf 14832804045)) (node (lf 113038991888536552793096246) (lf 1153056760107286632) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1543577607) (lf 141304224522429) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 9371846788543219826704) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 9298077839840896450600) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 9002749776382260445198) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 3227913) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973625493) (lf 136350985551916) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 140747891343368) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104127639725) (lf 8781532974780047196196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087049461892) (lf 3195205) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184565) (lf 136353804124246) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900407449987481672) (lf 16846258284) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16443662515) (lf 8560172056890246201400) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026915284316102788) (lf 3219847) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 17114325151) (lf 138551887888456) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 91268592222216) (lf 14967038111) (lf 14967038111)) (lf 135805189939383))) (node (node (node (lf 22541129293831) (lf 9445881521099734106302) (lf 22541129293831) (lf 22541129293831)) (node (lf 25841409253391) (lf 1409068) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 8855337974269622157364) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205353373736) (lf 9076770939857856561166) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9961448981879765196806) (lf 3211543) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65424633258023) (lf 105565196386356) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307415701) (lf 1130493676355878932) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298226494919463764140) (lf 8560118003799113007142) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145159) (lf 3424597) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 117658348077086) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 138001863278660) (lf 778333) (lf 778333)) (node (lf 139104933028083) (lf 1153056756886061112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 127005875364007) (lf 86871082516496) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755716) (lf 131956428636256) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17248821465) (lf 7969822176946659196936) (lf 17248821465) (lf 17248821465)) (lf 66528305946681)))) (node (node (node (node (lf 1138823) (lf 136905641238745) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 131951059927056) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503909065) (lf 7084324435803647606824) (lf 15503909065) (lf 15503909065)) (node (lf 7852630117) (lf 6051198665889813790732) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812293645844612) (lf 141303956250849) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691421747) (lf 112160789856286) (lf 3691421747) (lf 3691421747)) (node (lf 1826959) (lf 9298239987019668127816) (lf 1826959) (lf 1826959)) (node (lf 9150666052578913616040) (lf 118757322850326) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361898509) (lf 3457325) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 112163071557696) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384979) (lf 1130522264732368932) (lf 14564384979) (lf 14564384979)) (node (lf 140203773452463) (lf 17181474884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14966579351) (lf 3195235) (lf 14966579351) (lf 14966579351)) (node (lf 8389107757) (lf 131952938975276) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 1130538760896692312) (lf 2056395) (lf 2056395)) (node (lf 9298262528114529304756) (lf 1099008059235991632) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000343173) (lf 2072827) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 7527082309176361648144) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 7379562412976084877352) (lf 57730333745161) (lf 57730333745161)) (node (lf 9003074085041038983332) (lf 140746884251660) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217707533) (lf 3293443) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661720085) (lf 131952670539816) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716473473078755344) (lf 10402988040) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 68727060930637) (lf 101166076067876) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 3473723) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 123158993305676) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 12349300792) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419363561) (lf 134155988795496) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10773348923201055662084) (lf 3408241) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4228243487) (lf 139650191573046) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 78074452492296) (lf 6510338135) (lf 6510338135)) (lf 140204444672231))) (node (node (node (lf 2617434119) (lf 9445872513900345000124) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125901) (lf 7896161305839299887120) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 9371909852132142661672) (lf 13758980235) (lf 13758980235)) (node (lf 2023655) (lf 101164599672846) (lf 2023655) (lf 2023655))) (node (node (lf 918828891447050372) (lf 3178765) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460773) (lf 100067235512366) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 16845471756) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057823917) (lf 8560262117887677497380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836371463) (lf 3342661) (lf 47830836371463) (lf 47830836371463)) (node (lf 1116994424628740264) (lf 138553498501216) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 123709622509769) (lf 16846323828) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056519836713138) (lf 1098979471933440056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30239724216359) (lf 3441021) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 136353133035596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1153012773199069192) (lf 1843297) (lf 1843297)) (lf 9150697582724241866934))) (node (node (node (lf 9740061023700435124228) (lf 141304359002361) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142112669538808283150) (lf 1572928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 7822338320538517733428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 118757188632596) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 87420906365063) (lf 3359007) (lf 87420906365063) (lf 87420906365063)) (node (lf 93694038668630720082395158) (lf 123157382692916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206549) (lf 1130533258775068692) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826572574767) (lf 140748629082150) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870385950048390) (lf 3178841) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 139648580960286) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 1130537660042870852) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 1107993268392165444) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1035927981128999046) (lf 98965710602256) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125907840344261) (lf 139654889193596) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 7969876220142187741192) (lf 942181) (lf 942181)) (lf 13872496543863466033208)))) (node (node (node (node (lf 1089541) (lf 141303956185273) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 7379409277394614468624) (lf 128105521160357) (lf 128105521160357)) (node (lf 1892487) (lf 7084333443002902364200) (lf 1892487) (lf 1892487)) (node (lf 7852564517) (lf 8560027917512914272268) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 9482770506747171700960) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 136350046027806) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 8855392030659290234956) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726091) (lf 972859988790345750) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851336) (lf 3506479) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076626847213796245654) (lf 131954281152576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 1130538757407031332) (lf 122610110881943) (lf 122610110881943)) (node (lf 1974385) (lf 15972810832) (lf 1974385) (lf 1974385))) (node (node (lf 15100797073) (lf 3178857) (lf 15100797073) (lf 15100797073)) (node (lf 12685058221) (lf 98967723868206) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 140754334449752) (lf 6510321741) (lf 6510321741)) (node (lf 66528440377399) (lf 9003056061838852423768) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 11074117765) (lf 2072701) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 7822284257551779889168) (lf 15772016811) (lf 15772016811)) (node (lf 15638143177) (lf 7527172394363048755240) (lf 15638143177) (lf 15638143177)) (node (lf 7047274535) (lf 81373390077966) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270329483268) (lf 3375365) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716973740197) (lf 95669054717996) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 85221278613512) (lf 14430150867) (lf 14430150867)) (node (lf 68726792429613) (lf 127554355527716) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1220629) (lf 3375425) (lf 1220629) (lf 1220629)) (node (lf 11511308769138242388008) (lf 139651667968076) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 66526426882121) (lf 16845930564) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507124990184) (lf 135255768875116) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 95119098552453) (lf 3277173) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 131954281152576) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 82472499068936) (lf 6376054815) (lf 6376054815)) (lf 136905775440055))) (node (node (node (lf 1122439) (lf 14093884496544902529118) (lf 1122439) (lf 1122439)) (node (lf 130304812884109) (lf 9150593946049359642640) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 9150485875051465343020) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 127552879132686) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 25839664226315) (lf 3211535) (lf 25839664226315) (lf 25839664226315)) (node (lf 9002857885867424759956) (lf 116559910174766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771155) (lf 1130533258238197772) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104127590605) (lf 9076870031144286797860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777044238822162438) (lf 3457357) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499763) (lf 138555109113976) (lf 499763) (lf 499763)) (node (lf 136904298930389) (lf 2097403) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727597867061) (lf 9002983986652628320312) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10847144912192706764806) (lf 3359103) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 17248559295) (lf 131955623329876) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348696) (lf 118756383326216) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 66528440393833))) (node (node (node (lf 9740205152083120300038) (lf 141304358969585) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131403384971431) (lf 1753174) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 9150485880549023481910) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388457) (lf 1153040261795479572) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671497359) (lf 3178789) (lf 10671497359) (lf 10671497359)) (node (lf 93696104730989123407757334) (lf 139650057355316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 16845553686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194347) (lf 107764488110136) (lf 16175194347) (lf 16175194347))) (node (node (lf 253979) (lf 3342681) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 116559507521576) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 118757658394704) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 1153040265016705092) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 22542605918217) (lf 112159850332176) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 9150341752166807830558) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 972852292208951304) (lf 1892581) (lf 1892581)) (lf 136905775554793))))) (node (node (node (node (node (lf 155653) (lf 141303956299961) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 136349106503696) (lf 31338833158153) (lf 31338833158153)) (node (lf 954875284611965060) (lf 9371729702649489375262) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990891) (lf 9076770936559321677832) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454789) (lf 141304358772929) (lf 92918464454789) (lf 92918464454789)) (node (lf 855780147877691534) (lf 2080894) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062962225558880396) (lf 7822338331533634011208) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789159081) (lf 8781388851895389683734) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911367) (lf 3326245) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 117659958689846) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587159) (lf 1130538756467507222) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114734831) (lf 135252279214136) (lf 17114734831) (lf 17114734831))) (node (node (lf 34636696838159) (lf 3408225) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150015983770) (lf 139649252048936) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 135250333057104) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 1062968266563715152) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483134469) (lf 9445854497302812229816) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 9150341744470226436112) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 9371729708147047514152) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 130851279847436) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 9482761497348356702400) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 98967321215016) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 2056219) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224444023324234301610) (lf 6789149506826970382372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724123619464) (lf 3178809) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772813353) (lf 116561655005256) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134423) (lf 137999850012710) (lf 14430134423) (lf 14430134423)) (node (lf 13577312605488510992464) (lf 129756868477016) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15033958558) (lf 3342697) (lf 15033958558) (lf 15033958558)) (node (lf 4362592311) (lf 139649654702126) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1130537662727225452) (lf 15101305045) (lf 15101305045)) (node (lf 69826975260759) (lf 1153056759033544792) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 7231862348606289805445) (lf 141304224719085) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532865973856059428) (lf 7896107262643771342864) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595131529) (lf 9298059825442386935848) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 90169483231246) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573461) (lf 116559775957036) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 1130531058946473992) (lf 16309182611) (lf 16309182611)) (node (lf 132507057873101) (lf 17181212708) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 98966046916740) (lf 3522881) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184567) (lf 139652204838996) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691792317210438565960) (lf 15570526312) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986913395) (lf 17181884534) (lf 7986913395) (lf 7986913395))) (node (node (lf 125906229502117) (lf 3449251) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 117661166649416) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 7969732104954111623176) (lf 15101321375) (lf 15101321375)) (lf 140204310323415))) (node (node (node (lf 1237127) (lf 141304358953199) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 9372080975723843518480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140421) (lf 7379562419573154644020) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807456308923179341512744) (lf 7969876223440722624526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961376916589078724614) (lf 3195157) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339772698647) (lf 138550143057966) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007239381) (lf 16845488142) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007368016167084) (lf 134151559610406) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615985488007) (lf 3293521) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 98966650126366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1117012018962530504) (lf 1130537659237564472) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 112434676557187077582258228) (lf 1153049060304551992) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 100616656707719) (lf 3506559) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 136353804124246) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821471) (lf 17180983304) (lf 17248821471) (lf 17248821471)) (lf 66528440164409)))) (node (node (node (node (lf 1106053) (lf 141303956283625) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 94567664025616) (lf 101716168335525) (lf 101716168335525)) (node (lf 1761481) (lf 9371909846634584522782) (lf 1761481) (lf 1761481)) (node (lf 7852597349) (lf 1153055654153191432) (lf 7852597349) (lf 7852597349))) (node (node (lf 756683911430455428) (lf 141304224686305) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664227982) (lf 100066161770526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1958091) (lf 9298113886230101524552) (lf 1958091) (lf 1958091)) (node (lf 8855486620552901755048) (lf 101165136543766) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6420178585566483398790) (lf 3309863) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968418967) (lf 138550679928886) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856315822162) (lf 16845668388) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140203773485231) (lf 130855037943876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10551960982613777399822) (lf 3514795) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 109962706092076) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 1130533263338471512) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513076) (lf 1099005860212703312) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4630814725) (lf 2056315) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 9150359758868735950864) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 7379517376979811090472) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 972854491232206860) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 112161460944936) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078755400) (lf 698140414741495816) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68726792478765) (lf 9002758795676143108132) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 3326265) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 138551887888456) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571222) (lf 1130537658029604902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792527921232) (lf 17181638744) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 29140078370853) (lf 3211631) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 112162400469046) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 140753998405750) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672243) (lf 1153056760509939822) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 2617319431) (lf 139104664527069) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856010252) (lf 8855355968876922372112) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1486246156249423882) (lf 9371864816135868874792) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 16577847527) (lf 9076536752677232869390) (lf 16577847527) (lf 16577847527))) (node (node (lf 918813498284261508) (lf 3260681) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025317) (lf 138550008840236) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 1130484879725854732) (lf 64327403610181) (lf 64327403610181)) (node (lf 130307900154029) (lf 9002893903664964468772) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 116560313360516) (lf 3227973) (lf 116560313360516) (lf 116560313360516)) (node (lf 136901614280873) (lf 138552827412566) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509781) (lf 15973179502) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880275) (lf 1153029269094957112) (lf 16577880275) (lf 16577880275))) (node (node (lf 1026919682362613892) (lf 3375485) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 6789149491433807593480) (lf 2089183) (lf 2089183)) (lf 9372063017957968363734))) (node (node (node (lf 40133315338247) (lf 9445881521099733975230) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026049810471) (lf 1425454) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 9150485879449511854132) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 1153040261392826382) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 87420906365067) (lf 3227927) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424633258007) (lf 109963242962996) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771093) (lf 10403086356) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007367613317292) (lf 1153022670817132582) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 819742003734659206) (lf 3359063) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548443) (lf 131951999451166) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1130522266879852612) (lf 761939) (lf 761939)) (node (lf 136905641320661) (lf 972885277557784644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 819750800968704134) (lf 92368640737296) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11953940565910847266820) (lf 136354475212896) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1153045214564942040) (lf 8560117987306438590472) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 66527500640313)))) (node (node (node (node (lf 1204359) (lf 136905641238713) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 136349106503696) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430052487) (lf 7895981175048344272936) (lf 14430052487) (lf 14430052487)) (node (lf 7315693637) (lf 666609716033650700) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812294115631238) (lf 141303956250817) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3557187603) (lf 116558836432926) (lf 3557187603) (lf 3557187603)) (node (lf 1958031) (lf 9298276015816687157320) (lf 1958031) (lf 1958031)) (node (lf 1925227) (lf 135249997512726) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898505) (lf 3506477) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 116561118134336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415315) (lf 1044925283906158628) (lf 135804250415315) (lf 135804250415315)) (node (lf 16040911023) (lf 14496235600) (lf 16040911023) (lf 16040911023))) (node (node (lf 12819095695) (lf 3228003) (lf 12819095695) (lf 12819095695)) (node (lf 12953559221) (lf 136350985551916) (lf 12953559221) (lf 12953559221)) (node (lf 1663131) (lf 140751984590875) (lf 1663131) (lf 1663131)) (node (lf 9298276040562678857908) (lf 140753326932048) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 11074084997) (lf 2089211) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 7379517363785671557136) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 7527136365566029725736) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 8707836057283482812428) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987297813) (lf 136350717116456) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 16845438984) (lf 1728595) (lf 1728595)) (node (lf 68727060930605) (lf 107763145932836) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161207443) (lf 3506491) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 131955086458956) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882133) (lf 12349038648) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303419347177) (lf 135255500439656) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10773348927599102173188) (lf 3457393) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8523341871) (lf 109964048269376) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 7969633025762309292040) (lf 8523620447) (lf 8523620447)) (lf 140204444672215))) (node (node (node (lf 9597689991) (lf 9445872513899808129212) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 9150539902853831098384) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925323) (lf 9150593959243499175976) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 107761669537806) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891648401540) (lf 3244301) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1130504670935449612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104396091597) (lf 1153040262869221412) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447049751) (lf 3244363) (lf 47832447049751) (lf 47832447049751)) (node (lf 1116998273120780456) (lf 136355548954736) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 136904298930391) (lf 16510050422) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007157) (lf 1107986671322398776) (lf 2007157) (lf 2007157))) (node (node (lf 56628003282983) (lf 3473789) (lf 56628003282983) (lf 56628003282983)) (node (lf 175926223028284) (lf 138552156323916) (lf 175926223028284) (lf 175926223028284)) (node (lf 53332555800657) (lf 101164197019656) (lf 53332555800657) (lf 53332555800657)) (lf 9372063017957162926262))) (node (node (node (lf 9740205138888510980100) (lf 141304359002353) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594852390) (lf 1638472) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114897932) (lf 9371864822732938641460) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 127553281785876) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96216999387271) (lf 3408159) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407855654) (lf 131953475846196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 1130537656821645332) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826438324271) (lf 8560262118987189125158) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963870386419851398) (lf 3211609) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564827) (lf 94569274638376) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 1130538759554515012) (lf 1007711) (lf 1007711)) (node (lf 134706483601589) (lf 140750642348100) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1035927981531652230) (lf 100065222246416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713432342661) (lf 6346436652957855711262) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 8560172030501967134728) (lf 876647) (lf 876647)) (lf 13872496543862660726840)))) (node (node (node (node (lf 872488965) (lf 141303956054201) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 9150296708473952649232) (lf 128104447385737) (lf 128104447385737)) (node (lf 126458200129670) (lf 7379481348182792060968) (lf 126458200129670) (lf 126458200129670)) (node (lf 6778560549) (lf 101164465455116) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 9482770506747171700928) (lf 2885804043) (lf 2885804043)) (node (lf 12282388627) (lf 138549069316126) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 9298113888429124780108) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726059) (lf 140747555340310) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 3391797) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 136352327729216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577667287) (lf 140748495478820) (lf 16577667287) (lf 16577667287)) (node (lf 62129856946281) (lf 16375513168) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15101075615) (lf 3211625) (lf 15101075615) (lf 15101075615)) (node (lf 16980091061) (lf 100067235512366) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 1130533264412213352) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511271) (lf 9076843038133824847960) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 13221601413) (lf 14020088513050675347548) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981860438154) (lf 9150449830861283524624) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14564270217) (lf 7822320299542938452008) (lf 14564270217) (lf 14564270217)) (node (lf 7986864231) (lf 6051207674188580175886) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743115) (lf 3416479) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 137997836746760) (lf 16309199059) (lf 16309199059)) (node (lf 68726792233005) (lf 129753378816036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801122323) (lf 3408193) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719541) (lf 117661971955796) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332425) (lf 1269840) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753663541484) (lf 17181802604) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 125905692598437) (lf 3309941) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 136352327729216) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 1153003977105915912) (lf 8523603999) (lf 8523603999)) (lf 136905775308983))) (node (node (node (lf 10134610055) (lf 14093884496544902529086) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 9150666003643397701648) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 9371765740242601426990) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 129751902421006) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 3244303) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002839869819446395028) (lf 117659421818926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530389) (lf 1130538755796418572) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104127590573) (lf 101166210285606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777044239291965446) (lf 3490125) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 499755) (lf 139654620758136) (lf 499755) (lf 499755)) (node (lf 136903762026697) (lf 1130511270958104632) (lf 136903762026697) (lf 136903762026697)) (node (lf 66528305913909) (lf 9076770962947600744504) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10847144912193109417990) (lf 3383707) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17248559293) (lf 136353669906516) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401457348688) (lf 127552476479496) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 66528440393817))) (node (node (node (lf 9740205152083120300036) (lf 141304358969569) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403384971407) (lf 1835104) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 9298059833138968330294) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899593) (lf 6125057705276382412822) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745239183) (lf 3195173) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 105565330604086) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 85222218137622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192090799) (lf 12348686392) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302683) (lf 3391835) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 117659019165736) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 138003205521488) (lf 1810643) (lf 1810643)) (node (lf 136905641205973) (lf 9076843027138708570180) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 57727112241189) (lf 116557896908816) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 9371702681051725103134) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 1044909887320621064) (lf 1925349) (lf 1925349)) (lf 136905775554777))))) (node (node (node (node (node (lf 90119) (lf 136905775456473) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 138548129792016) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026932878649892996) (lf 7379508364282998194206) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 133056612319460) (lf 1153040260990173192) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 110510650499205) (lf 141304224751857) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 92369580261406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062970472097464460) (lf 8855355999663247949896) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136904835670185) (lf 9002749780780306956310) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671480967) (lf 3162407) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 140747891458070) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203907735727) (lf 17181376568) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52228882882575) (lf 3440993) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 98967589650476) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 138005219033168) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 1098997064119550032) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630618117) (lf 9187586568371679461560) (lf 4630618117) (lf 4630618117)) (node (lf 8560118005452542083208) (lf 9371702673355143708688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 6715425583125804515368) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 17181016076) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3162371) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 100066832859176) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 1269883) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941613) (lf 7231871364596804927524) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3211577) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 117661166649416) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577716439) (lf 1130522264866586662) (lf 16577716439) (lf 16577716439)) (node (lf 1657386792662171752) (lf 130856380121176) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 123158188507280) (lf 3195245) (lf 123158188507280) (lf 123158188507280)) (node (lf 4362592303) (lf 109963242962996) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130537662861443182) (lf 15101305037) (lf 15101305037)) (node (lf 69826975260727) (lf 9076897090125446414440) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1105927) (lf 141304224719069) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 8855337954478412857360) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906121) (lf 9371846801737359360040) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 7231862345302922264590) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 3178761) (lf 112711552868493) (lf 112711552868493)) (node (lf 103916265447589) (lf 117659287601196) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771796639890) (lf 1107970729612066824) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507057873069) (lf 8560118002699601379364) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 116558232961156) (lf 3547567) (lf 116558232961156) (lf 116558232961156)) (node (lf 136901614297257) (lf 123159664394326) (lf 136901614297257) (lf 136901614297257)) (node (lf 12691900403601495457864) (lf 16846225512) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577896691) (lf 882806687403638840) (lf 16577896691) (lf 16577896691))) (node (node (lf 125906229436549) (lf 3506553) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 123158724870216) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 8560027915313891016712) (lf 1827031) (lf 1827031)) (lf 140204310323383))) (node (node (node (lf 1368199) (lf 141304358953151) (lf 1368199) (lf 1368199)) (node (lf 1062952877763625100) (lf 1294366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 7527172400960118521908) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751456828358694338600) (lf 972855590743834638) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961448974183116652550) (lf 3277077) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424767508519) (lf 139649654702126) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237781) (lf 137998239399950) (lf 121510599237781) (lf 121510599237781)) (node (lf 8855504637150434525356) (lf 135251071254566) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118208171532423) (lf 3342673) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 100066161770526) (lf 1564861) (lf 1564861)) (node (lf 1117015867454570696) (lf 1130538758749208632) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434528969722038816768052) (lf 9076897063737167347768) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 127005875314855) (lf 3539327) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565911115726917) (lf 138552827412566) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15101305049) (lf 7231952413996934955016) (lf 15101305049) (lf 15101305049)) (lf 66528306077785)))) (node (node (node (node (lf 1138821) (lf 141303956283609) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 100065222246416) (lf 92919941079177) (lf 92919941079177)) (node (lf 1892553) (lf 9372062969021915398174) (lf 1892553) (lf 1892553)) (node (lf 7047258181) (lf 1153056753664835592) (lf 7047258181) (lf 7047258181))) (node (node (lf 900799099506311300) (lf 141304224686273) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959233624260750) (lf 105563719991326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663119) (lf 9298122893429356281928) (lf 1663119) (lf 1663119)) (node (lf 9150634525732254580904) (lf 107762206408726) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1187857) (lf 3326247) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 139650191573046) (lf 105015642742935) (lf 105015642742935)) (node (lf 12617996333166656897046) (lf 1130504672546062372) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16040943791) (lf 134153572876356) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671546511) (lf 3539297) (lf 10671546511) (lf 10671546511)) (node (lf 4094074925) (lf 112161729380396) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1130534362850115672) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618382004) (lf 1108013059601662032) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 78582687194285503361908741) (lf 1024123) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 3154485291) (lf 9297933711458680799248) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 9150404808059149271080) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547813) (lf 1062926485121794060) (lf 16443547813) (lf 16443547813))) (node (node (lf 42332338626571) (lf 3260675) (lf 42332338626571) (lf 42332338626571)) (node (lf 64325255864357) (lf 116559507521576) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396644407632368042000) (lf 738675560167014408) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727060930661) (lf 9076545771971115532324) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013707411) (lf 3359035) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 139651399532616) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 1130538757541249062) (lf 1777753) (lf 1777753)) (node (lf 132507192107241) (lf 129757942218856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29140078338053) (lf 3285391) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 136351656640566) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 76974940848136) (lf 16980353229) (lf 16980353229)) (node (lf 136905775538391) (lf 1153056760912593012) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1543626759) (lf 9445872513900345131228) (lf 1543626759) (lf 1543626759)) (node (lf 95119232770189) (lf 9150503874056812068880) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679563) (lf 7896161319033439420456) (lf 1679563) (lf 1679563)) (node (lf 1958119) (lf 91268994875406) (lf 1958119) (lf 1958119))) (node (node (lf 7527046280383705464964) (lf 3293449) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025301) (lf 139649520484396) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1130494775330652172) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091621) (lf 9076680879959936892964) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3260741) (lf 1237015) (lf 1237015)) (node (lf 136902151184553) (lf 139652339056726) (lf 136902151184553) (lf 136902151184553)) (node (lf 119311441764553) (lf 16846274670) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880243) (lf 972878680488017976) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026919682631049348) (lf 3391869) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1441187619047702584) (lf 116561923440716) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 7969741112153366380552) (lf 1826975) (lf 1826975)) (lf 9372063017957968363702))) (node (node (node (lf 40133315338245) (lf 9445881521099197104318) (lf 40133315338245) (lf 40133315338245)) (node (lf 61026049810447) (lf 1474612) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 9298059832039456702516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 90169885884436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96216999387275) (lf 3277079) (lf 96216999387275) (lf 96216999387275)) (node (lf 65425170161703) (lf 112162266251316) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007206597) (lf 16845537300) (lf 134705007206597) (lf 134705007206597)) (node (lf 1957999) (lf 1153029267886997542) (lf 1957999) (lf 1957999))) (node (node (lf 963857191810515078) (lf 3408215) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056381) (lf 136350046027806) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1044942876092203076) (lf 761931) (lf 761931)) (node (lf 136905641320629) (lf 1044942872669454404) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1035927981531660455) (lf 94567664025616) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11953940565911115702276) (lf 136355548954736) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 843877) (lf 1153022668803866632) (lf 843877) (lf 843877)) (lf 13872496543863466164312)))) (node (node (node (node (lf 1204363) (lf 136905641107641) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 138548129792016) (lf 128104447402121) (lf 128104447402121)) (node (lf 1892567) (lf 9371720700947792756776) (lf 1892567) (lf 1892567)) (node (lf 7315693605) (lf 90169349013516) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812294115631236) (lf 141303956119745) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12282405043) (lf 117658348077086) (lf 12282405043) (lf 12282405043)) (node (lf 130856783528078) (lf 9372062992111659581512) (lf 130856783528078) (lf 130856783528078)) (node (lf 7449976939) (lf 17181098006) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 3359023) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 117660629778496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 1130534359360454692) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114718383) (lf 15570108496) (lf 17114718383) (lf 17114718383))) (node (node (lf 8191210140077751713934) (lf 3309923) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 138550008840236) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 140751985139800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023543) (lf 140753863868496) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 2056435) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 9150404794865009737744) (lf 15772000427) (lf 15772000427)) (node (lf 15638012101) (lf 9298023796645367906344) (lf 15638012101) (lf 15638012101)) (node (lf 7449944167) (lf 1153040261258608652) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017446539126980612) (lf 3326211) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337380) (lf 138549740404776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 882790748243132424) (lf 5839167571) (lf 5839167571)) (node (lf 62129722466349) (lf 11006509092) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161436819) (lf 3522875) (lf 14161436819) (lf 14161436819)) (node (lf 11511308765289750364200) (lf 136353133035596) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332287348809) (lf 16845832248) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153054011731837160) (lf 17181769832) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10773348927599370608644) (lf 3482023) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8523341855) (lf 116561118134336) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 81372987424776) (lf 6510338079) (lf 6510338079)) (lf 140204444672183))) (node (node (node (lf 10134560903) (lf 9335178535360133824700) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 9371900831738748370960) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663115) (lf 7379508371979579588652) (lf 1663115) (lf 1663115)) (node (lf 1892519) (lf 9530114062) (lf 1892519) (lf 1892519))) (node (node (lf 1171471) (lf 3326221) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 109962840309806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 137998105182220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104396091565) (lf 8781695104366632828964) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10256632915856606773254) (lf 3342667) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1116998273120764072) (lf 138554572243056) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 136903762043081) (lf 16846340214) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329415221) (lf 140749837041720) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10847144912193109426215) (lf 3506557) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 175926223028280) (lf 139651667968076) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 107761266884616) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9372058511608756486326))) (node (node (node (lf 79791760605864921497911300) (lf 141304359002337) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328850567594852366) (lf 1671244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871749) (lf 7379562420672666271798) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803301) (lf 134150351650836) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731956871) (lf 3440927) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 136351522422836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 140747891441684) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13503521126143666995246) (lf 1153040263003439142) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7896026205551422750854) (lf 3277145) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 95668786282536) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 140750642962500) (lf 778267) (lf 778267)) (node (lf 139104933028069) (lf 8560262135479863541828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1384489) (lf 105562780467216) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 6715371534432717832222) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 9076680864566774104072) (lf 942183) (lf 942183)) (lf 13872496542763149099064)))) (node (node (node (node (lf 1409359877) (lf 136904835801273) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160329) (lf 6715371526736136437776) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 8264925063722461151272) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 9395896332) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033287691) (lf 9482770506747171569856) (lf 5033287691) (lf 5033287691)) (node (lf 16308953267) (lf 139648580960286) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192781) (lf 9298167931624653324364) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943819) (lf 1153040261929697302) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956877) (lf 3359031) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 138551351017536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384919) (lf 11141341222) (lf 14564384919) (lf 14564384919)) (node (lf 62129856946257) (lf 16509747280) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15101075601) (lf 3228009) (lf 15101075601) (lf 15101075601)) (node (lf 16980091053) (lf 105564793733166) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 1108013062084804712) (lf 6241820749) (lf 6241820749)) (node (lf 69827109511255) (lf 1153049062452035672) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 11074183301) (lf 14020088513050675347516) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 9371810759746200797200) (lf 1417261) (lf 1417261)) (node (lf 15638012041) (lf 7896107275837910876200) (lf 15638012041) (lf 15638012041)) (node (lf 7449927719) (lf 82472901722126) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025331) (lf 105564659515436) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 972862740790706184) (lf 14295916691) (lf 14295916691)) (node (lf 110016824881924623630630988) (lf 130852890460196) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10182981059645083369476) (lf 3440961) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107974313) (lf 131955623329876) (lf 101717107974313) (lf 101717107974313)) (node (lf 66526963769429) (lf 2056272) (lf 66526963769429) (lf 66526963769429)) (node (lf 140753663541480) (lf 134156391448686) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99517145063557) (lf 3162487) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 138551351017536) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 6125057697579801018376) (lf 15101321431) (lf 15101321431)) (lf 140204310421719))) (node (node (node (lf 11208351879) (lf 14093884496544902398014) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 9298239956233342550032) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162635) (lf 7527172397661583638574) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129453998121) (lf 134149948997646) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603750411) (lf 3293455) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 123156980039726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 698140415144149006) (lf 134704470319301) (lf 134704470319301)) (node (lf 130307497500845) (lf 11140726822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488019) (lf 3211601) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 139654889193596) (lf 516147) (lf 516147)) (node (lf 136904298930377) (lf 138001057972280) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727329169461) (lf 1153040264211398712) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100617059377319) (lf 3408255) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559289) (lf 138552693194836) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457315920) (lf 129751499767816) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 66528440393785))) (node (node (node (lf 92918464454791) (lf 141304358969537) (lf 92918464454791) (lf 92918464454791)) (node (lf 105015105872015) (lf 1966192) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 9371846809433940754486) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899561) (lf 90170020102166) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96217938911371) (lf 3227941) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669491) (lf 109963377180726) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 137998776270870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203907735783) (lf 118759604551736) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269907) (lf 3490139) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 131952670539816) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 127553751547984) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 1153049061109858372) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31338833174537) (lf 117657408552976) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840311429) (lf 6715398556030482104350) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 1107960283043332104) (lf 1990885) (lf 1990885)) (lf 136905775554745))))))
set_option maxRecDepth 524288 in
private def p40121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43286fc0a1019d437641a8833113d436e3a782a28fab1d1c3c847d18fa2180c3ea50d99e323c6c38e8f16a1af211486850d58caa07d2869c3bb2039434678e8f170fce3c52867c5a50b4e102a49bc9e706ca251c49b50cd85ee2784490c9c51241432e3d1879f161d432612f8267046a0332863c4d115e1431605080cca1870604066506b897a1d4a4dcc9cb137141a6834906a9f4308d400c4f6785ce076a7aecf670fd21f9c7ae4f679ece1fb47d050c1920226ee4d789baa17f0a5c1c24f598fbe1f747ac50bd8082051a85dc6510c0d42e60ed90b79f9a231a85ac1350a2e131a47ec07711fa42ce4e588c8a1633f344cd496593022592857c233050933d66b282ad19e925ae4e2896a936720bc4d950ad888642ae01b8408a153181c41b874d0b2d429e322868aa14b0d9449d89dd125d273e1d383d0917b273c45e89850bb5270e4e987f3117f22fc4e150a3871a20fa41ec59d107942862c18595090520fe417883ea13f015c047483d905e20f284ec9ff13ea05544f55099906e426284dc60f08460faa84cc7490b2d425e1568611005206d284ac60f084e199a849c337120e272449250918466029c086508f8f0e214a846c12d028d03562e883cb10dd0346068800f01a941ee83d85daa11716ac1f88482a11320d42e487c910d9421e3408740a10b0efc41a87ad10fe21b27aac3a71ea9420e3c187710c0d4206418879f10b541fe1c986bd108541f62ee907b87aa41de4c5898d1285215641a83bf0b862214436864d073216a442a856f8d32052223ac5c320ed11c6238856f08e941e62d186b3136541de41a888520eb0efc43750738a2225c447b50718b5e21520a6c45510721734385886f06e61a920a4c83310a621543a386270c0d025e0a480110299025604b800d012922b602084049157002c45688aaa0df1774430906d9f6e260a458c52b116141ae7918f010fca3cd2834d0691dfe1f8c79550698fda1f847825067879221c2832c6230805418e31282110d194186181821503e5417e30881b2a07f0f14435406b80d6045c0258e909253147420e44ef89be13bc2cb48b1862640fa454c925125222a445889bf13421eac2f9866680d7045c026806b1dbd40f6000903ca0bb0a7c1c2505b8b56121a82cc781104d412e14b831692ef063c4bb810c9eab0e341ea484b90963d3c7a887e11ea9212e4258f830fca3e3a425c7ed0fc63e22036d041124d01ae32b811700d601b40878049008e395c0c790591e12412c1818313061e3bf478f884b083a2aac24a84930a3e077c78d88711e2a2b5c59787e50de62cac59481a71e41212e0c78437086a212c086840d12ef005c0b7484b9e2a0c0c77e8f170fda0c241878313031e34f469f828304f2077c1c28ab5109620a40d3c893112a069a2a3c8b112ee151a82cc1170092395c0c78d3d1a7e043c0239059202204341878309014e0e140d083dd1e4141661f181170092395c0c78d3d1a7e01ac036810f00d2011c141827904fe412c181831303be0c2477e8f1f070a2aac425905908761cfc1ee85eb034d416678a84490fca1a0455a484b831e34f469f848f09261034438816f026a165c79083dd0bd2212c450504b822e01b402480472095415e096817290e320d44385055935e24a2829c0430031414625d8596a09f18a423d840aa09b16ac2cb504b9cae063c0ba89bd881a29d2472c9cb11c926ae4e489aa916b22d44de50498a4a165a823c6310086101a822c98112a1410e0c7816d002e04327fcc7e31ff141064e588fca07f1d1c3e9490586462a92097c12f070922e645c890481570604055503d8c1e199c7fb83eca00726bc4bb48f3a00623ca81dc64f0cae0a1a81cc5a7203140de161862f0e961e4a81ac1bb0031408681088f2a0671bbc14548c591e62314818c9830bb940be31586e6a05b20d40fa86510caa21c2815c65503e540a6099816ca04f04b40b650258e2e408e085828aa04327744c1501f82164076119828aa03716ac27c5019889e120a80bc19d14cd405680285dca02720d42e6871710dd404632b81f491ab270446a48e7935e239a4d4c9c11351403e3a3878aa01b169c241500b90662152804c9cb1295401e32b81f292db27744b6491193a22442802cfc11309400e4ee89cc92e322fc4b8500192a226044814fff872e3fa27fec68708913fee4a589cb12e921ae41a886a9ff3000430783eb0cce3fde4a589cb13393fd63ad839110813fce34c86e493b7276c3944ff184660a1a7f7c6210f1a180c34446938bf61f3a271c4e30b2d1a4634885fb0d253fb639589db93b627744d849b5876e302a460c8c113693fae7db89cc9fd308cc1314fe788a6165a7f2c833073e1b8442b4fe38cba1caa7f0cfd107a13f7e0dc839b04b924764e8891c9fbb14d425b84d69fb712dc2884fd985763f4a7ebc6b504913f5614b8fd384660e6c1c24fd19f8224f21b1c36305ed3f3e31684089f9b27244834fcb87b20f5a7e4c9e7128b0f44461c8c31289264645489910bf124664db89189f8f09dc4d8891793ba245a7e2c12d00313f0e25d84fa93671ca442189b31f8327444e74fbf82f60ea41ea818d1f7b24ec7ddc9dd11e53ee64f288f9931a23e27dbc9dd13b53ed61cd825e9f670f541ecc9db13ba24ea1ebc3d906b20f5a2f0c4510901177e2f0856b0bbd3ec6352837f0b2d) (ReplayFast.packedGroup 6 0x2342459c9811165256e4c0897891bf260446f4959936e256a470c9b711c1190e4e286429267274449948af93a222ba4abc9d112b1247e4ee891e92632704498495593822582453c9c9114d190e4cc86428bf3265c2fc4935932a17e22bcc97f0af124ce4be8578889b255c226493192aa11321b2c93506c922ee4998364915f24c41b2402f917600ba005c8af0015229e453800a916722cc00548b7916e002a8a0c8450c4e4502835c6050dc9185e41b906a804b185c0125107906a441a880c5c3220141c64199070a12f081c84b5075906a41d2831c64b20c504e60bf81388ea720dc3a94869906a21a2436c83510d921be41a886e8d4b20e435248539066214a428c83310a1213e419884e832f05f40cb48579066215a815c0632055419e2e69066935b194c4d6506180c64182844c3c52111035641a80d4a023019c8084fe58b5e3f92906c37906e60c5a905c4f32119482646c894881db03b400c51dd884e4772903c2132365481629592038ca6476e183910c84cf18ec8ed81da84c309841b58266a40315fc24b51ff8e121cea8f5c57906ca47ac4bf51d3884e474a8fec0370872024a8fdc09b01cd47e6384873ea3ef00ac8e951f5828a47ce00b80caa3e318e48ed912ca3df10f428e831ca3db1a64371517b8c5245ea7eac3c11fa947ae4c68934a3cb04b48f251e980b2084c8ad51e790ca1f428e4c201239147961898172a3c7114c24342fd85fa0e128f0c44f090d471632691c4a16342c433251df8d32181a8eec02b212a3fdc8e951dba162199a815c313205523c6478815aa3b319540f749a5903a26928ebc4d523ab26144b4c9d112d145863ff9160a2ab18b48aa8845099243c4152813ea3a7183c89b51d18caa0c1488651cf88aa1b8a8e6d0990b2e04d426350f78262165a278c4f121ed472e2468596a39318ec8c151c7873a0e128e2c8650f99470e0888076a383018c18990d4a37f189c8aa51bd803e01e28ddc103003146e62758564a36f0c1480351b5859e0f7c1ab51b38606401a483c9c9120e443a8b0c7470c5a45828adc65522b5419e38b9066a2ef42cc03c45278a4e45da88ac0652229137626e85969397124c2cb49ad80ca14ac20e49938dee17e44d689cb132546c62d584faa35f0104204840709e246a2837c5b520dd46b629e8b40a3570ac43ef9092934f272c4d351a9889e165a8d3c61909a61d9a849c1ff05ce424c03e48d9939223628d2c033012526be31189aea347063c0b751a18242023a8a6c0fd012926be275914c925f2774497836491df23bc4d788cca33f19fc303515d8c9245728cec1292337133c015813ea33317042f651978e8e1f328cac61f0d321cbc37351938066023a8c8d11701cd463e3de831aa31b13b42b445018066023227ec4fd0afa1402478c8f1127225ea8c5c6470d15462601881230119461e0188123011d4596222916491d3272447451858bde460e17281daa2f700f48bd42c9860e0d5215ec2c9057a0e128c0c44f092d252e4a584cf139625d42a5517f8252056a88ac649087644528bec61f007a10dc8bdc47f080d45e623e84790b2d4576311915ca2ef148c2cb51758b8e165a8b9c5e30acd24a6323843b125145c601c80cca2df272c4a5913ca2db1eb4303516b8e960e12185c30b06220e128b4c4370d1925464e589930bf11d8601184cd227a1d8445ac8b512a126fe4e489bea2cf192421b91658c461a3a8b1d0b300e9458627a82cf0f21457e002815a9ecf013403ec6411ecd01ee03d800100f9457621b8688a2b70c140f9515980460fb28abd13f0dc545563a388450f15454e11d8384a16742cc4a55151804644f2423c4f3108e1e2a8a7c64105e2076a8a6c041229941863259060a29b1104204514b85ca42e403d5149807242324d2c5eb0acd243e4d2890ea28f003431684e9081145161138aaaa287161c240451b8c0a1c6228bc51b0a2e165a8a0c6e5227f18143c5513d8c3213341f650ab887242aa89dc4bb0a5944e63a3862d0c0d44de26783eca26b15a42068562a26718b427490aca263008c03c512f80724312896c2f1221d269649c89a50cc544ae0c990eca25301e4467c981119d449e02b8092863b194c02d841c86370c6c1b8831ca24b1884409868ea247188440a868ea2431e2c14d86eca23f00d488ec05b0125446e0b98171002203ec047511985ce08040ed90b10cd1038e0719117921623764e088dca22b147c20e5113802200340b65111801a05ba887c63b00a6076a886c7470ffe1f4a170c1bf02860b76170836905b9442e0bd88310b6a0edc42f8fb90315401e0339006a213172c29651078b9a1c1443450138792404a0bac5810af60f14436417182ea00540b85105865e388a881c3a90b6e41ea712c325065e2bf2711caf7066a2baa3cac12d02891e3e7118e1f0e423892376c7950bfe1e3a374c6ed0bfa1ba2880c36f06ce21dc43750ff905e168c059907f0d7a092487ec9d5122726dc48950fb845e09da87cc631039d43de2708596a1eb028406550f38e8e1e32878c7470c5a1e32877c15f02660b7c1a850e787860f1c0fa4f8d87820c527a9cf5321ce3e347c150ed825a05ba875c5fb21d317f438c50e79ea63d427c6c7eb1f19439626285969f0f18a47f94025804a09040d94f539ea63e1c3f48f4e9ea71fb43f38f52a1c704b40a550e18142)) (q (ReplayFast.packedGroup 6 0x3b2c17488a90671069e227922681d73adc07586ef03a234346858e7f1d8a427450289ff13d6077c2848ecb0a0e06144f887b71412216c4f189e71232230c13a822d06ba0c2c1ea83dd13ed03ae75d8ebf1d8a1c8450281a7140503968739242819f07dc75b80cf24223aec75a8d0d1a16183c072848d0922384c761863923ba4254737899d025a03ac8a489b91d8205142648745054a1d9a072d12b1d7e39bc31b91dc819f07dc32b8eb7019e384c0728eba81d7482c27191cc81cb03ac876812d0306006404c8eb51d8618e484a899d1336402446c8ea701ca464470b4e138cae12442468313238205cc140827b0e2e05fc09981350fa21f5c41b8747070a165c41583dd0bd206a2075ceb5249218e476140cfa2563aec75b8edb03ea05cc0b88269078e0a2c00b8183032608cc24b844f019e3ad4709894911b203a6075800701d13b6e0fb83131d6a492431b86391db549268ee8e6e8f5714243d5524789ea102a922c6010dc5490e2e78196a4831a8491fc0a3047948f63f687e11d6647a4761523b9fee1982483c9071c8948e65aa8539169148de3c084f6a46b20047624ecd87be06a2483cea3120e0c7475b841f087a10fc02d843923123ae490880511d763ad470b863b1d4e11a44a689551d9a1f843f38e4709613b362348ebb1d4e2534804899d12aa425487f8ec507be3b342579233830648c62e981a4a45f191430f872f0d1548b630f868aa407119c84d51f7899e0fa28f3c6210c8e1fec34551c9889e1202886c3c507093b3e2e981a29d9b026c8fb8ea69d5f015c0464ead8b52213a740c2cf10220d5a73ec60b0e461982726c3d910c1392e02991c89c2725847094e4991d2055a4a5c94b12c1384e7538e129c73183c8f84907863a10fc75d8eb7063a088c71c8e49083e10f421c8ea31d7207dc3f087e71c8e18ec75a8ec31d824794329910d13360b8c4834e4983ee107c21e84391c8a3a8c027863b1d723ad4307909523e2099c4cd8ec305c63f340ec82711d7e3b1471ec80523cd38e675b831d044638f471c4e438a7227fa71ec08303ee107c21e84391cfa390c71e8e490fc21f9c72692031c9539f673e8ea90fc21f9c75792031d59390e75c863b00a21f843f38e430c1e391c332899d133640247e68961245a076a723c7211d7e3b0c76091ab1d89390e7408ecf24063b3271cc223010602240fb841f087a10e49178e3d1c863924723863b0c1e477471c812d20ae0b8c19f82670296132481e522f83ee3a8c75c8eb50c76014430791dd04ce48b61718e7f20ae39ba915c1511155487e1748509160946ae3a387f92389464681e84c92291452e2d38480a20b2584267894f2012400c4ce854b095619a2849c9fb1d0f113c845431d9d0e0c7276cc14102713b5e30687e90ccd3a9e013914a98bf0ee41f083690629269630c83ec863b486418e8e44921f13ac204431d921e317c18e8ea71cfe2c9c55590ff1d9626947624ecb9d7214247614ea79d6e243c02d91bf083a18d40fb8ea7021e048c8824ea780b6023c018921113f13a262e783c3032d243e722890f1d0f01648474e85806e3a0e31184069c330a5c16c490fa322317c75b805b063a42048df841d0c6a243c0278e830126025401b8031021e3a9c70c809b1d0a09c48498ed908463b3a742ced708463b2a741ceb72322016c84091bf083a48ac2fd91ab006e101c22784970b82173c2b3834f0349243e90f8e831cfa3a24742803722660144390827101263a1c0fb860d0fb6243c0ec522b80b642041118093006e46aa8c8d1911d6d424e1789092a453191c404868ea323016c8409190a44f029406652258e661a22911c6470ff6465a910c29d027143fe87f8eb2a43f3a0c2118e808cd7163424146698cd617bc334521d8c52478290dc4f51f9d3fd63f18ff4a433016c84052178ba2065a90ac453015522ce459890ca42711a41f552098c3e1cbc3464c5f80ae420462f51f7a412039262fceb723ee004401b80312356015c84791bf02de05cc1e185cf092e0a342278e451d463afc75a8e1704e211a462f52118226385a70dcff723c9386670d84231c3147de02b808f0126048c8fb520f8a722c9a8fbc1f7021e107484791bf0c6a44167228ea31d7e385c0289104a25704b489591f58032115c24b51e58c1e19928dfc64f08393a9e75584231d4d46ae75d84231d69464675c842d1d7546162f588190acd455630f8688a29711a484d511b8c52101a88cc67f100e204c3a98606a22f115c00c5105813609c4073911703b143fe75d82011d4543be32881f0a12746440ee400b91ce002a847c65708394206324841ca0ff1fe48aa5079825a43ba3b0c4290ec1410e02e911a9feb18ec88c4fd783fe452a7d8c82f20f122a631c88a89eb300e48fa49dd809a424a4e8c39321fd272602e904292ef01744bb49c590723ec24e0c3931fad26de03191e4933301348d5499780a646124cac3cd220926363ed8f58931720bc83f49819066423a42ac85508e925fe2dc908092fb405c539418d82f606320c5c17b031506260bd818890bb20c442e48639062218a42fc83110bd216e418885a92f320bc7fa4841905e2102421c82f10852186418886092c3109c8fb49478ff246fa471c94711c515e64c6857892bb26344c54939931a257245bc939116d24b649c892c91af24e446b48d19272) (q (ReplayFast.packedGroup 6 0x238c4c753898b1a161c2965387831a093681085da848f09341ae8246a70b113c2445383884a108c70553819eea37e42188f7ea6ff077c144533b87164cea9bec36b06ce078497d537b8c5e073a9bcc71705114dde1e4828d8f6a17244364289851a0dcc144537581fa1c24145537390f61ed4883498b8b364b7c4c5537183be0c6a9b7c88126d31c1c9b4536d83be4dae9068286a5d70cc49755369879221ba9b3c3d910bd4d4e3ad875d1919245e2d4935284e7245c13953658b3a25e29b1c22f13a14d86261813883db017c0f6535f935a423c18b535d8de64d6e1db85bd10c14d6632e8f36a6af115c05553558c56072a9a9c8912015146e301851aa6a3168c421493790621e84149893710bd4d3e098934d8e9a131a9a5c30300c6409a9a4d2870ac940ce06b9032a68f173483a53458c56072248dc8f912354d0e2cc853f0bad4d060e4862f0c56215a99fc6a726754b0e2da92c2a67b14fc26b533b845e092299cc5a313154cde38480fd092d4cd644493338ef6214a998c45701e202aa997c1e91f194cb63e087c726571b4c994c6c70c0d4be62dc92f8a64f0eac42f532587221d7c42049c792ba271a991c5a9073e170c43b83c5201621b443786cb26054b861cf92e0a63b030c98e5321846603f438b83c905154c7e3798860a63b02f400c531b8372088298cc29705b54c5e2c38486a62b18a420453138f2e053c18d531187a24c3e7e88842a61b1634243530b873e22242d4885285eb074417a5309924223da970c5a925c14c1e32881eea60b1c1c1e4828700be0a2a981c64d02914c067db8860a5ff12fc09c52fd83f63b8a97dc0f505094b8644692e0a5f31e7c42f52f784ba4bd631581cca5e7197439652f183724bbc422825ea5df06e416c52ed8a7e4bae3ae87f2974f25e45d352e9882e181a973c1d305e94b9602f801893b71bcc4ed52e389463ec2970c6d720154b7e4eb895d0bad4b7610c9254a5b71b64063826293b7276c43052d98a72177a96bc3b710be4b567dc818ca5a70b7c968c37904bd4b3e2d0875910814b367f58840a5970eec14552c989b6165a963c7a910bd4b161d892c38f42217a960c293125d4afe07c828aa57b18bc0e4495993aa256423952bb84ba08dc37152b989ee010488d52b7829e1e5c18c52b583be0a12959c62503914ac601a81caa43310fc90c51698c4645a2036d277055e01b2957c02d24ee400489e52ad8c4646ba7e2c05d1f894aae0988018a38f1e443c58297238d3b6e02f8edaa51b4a3403c48bb8c76013487781db05260eb413b891911754aa62e1886ca2ef45dc89e51d3803e46f485991d2934b134c4d24e1b80be386a953c63b0fda4252952c40d02e544de00f8429226d4a8e01d81caa51318c494452a1807604923a5c74b05454676318804323394a7e031830303e54a7601f862f05aa073294dc03d0809243e21a890ea53318c4021840aa52f44d42245295847a0e12949c6a104794a460108078a387007402491c2a51f08348d9528d80d601ea945c51f086a423a944c04308114a1e28c85130b2d239e47381b4a50b13ac456521b8082486a8fbc21123ed4a0e31192669397123c4e55281823e43d293fc955119549f616581cca4ef0abc93b527b8c42203434452798c3a0faa936c63f003a044493652778c3606d2909c61d242549d622886a4a4e719243465271852e0c62036c06d066d239e473813ea4df18fc026811524db09c403b90b703b149ae324881f24d310ec3475267886e101a932c65703e1498e0908094a4c30fac7fb8664a4bf0474047525d80560ab40da518380a6460a92dc62f0399496614b83c10631495e2bd852ca4ab00d4049525387363fa2928c0c70909493e02c8092a49b18940e5524b897645d2924c02d0c3a44dc156923f92a622e40da523d8062023a912c6452449484601a808ea41718740d9900107d947de3258625233b07cc0f881cd1faa072a8c8c631039944ae31881ca801700ac094800b233944162e39180920300d404648e791ce2402709c3032022384c80350ef8c76080c0ec448b809a080c8de4485890a15fc2455093805647da52dc65701fa07c252cca5914b614c452a4f598db21cea76dc2830ca207d2723c12d01da43b270dc28321dd384e0ef810b02e124ce70d8ea68e9f0f0c18c44e7898a1d3c09c44dd89ce1372495c2a5012d0c763b58606819f3914067843f0639241e12988d98d3a48fa454c3b907c1138e2ed8933130912c63908ebe85030a5c16b40e78caa07c2067c31d087a033c48380590cae084c0f89007063a10e475b9189083e48440738eba825f277c43040cf9d72241c067900700b2195c0f8831d087204bc08781231d76241c18e841f1d6e039e1e082691d6a34346858e1701363a9c2348949129a23644aa80e901ce12bc2588183009e174c3908e7f034a3b1475f830907ba09ec1c2412f819e0c7421c812e834f08ec303412f920e0164280831d1d6e46249088eb71d6a39bc70b84cf08d2424c4fe40eb8b0a163424b40cf920e033c75c923d1d75033e18e808b0112241c02c8439083e3ae40fb86571d6e033c07280eb24223aec75a8eb31a1a342c73f91051cde068c0d085d30b820f340d3849709c61e5c454833906760b8c15281f51eb20514140827b072e04ba454c92b20aa256c4d0854b0cd2133472344e39d86) (ReplayFast.packedGroup 6 0xcc8f484471a7233b46aa894f084e133c3f085090a8d1f5632b8d450ec2006c67c852f0b161644659843311aa34e43ea852d0892423a3ead15b03ee08349468d0b11924024820913d07da06d46a884c9054a189c3ff87d491ab012c21987610036162c1ba80430082342c6768209025246f446488cf11ca41044d181b5056a354434a8d550ffe1d1c182907f22721f3c34c886e8d2b18e43f08666888f00dc0198d3912c233b20bbc1772756006c05b8d4519a2111c34a8cb2888f05dc0fb84472756350405b8d45000e16541bf836d0b160dd42c18037006a10f412e8d0b03fa347c32b809503e245349ba8a33092d1a560fb817f030208241058d0b1a66414c46a8d39085634f4753811722c505de05b8d45275605dc34a8cb3086234f234ac0371a72108c69e448982fe05f428f816e82ef4eac66885950b0605dc01b8d391a7a120c2348aad01122c8a0bbc0b71a8a4eac3b08447003635046688007196605dc4948695091234ca494c8ef00ed1d8630786111a72010c685448991924104804801b125235544058489125634e43b0803f19da26946a88747059a1e423b0c01b1a161d84022492b8036010c0208d0b19da06d415282b50faa3542244d0412012006c26483ed1a72010c6858489036924a646789a31192402400d86390cca199c38d87d90fb635446ac8929099213a41f68d38925321141bf836d22821bb445cc1c304b91a5646490412012186469c8ea71a79186602180411a16425c676417782fe05f4026804b1a3e33e4945851f02ee0c4c69c8d3d060635542348d330c723fe2223d3ab003602dc6a28cd1000e05f430486290c56189c69c8d0b1aa21a5430c8cb3008a10ac22384c907da254c46888b924ee34cc4778077009a012c88c48ef822e34f246ac04d0096347c8d98cf8888f3514659842b1a16111c4818761925606d2223d045088d18666a88d0b1a720db42c1837b0b22186234acd0b1a7235441b6858306f616441048cb30c3300cc67684ff05be134c15a8af0891313ac2748ced056a354205bc17f030202dc00c4447a42634f205bc0b71a7223bc65988d51a8210a422381f70036001c30f90a10c9212243978699245e181c37187d90e8620ec3b58d510c321d82244cd411a72187c1bd85911a9a12243458d59101a20046a887531aaa186489e87450c0e18f44a486951321235621d8007088e07dc30f864911a923be00380b7088e07dc4778d411a7200d4685803306da0dfc12e861f19a234f48508469158606b41b6837506f64454494926b19f20c646aa8d3305ae0ba463048ff8c021baa477cd39006633b466885830b2214bc26784f91a7a42842348bce888f02dc003861f0b2a0dfc1b6858311fe1cbc34c8447196600d412e88ee888f23fc003861f0d321cbc22380b700d2350469c8cd10b06164469e90a108d24ed43738ced008a13e40dd84cf189123fe2238d41016e34e400d8cd111fe32cc2148d3d08d24ed4676934b21254ed6214801b007e342c909934b92a62344946511999f24d2c68f48ff816e34e42238d41006633b426785910b0613e401a8cd11a7a428423488ff1891111e32480b71a72006c6688447006600fc6598d0b1a7a045c212921312a644544688cf9009601da519c69911df120c373444799da006c003861f19a2111c01a8cb3278634f408b843b0d1e23bc1088d1e888f02dc003861f008a111c88c8489000d23fe6858ced06fe0db41ba837b030205f40428217043e0a1c69982d7021a0ab46718113146502de003861f19a2010c01b8d0b196602dc47f84410c92122488cd3c30d11316639786990d12446434648ef809a4454840892919f2140c6aa812900e60bc4477815a984f0b9c61348ff886e192401b8cb30086342c6a0801b0c3e34f408b842f00f623248208d590e6a1a2493d881b1aa249dc69948d58d1a122639a8d58816f162c2c881f7040a07ec6998d1f22b6418432580250a5a10dc84040258882207c347400786fe0db413193ab1a9233442448d39008600dc6858cb3276a001c0fb8209040a07ec6a28d331a3e188c220881f0c961a3a003c36d06fe098c9d58d4919a2122469c93b50086342c12080371966006c01288ff120623544678c591a8a34f42358117086202dc003807698b3010c020844119a23524685824119da0db41bf82630b2a160c1bd84871a7a419423584e91aa20b7c15a8c58a78720646ac53b5806e32cc6a093b5277310bc69e53b5806e32cc6a080431a16090400d858b0b224ee40fb8209040a07ec6a28d331a3e456c8308d550a5a4ed467c53b9a7720092244ccd11a9216542c183e308da122453b53c1884a34f2039c04b00e54efe20f807aa77b13a416f53bb8c42204c34453b99206233c94653b78c461a329dac509158d4ece2db9386a2ff012c8bf53b18c9607c26b4c4311ad14ebe28e8318a75b0ea41e953ab82fe060400c53a9887210dc11249818b5a0e744c0519d8cae019c8ce53a78a7a14fc52453a58d8a1b4430353a38c52189c27b53118b3a4c429d0c5cb0f7a05a4296539f874a0bcc1e98921127d4e7641c869f0b2d4e6e0a1878109f94e661fa8448a72f05840b38018a72b12ec2a784f8a727079c112539184720a2a9c7c6cf0d86181a9c6c7730f0a181a9c5c5b511c641b42ed52c38c0617ec3c848e387624b0a08cc5df0232)))) (q (q (ReplayFast.packedGroup 6 0x23546a4808313da23bc153d0c308fe352422e82a68c334f1426541798c3a05e2265c05b011d119606386e288bb060412c80ca82f300b40bc42a79a1634e401682a68567018451942a791aa35240c080cd0196116c11f82591a1618740bcc3eb200206ca023c2b3008e4ee46a040478566107c153806119c605e49da8d1f009a011c46a8d4918b2353469482711216237422e88ef23f6334222ed17d278234e2159c2a700c2338c0bc93b51a3e013402388d51a920acc6a0843b18b235349368cd1223249bc69e42b3854e01846718179276a019467c8d1f009a01a446a817d056623bc668807b003a026c464812508321044522922b14350ace153837502f24ed41bf8061050a347c02680470c92352430f88d50b1644648be80791a72232446390091f9a44f46948d511a9a1a6439787190c0e10443a3927b10d90a9e9d58179801a001c01e8d3927820034003803919da00ec685803d1a72006c02388d51a920a9c22e8d33249205e46a0804b222a33e2153c00d000e006c02388d51a92347c69e82a71a9a49bc1598ce2854f1924006800706fe0dd415384950509117632582150fa905e60bc912912050ace08f8a32854f187c1b685830d321cbc30387191aaa061637180c90dc905e630e925c808f01a46a48d15008e107c8bd8619008e34546a4841f22f635bc2128d7e808f011c6a2409d80760062023cd3d1a2a47ac023800d007a469c01d803911aa05e40be8ca71a1634e43b08ced19c2338c024807723a623246a090092082426c1f681b50912117423284cb05660a9c09e8cf914ce22ac04e818499c3047c46a8ce11a91469e46a8d49021e045469c8ce319c312546a686370e4247944ce90092082470c8d380d0808f34548f58ce1278e23549948046a78f35240c0810f0196469c80091c2808f011c03b53299a92232480491c2808f05fc0c08047003133869da91eb1a2a23540c080d3218608fc087932920be240c4678077009a012408f8ce0a65335240c080d304b2342a8f5cd15223235228e1c45b08fe34f484d8d38a34f23546a4823f04b2417c68551198302006c01180211a72342c23f825901a535568498d550291424e2c5837506f616443a9884510d9405630783ea9aab1a6443287310e3134a631f81d904e2338a68ac375000e01841bf8067050a019446a8d491a3e338c6a28cd119f234f431d801d086249bc8e18d4d1192231c46786990c9e40247e689a31d4e44b469c8d552272354430686650e361c644328d589963405442148d59a9207dc0bb88d5212632c46848067000d32c66a282091a1523568f58cb283df35141058d3282ef47ac0fb8cb11a12001c659817700ce34520bbc1770c8e07dc30f8cb11a12001c00681cd0b160dd446a8809245232dc88c886f067a10543e8417782ee07dc6588d0900ca001a0bbc64903ee05dc0f787d5996e35620f7c1f70c3e32c46848007001a07348f58cb306fe0dd41bd859106321f5468a805f03de0a2c34c86070ede1d4a68acd1f03fe34ca3eac3750b1607dc30f836d0b0605f434587350bda1f520bbccb103ee3424003800d249a187c0e692691a2a187c1b6837b0b22204c3a982db0c0e1b1c7fc855d02ed345630f837b0b220b3440f875326521a2a684c03b278d32c68f58cb323d632c46848d0a996f187c65b4d098c96187c0fb82051a66356465bc81b196d32c668f8d0b03f632ca657ccb1195e330a45ac8b5234d32c66588d2903f63452658c20304123422657ccb103fa32ba9e3c62b04b2072a8f5d1eb278b00340188006a3d7016c0fb808d1ad3048c003418782fa35a20c2c185030e47aa473c61b056a239a9e1c37f06da060406680d10076097a9dac17f0302019c00c534b860a38f296bc25f251923f630e802d11fa06ca946c5950b06060406880cb007a120293bc41f00e949962de818ca21f080c88752138ca610728f8c60b040619928efcfbd07a5458e0339264a29b244c4a05119800e446484b805b0249446600380f7212f05f40d050939a3e080c6a248d58c8a235262cc61f06f616443228c58a0ff05f40d14ff98c3e1a32477c00719a223bc67181131a7923be02a88ef196535a61ef81a0996f1cd43454c6182fe060401b8018989321cc4294a3386fe0dd40c0817d021a1254143499181fa0492495c25d0dd124a62de92d691ab187c1bd85910d3248bc303881510121d4a3eac3e10349186630c842b1ad1186665d8423196d151e30286ea888f01043ca4267803a4a320bbc17f007e051a05bc6992175001e0038cd1016e35140bb82671a66111c659801d041610cc94688c9119e402482089a30fda151c69c860f227a425434a8d510c6a18dc6aa86270e8e477c6a6454782fe060430c8018888f02dc6a2817704ce34cc46a93ab006e00d40198d391a1633b4103924884cf05dc05b8d4502fe05f42a3816d05c60c0c1838d1f1aaa4eac49487d50ec21f841338695009a26746599009088d151e2a393aa91ab10b469e454799f205dc05b8d4519a2001c2a38d1f11aa24a62198427196600dc69c48d58faa18ec3b0852f19a20dfc1b685830b2223546aa89290cca199c38d87d90fce35446ac86270e8e21144a3878d02860b3427c825d07fa1ba2494c01b133a268c80488cf088e4a3465948d58fc247c23eac1fd0406342c01a8cb28a8f33e46a287d5006e) (q (ReplayFast.packedGroup 6 0x531c0b950c1a1821d9a816c5d1079640b2a63c299025a0b5aa62c37905bd530e1c68840a0471f2443849158e12408a238c915093a11c2a60c6d7110e44baa51c6ef294552fe71381111cc152f62d791e0a9770a5c7ea83c110724f9aa5cc5c7211d52de32687d6a7cb0e6c9f282d6a96b06e413054b38efe070416e54b18db20982694c0d50df234a2a4bd33b07162444a4b54af84765132a56c4550e161a92a30c1ab05b140b68169461281152ae42282dca953459c24254878e0a521aa53c5cd2301529636a9070a947035c8c054a1807a13e2a4fc687105549b61b8837924d952769e3949b9f72062a95bd3c7256e062aa4ac5cf0e125252a4cc6830e71525e49e83d4a92b042c8c054938e0e03529dcc3ab277140ce9ad903324c94c5e2bd9316a89f1c5ca275491907208dc1c24939873607143bf82d888e30f9449c8470a91f1bbc06b9104a85316f4a14548d8dde1cea9dcc9cd13b225169dc8944a8bb1edca2e548b8d6a08bc1225489838a1dfc16e54878b9a21baa42c75525dd518e0839462a90706e411153fda7fa491aa40c3b3031946ee08491baa8ff05fc14c8fd2a8af0414a2b547d8f920c62a3dce5303da3b72a3cc0dd07664fea9fac58727e951de27882daa8eb018c0f84273874e3d541178273127551ce2d88596a8e31e2c16d546f86f20a1aa09c5ab282551b67de83d4a8d70fc42425469a25613f2a33c69904bd51961cd837905820972a31c101003140b68e0902d00be347aa30cedb205a018c0cb545f8dbe4fa2a2ec5cd10d9516e1bc836b06fe50daa2cc37906d60b62a2bc0ff003151564db82daa8a70a6c3a948b5916a2692a28c2d905b600fc0e54bd18b462f42a27c3c9203d513622a86a4a8970a6400c54499fa60a6c30354478b560fc49f684f6a8071f1ca01544584720062a21c1e1020a0a22a20c287285e0a2aa1fc45108a608f2a1ec6530fa54a362c18595251a121aa1dc3c9106a1f1c3e09436a87300f42245437834e0e12a1ad3e90c0d50ce01d924ca86300ec87a542f80be07ca996c7050b9a0f149968870a85b102c224542b85360e12a14c0dd0319509e1fb87890c6550962ff85fb0fa5508e14d82dea8434f9416f541f870a08dc303540d87365032a0ec1c504c1506e01e840aa833005c0b954178e9a181aa0ac0551a3d3f66119839b008e3f6412e541387e21202a08c0a70479503e0e18260a81b097ca05c2bb070950262e883cb10e1501e2d086b5108550163898606a8071f0430353f38b564fcaa00c4bd09ed4ffe11b9274a7fb1edc83353fb8b7606324e8c38d267227444ec836127f3230c1ea53f787860e129fac2370d494fce1f891c8a7e305542dd818aa7df0e6c0dc911905bd4fb62c68480a6a31acc9a853eb838208aa9f4c3f30c654f9e30393e103d60c5a9f2c37904c94f8e34e8384a7c31ec43dd8606a7bf1bec38086068e9f0a5c3a753dd837208aa9edc5c7092d4f661cd81c527af08cc12f46fd8dfa1c0c30349db876a276a837c83120dd33862198ce0a3e318ec8f85311871a4c4299ec5992679474e21391d29267108c499494b884e252a7ebc04d1fad4c7e1da931ea43b113c90e4fdb8b663f6a522d3b514891d8630687608c33186c30c4073803e01ca012c62300494a9e10092a6a5df0e6c977448b8866122a52dc06714b5468e02e91a2a41700b4905520f8a82483a9e3c5bd278d4b1e1d892c6a7ab17048c053d38b82485a897c39d225d40062e69000a7a3169c8f05279805a49e2992c5a1264945a63249168a2a310a48a849a580562692945c05721d9243e020890e9ebb01949454f5b9eba1f6c3f187e11eb54ca62e793289a2b18ac68a4cd18c5a3342895c0432255245e1cc89169d0b1114742508f80ce423a87cc04321f14f3e1db8fbb1f6e16f49e3818b0f2e053c29653cd8b36127c2ee53cba08e45ec12e53c993b2230c7aa53c7876e217a9e2c1df1f194b1e2dc92c6a783170c1e2886ca77316f47dd8fb703160ba442f5329878e042c0cb52e58b6a176a90ed21d09054ad6303883705363f4a936c29921dd499e4419074a4bb17341e580fb10e226b468f5247914a404a915c1691d11485e2d385eca0e741cc0c551fb8b6e20c42ee906f13061bbc7dd90d301ae06328f5c44f0b5e1b8424349b5876226d28f2c5db238741b442f4fdb8a623f6a8d3c3c1256945b61d589daa2af17441e5886ca25f1dec42851298e0a035288cc37906d206e412f50ef850e0a2c05092e4a1870e6c96882d8a1630e3496750018e221ecc4344d6f80be43526a4cd49092d35a602084f12629355637090709aa31c2c3034d4d918a06326a4c06121c13506353873c9a730f24383886a9a671ecc8b64d298796174406a886d0dfe45b268fc3cb242d345601d8259039d33e623b847b0b2d33b6106915a86bf189c05b42fb823e44ba17cc2fb06be0be2671c04d21dd338630791510fce48ea668c041248d329e90c85c7087e188c8558e850b5612ec8d44c59805a18741f64a458c4610dc933806708124204519c5ab089e492a50dc05720ad242e6d98e5b0406393a04ec17f0302027246ec51d0fa11f5631391568ec318e43ed86668c330ad40da448987e2112222ec0650911076685881d8854f1de44294047808e32cc153805b1ad10a9e9e28d490c32107c22e82a7000d117630c841f278a) (ReplayFast.packedGroup 6 0x1b548f055738b5e1b542279572ac731de4427563790ea44a2b1ac87329b958ce43c839907c158c60ef91a7051256de1bc95b6a6d70f040ef83432c6223e44f293c726b61e5c377936aac630d0c1db85bd24ca062c06b814f2c5b58b48d3562f90fe21b2a37c189029e4dc49e2886528dd51761e2945cac5b0de49e2537f8e124dfa708c87b29b909f613e8e10a6f700d49bd562b83be48349b8818f234d58a60d594e51045589e43f9012a19b0ec43d490cd258d58964419492ac2f18acb0b562386120a12b10c29d0709587e12f81cd807618940e6561d8eda185ab0dcfbb24c958661048f00ac2f00d40e656159f763edc95b83792065584e3128260ac2323cc4bc55a9874a0f4a819c3b720654fc61d793f0a61308cc8c8c3c72b5116ee021919085ef05542dd82f72612062ab07c6210f1958361dd83e0ac17004400a808c8efb1df4303560984c6097c3b4c03b24b51d9601d803905ad17ce3b485f30ec9581e1c58244a04b0f1c81254058e1a5012b02c69b092d580eada8288ac0300340a355ff873a562442b55fda11a56eaafdc39d271a57e616d803f05b157de0198220abeb423499455f390f2404aaf8c5bd076e062aaf7c39d0f0e16b442b5265876e499280dc3fd0286406aaf6c037090957aeadd803505ad57a63849180abcf08046e955e5a856181aaf1c5d1021657862278717092d577e312862105b9575e08595d6abbb042caedc7092ba9044e7308e2702263c82aecc6ef01ae0a22aebc709051157568038288aba7181430087d2aba3153c25d83f120354cbe0b2932eab9f189c37255cd838e0b72ae5cfc910c156de43295b6a6af08e49ab52018af64802ae4c62b1a95571e0f4932f00ba0a22ad2d1bb2b4957164608726ab87115492555c18b9221c2adfcf031d66090470e52d5a6b60edc2de92d4ab7b08246ea55bb85ae56440e555b983c60a22431c7a910c54f9e14b877f0ede4f9a8a9c83922a556de13d8316ab6b1c3c38a8606ab6704b416d55b18976153cad7c5ab07e213daad6c6010dc954d67db953510620ebc0bd8fbb1f6e499417680d7125e08b414555ab82ca057c00c55a982164ca4ad3d29300c60a12ad2c289272207a400c42ed876216f49e382ed031550ae41b942aab4700e401d82dca5270a2c142865103e531261ce877b189141462d590509c23029c9494daf87961744438852b1a3d04466d78e110222045470f55a181a2389aacfd415011d5676342873ea8fb0f2c0b4947cab37130c2cb559987b2565e1c583d4ab2b0b6cac89593a1321e2a974c49708aa4ba2a69c3c329a54a8eac892a305ad4ade2de83b71f763edc95b559185ae18bc16d558f83264732ac6c455092d562e0328172aac3113c24b86fb2ac14fde14b93f6ab130b643159450ab0f088c115805903e956163d080dd1251553eaa783e0ab0716bc36a8856ab0318ac7f9557f87560f52abec14128c555ee0a082daaaf308bc121557790fe5372abac5511f8555ce8f084812ae300f487a556f8b96065aab6d0e1001a43d2a68c29729a149e6233927884ef0ed43798276aad716ac24055698cb61cb2ab3c77f0ede4f7aab2c5cf2301558e32987ceaab30efc44183e0a8f71a0c3a0529583a60cb4a3d4dd1840e3b8a6e6c3bf2ab102a62c980a908aa4a526dfcdcd1b7e081c6e85561892e1c0430393a52abf18b4240555d8dfe21aaaadc58f0b0213e2aacc883290d54563229514aaaf1e8caa3c4b720e716ec839553b8e1654eaa75d521006253aa45ac74511694bf6aa38ebb25fa3772aa3d54704060824751555582ca057c7d0555386f20b0c12f5303a2ae4c0c06a5551851602dc142554f877a068aaa6c8330736503412f8583059a215aaa5d1892a91533e75794cf011955266f28ee903f63b12aa3cdc103fa372aaa2c40b253200f412e54f78736070ca7b55438a0200ccaa0c015028d54fe3288718aa7b1734437886d0e16500aa9dc711271954e6325868aaa6f16f41db8297062e54a4a4ec797029e5272a9ac6ef26b554ce3cf8928aa631b6439e552f89821ebc3b79452aa5b4caca26d44d0c0d54ae406889aa9370edc2de949b26b532ce085828e83df07bc6594fb9876e3ee2a94c2970629505602b9414aa4f42441c2552583a6372aa5fd4bf1bc9548e4e68fb7258d5486018808caa3f518c9214e119b66384408b8e56aa1b0e6ca86551d996a34dc1058d469b5f36cc6d781131bb1546e3388606aa33028400c55178eea181aa8ac64710e1544e84890e104c554463d08928aa1f074c1968edcaa1b071431082d8aa17074c77655098c8e1f3aa83c00f02191cae32d872aaa0b131c2cb55038dde4d1aa80c5cd2002354443754ff8b760edc96381552935537e1d994dea9fb0ed497c54fb85820e12758ceed1ba6081475854f980ae05caa7bc03104b93ee611982851fe2035c3778fb924c953d60e290c2a9e7015c02a8196a9e3015c757801102e553be02c81f2a9db38846ed81111cb153ae00980cca9d3107c33354e7906e181aa72c22b0446016486a54e3a3260b72a70c03305b9537e37994291f733ee49ad54dd8f6e455a9fcd3f913b1536e2dc931ea9b31b3430354d784662452a6ac3c71fa54f6636993d8922b0f1c48a54d38f7a53460b48318a99f015492154cd879621eca4354cb821e06a2a5dc29712723f5441b94baa993))) (q (ReplayFast.packedGroup 6 0xb5427b572d82820062b95c44907e20fdc3755729801e00340864e439c862812964c4e52591046608c8b7901662dd2b93c1432af95c963ba957aa83f0e6ca0f54a989821efc296510da9521cea881c5312205219e38297010b9a219c88691809deb564c16c4bdf8b3a16645ef486790ce1c14b80925d1de95c8e5e4849917a5219e3829701281621ec2e9886701161a14092873b28364a5aa1cc38d17ce14e45f848678ba61c14b80940b1106219ca0481a490cf1c1443d888310ea173424b859508aa115c2078411081a44d4a1c843f0e76021c41a8867128e5c640d28d1f0592423416e5439824a06941e594091a3e0b248a494390fa61d1cb8d82dca8730a5c3e095910c0e0e6c33c943901a55c8607d81a4ae3f1a14b78844920224a6419f822aae3b173480880e7078a21c2b8cc62b2e321baa969c39b25a55c6e01d80d300320e6c1279676ae330e6c12881c31b655c5e314840292673c8c78a8ee11e16376c71082031265506e314941aae2b00cc16f571181f648c2a05d701221b03ec77ac5d311060692775c3d3172f0e2c1c68b969c7f371c433851d1c7d3b4e02d803501213b1e810818a9d5716dc126818a9d5314fc53c4ea5ae2214e429f8b3c9b9f0b1ca054dc7906a0a5c8864dc3954e2ad41958aa89b7f371c6e78dc303fa08246df4dcf9b8e082c1008dbe9b87370c1018ea49b8f371c6e781f9040a36fa6e7ceeb03f637b26e3cec71d5607fc6e34a23894e12645114dc59da637140fe82091b9d37166e282031d513b4e7698e0303f63bd2b89caab0a822ad2a10c39b007a0104a105711969614c45a0570f8c6e1992b86c2130ac61122b85c3792e130dac16f4ee3ae123b74771820b1b955c26b848ddd04023752b84c20303fe3c02b83c73b090a1a148b35705883a180c263570380c2194c003852308390ace15989caa98b4324130825f00725312291c523139548a63129228ae03220cb7fc5d3035150f621a843b2879262e24c898aa87b13fc39d87890dd54e9e2ce94c2a3a7411c16684fc9c7f21c4a15943c9917129c6454db3a8960e1252cc95d0bb9295671f8e4f1c7639546d9890b1cb6014c8e94a5394a61034521d3a714aa15045214a538ba6296429c853f14a55bf63b295a32242189c310873aadf709c479356f98c0617ec3c556f7953614fc54a53f9871a4fe4a6156f5a8564caab79cf151bb610947854fe1a1620e347f056f18d0a089494c8448addf14fc55756ed9f7624ecacb56eb87664ecab74c4a118755b9e25080b302314b9e1d692e6993b16742cd8599193905e62338178adcb2b2c29c8ac6adc7483c5a585371655564616d874728e14bfe0c7946305324bfaa38d59128e15b864ae85deadbf281419589f4adbb1a148325419894e1284591477d802650623b6c76d0ef95b6e22780c720b555a624d9568adb3125c2cb84bd2b693f261d58fc925f158e62d69638aca340042e696510d920532b28d6412ca20d9c43656bf82fa5afc0cb55c5ab8a278ab6bc5ad2106214ab6ac1eb0e2a0a22874d0a70c8a43a2b69c1df01fa0a12b68cfeb10850ae63aa82b8ad9f187c7f950b799c642dc245478d8c5e1e32a83c0552a0e023ab66c62b039d5afeb5f83849f7f0e247df54b3869a52cab65c7231e415b261838350ad7f0c34b5f56c780624312a80c7ad2a015b1600b80150219505ea0b8596ad871b74b60c77710a15afe09990da85ef0ebc17b56bd9f924b1ab5dc2031dd15ae6031902882bb0ec40ae5429876a50a2b5bc5cb22755ad61e09614ad6706b476256b19d8a4af695e934510a159961dc9664accf0e64b3342a787320a9ab57c2711dd123ee1a88f0682b3056447d56ad8b8e4f3ab4dc29d2d355aae0b49328ad53128c79056a7871a210ab52c4c10b2d5a8e3d787b926555a8632990a889ab0f9426a569f845e0e3c457569d8bf618acac3569b868e4f1215cc13b0571599e1dc9666ad331e7c7a2549d8782077c1db85bd278a527418b483f9f8220fc48888af05520912b4bcff30d3259726aac39f1aa95a1e0dd9686ad2b0e7c3b58852ad273ef4ad45691873e0e12a8dc67b2a355a3e31586e2ad1b0f142e696890e1621c2b45c7a30a6a1fca981d00b0d964c0a960c3ad25815a262e6860728061c44438568781920972b22c3bf10fe5912b42c75109860a8ab41c39f0dc258247f25681853e0c5a7dcc1df07823ee215bc293056d59fe1088288acfb077c1e08ff0acf70eacae55679898a1d4a9cfc29306464e7ab3bc83705420e12b3ac01700220332819cfbb1f6e40cab39c6ef10b51226343855d0911218e1c4965882bb16e4431415991d205740048158ace30e449a8566f87ca3c22b36c6d90e8159ae3ab8950acd30ef41a983e0accf222cb32c34507c10a9e2d682a6acc7222cb22566183760324130565f80620332b2ec5fb0e31596e3798f40ac37586c49d56598756595e19883d2acab1b54427565392763edc97c42f58f420bd249bcfbb1f6e49949ad80d7126d594669996438b5e590ab27c6850e814dee111937b045124de377828e85eb0ec4193829302f616f49e38929126e278406b822d12420bd4142564d8d4e1d5442b564b8e8e1f3ab24c2150e7d591e1dd9645869e0f82b21c6db0eee213a811c3c5204559062d7907110a61b2436d831cac7f0ee41a183e0ac7b1924303563b8b5e) (q (ReplayFast.packedGroup 6 0x211eabe92fe8153173c0c78195020e042c0be8297062a0c64054821121020b6416b84bb0f86211c9d14e438566063c0ca81070202042cbab80d703da5d0ca9487352bde107c2068e931c865b9494a8aa3155a4d8c55b5295aeca128456c8b01252a2cda749c0d11d25292e25f8ed894930a6cb9a4a359492292c9c58a34aee710ac7b6577190721baabb5c4492e560fe441c869d1b654fde0be93f6aec31b5caf7550d828e0b72424c0c923ca1212159cbf5056621242e996ff2ec2223c1ed83df03463d641cd810b0202041c0c7950d037219ec11090df202154367ac86490db20e6c886868f2dfa512ca8657619d9e0accb7f888f07be0f6c424810b0202041c0c7839b2eda5dc49ee88ad03da5d84bb557718e6a09840e294b52edf1924347576dadfa0332bb5c5d30ad25bcabb4c03d08115d9e7eb8a42ae073bfc6ed82051d715ba61c6957eadcf18ac37552afa51212126d8c2290e7623fc0fa42b397ea0aca5e9c66d0cee203439a945106f251325e5c6a7008d2f062a08b6e971b2f045e58b8d0a822e525e5c0b31b6238bc71486bd08522f2a5e0cbc10a822f4a5d6cbad26722ec45f988e317e1238632b93a483db07b407392708237177c4c488e10232046c957807117194abe2ef898911c2046c03896e71781288e75b976514454486aef91209faf129c2508c850a7e3222511cf091dfa376478e8429255d24ce51196e9144122b68238403115a18b416e42b3aeae21242e9907f0352068c1ca888f07b6042c083818f1fae24cc15997030e6a1b1411494110cae50ac9d257038e761214338867b2512437c0fa822085673f5c0c781070202042c2d897030e6a19c433d90df03ea08840df946328960acab81c18f020e042c39d8229045623fc0fa81c1052e0c6437588392e05437e14b95290632084480782d892675d5c2e981a9072a223c7eb81a3020e042c2e783db20fe21242b490df22c6443449987352ec33b8cb894fd7adfa43d2499c44f22c61c6c88687350da21b14a08942b274a1e2c31a84172b123f5c23d8932a1bf437cbb097131486506477e8dd92eca082c0f8864b1e2d5d9677e8dd903fe3b7abb0c5d30ad25d84bafc5d30ad25d7abb1c67103e95d86b8b96f2a27f189c89f86eaaebf1cec83296f2a1bf5bf486f575daeb61a3ca2886030f155d6e310862505b15bce78a8f0b2de6376c7108469022e2902baccf151e4a3c2cb79846716455d5e1ef96fe9deb188c204484990ce174c77a8685109206e439d822b0dae0d341a4889eaeab06fcba2c04105b95c361c58b94ae032c542988b16add70eac9fc5595968614c45a65553a00a2102a82c5b3169d4a5e44a81a890932fd477a86850e761a9c02385d3081e21241ca834904524a5c36293a5284250ac13c9410a8430ee41dd9010a52f0d241159299252d21262e988671dea1a1439d848f09261034424889f209e4a5a5e7c59b0b322f3a424c6a7008e06fc115822506925c3444f8041073a21244228fd705bd47960219420975f2ebca7f8be496cf2dbc9c58b66982f514c3cb8a850b6a47941da83b11739305661296eb17f928661cd9552941f285450c938b141d2f5e08581a2975b2f4c5eb938b175930461ce938d10ad2fd644a96fe96fb11f42d84a279822305c60a94ff17e9287e5128a272716287a5bbcb850b6a176c4c18fb716ee2e04a7e8b7ca9cf3f5caca540b8b6a4792617c2e70fc630ba890c1cb22414e8e4e286069faf0a647eb45478bfe151a827c6cf0daa102a77ac40d081e0184249848f0ba606a40d1907f072a223c44a83df07b604040c791351d4a3bd439d84490c524e64827944b08163d649d290992b114e6600893990082010c2d88fd705ad3bd60859163226a0404206840f00c2124c247841f0e6a19e48b38ef52896547c15985810b6236cc24290f5047e093c0bc42b38926123caca813105664cb64e294e69deb0044b7e910d0b623f5caca803f1de93f5e1be829b2a093a4e78a8e211e4e3b847498ddb1dfe18fc08b8fd682f33c547928ee11d723c2c6ed81fb02f14486add912105b938fe1db83af161d219e2e987051106219c9d1940b2e0238fc04597449c7f1c1444197450e0a173424b845708aa16542bf858d230221d43428e3f0e761124b95932126594ef60a181bf277a5d42ba9c3b31d555c8e1b882dea7535c8c2a08a74a65b06e49969011275106262db88c503115d460a1974f837e0112ba6c76501a54e8e38285cd2e02502c24b845708aa16542bf858d2302219c44185d3274638fc3829745a4ba0692a64c64922ce449427f81430282159c20c80189c7f21d4441887b087610f439d8125034a5024a64839b04a638faa64d43d0286034a9d1c87b110621d443397012816174c0d287050b9a125c22b84550b2a15fc2c69181106a0f2ca04925d1a3e104420682c92e8a1cecb8c93a30dd60e6c99694c8ae8b19e48b384f902825d140b9574b818a006276cc2991db15d2637580190f12050427f57478b3a2e0aba2c3c5280621c2958c62b256123fe2fd88fea943034c0a194a0ae8719248b3868f0f1213f40a1972c849b16dc1268188ae830ea41ea573fa0560a22b9ec26104be43241bc8764ae5f411cb9751d38596474ab9dc76501995ce63c482d8ae6f4b2416e4bd58b3a166c5ea57358eea185ab99c05f2e395cc6895972f89f2) (ReplayFast.packedGroup 6 0x283c20092b9115b227cbb091348803283c05485cf23021d0c1cd88670ba622b4bb0889f077a0f7c2004a4387365cf2456c0a90b9e4604827888f077a0f7c3a18a0f115a490c86990692e324f745218db6ae3301941cd85cf23021cd4840849702c2115c00c976d281d5b9636b8649298f125c2bf84551821516ead59242a09f1d0c2e785d310ce227c054849708aa1b5c2bf97270dae1cec324938c941f02a42e791810e860e6c0be88670ba6103c24b857f0b26115422b841128b6223c1de83df141e44d421d873b2e324cac14d877505b1283e2e9886701521d0c2e79181081e125c2bf859308aa115ca2d83bd07be0e6c0be924321a6223c208840d141e413c39a97190892531c1fc8018941f2f541cd971f2eda3a940f894ed13da3b8c39a826104c6070caaa8a0ea8b7227c36b8c10a5ff4ae444f474397ea02a43a192ff0ba65bfc95cc3bd2486147c2b3474397ea1d0a50fc5fb08391d0e05485cf0e864bfc95c88670ba6227c1de83df28b61ccc384924302fa26b40329069237e08a4771904b2e8e5c4c50f8d4329da28cc068545b8ba6219c05485cf0e864bfc95c889f077a0f7c1ca91810801508e48a838128b510062e79243092e16342bf845700ca5cbca638019028613e4a1182d708021dd414b92e92b154ae6af787870b5a1b5439884970b1a4ae4a1152ff8e8602a42e98bf525fd508e2c6857f09f54bfe2e781a9072a223c1de83df2846153cb7286fb0e021c24399924325fe490c2ff93eb238a0464abe904b2b155b968c084970b1a15fc22a84570876104421a943d0e76050cba454238b9e0ef492183df111e0e54a118497209e115439a972aa8471ccc38487010df611241fb840d25ff4bfc3ba93dea5ff508c114860723824bfaa11c11928a20a5cac5504f8b9e1cec20784970cf210dc2c6857f08aa545c27b47438ba6508c2e980a90e86413c39885cf092e11548c087352eae5b9444386eb0efe18ac41396dd135a490ab72d7570ba602a43a1904f0e62173c8c096e4a09f1cc42e7849708aa460439a840f209e1124a11d2972269413e31486eb108a0e7482792990082508c9c75727873a215a3a1cbf50e85296652c89e4a387470c2ee4c4b8e7647fcab386fb2176312c8085301a602260ab79c5b5264d288678a8f231bb63964218811514415b761b8836705b155f698381f107860594921547185364f7a834d0112456423a5c6c5b507560e2c83e4a43ae263a94771922b20211d0ebab817d0152219c2e9874314861ccc38487010df608a411593eb037e2e341ca888f077a490c8e08063211a07d414b922b28e2158c752942b248253b48348a04971b227c9c68c110afa019c85d80e52382514a521d7570e86173c05488670ba6460424b873b0afe115422b86490d0a5b74608889f072a44d4bb696f314865d9c5c64a0b8b6a2d7a3a1d7570152174c3a1873314160e5444783bd248644d438482a50ba655f48b189ad1dc62776b8989dcadeb01347fa49dd9dfe376c770906913ba3caab72c0d1115a5bcc0888a42aafb173c0be8449225612342068411298e4e640b982972bf9282e3a186fb0e021c2439997570152219c2e9889f2afa16bc068916302223b8c5054743aeae173c0549181092e1cec2bf84550c92459cb728395111e0ef406887432eba1a3cbaf8297107a18843128a432832404451147438b9e4604068873b248644548b38649092e115c22a818302fa19e420686071d4a1d0c14d942b28a208f4807826902223c9c7958f0b1e4a3964074863d0c2a1a5c46f85f8adcb1924433957d8ba6304444f557b8df61c04a62c5af182151062da83ab20f936ee78a8ddb1e463b8410189329b6f0a247938ddb1e163c8c72c8ee1085609c41018c1c8017372c6dd8db71bae014400553a3a0ee0f5a97fc29b0c2d4a5609881469d274a648614e4387365312625c7b1104d02a624a80a897f74bf46e78d47196a2fde1018d2096ef0eac837484797f62fdc9c58bfc907b0de414b94408153174c05481a28567512cabd41eda02208a208cc01105320504add40a98ba64a5c5bb85d310ce02a40ca810b02fa1cec08c86d90daa1b1444f9411072a50ac08d8567082e4e9208dc40f274904660ca818f2eae041c08582b30152219c2e78e9303da54a4771873b0d4e2ddc297810102fa035c08c89330bbe26144ab8fc12dfe0e544478bd5143e046c42380ad019a1d94ad1837d0eaa4b2441e844b08e6312a423c8470286070c72184e905b904660ca818f2eae041c08582b30152174c4338e9303da54a4771873b16ee14bc0be80d7081e06a41ca888f17aa287c08c929504a65bd294ac84707f2390e0a181c30089046608c84a116f12dde054818f032a041c085817d2eae0acc43385d30e763a4c0f68e431dc61b6436a86d10d8a227ca08972b072a50acb8997470c0e105c5bb4e939d2608aa721c0a9031e0654083810b2eae0acc0f68ee31c8624ccb898f149c8711241fc88468153041c08597570566219c2e987352bde227c1ca8e4301524a5421d976f0ce2211c0a181bf05ae0884968c29703e94a56b9395de9c87113cab583fd108d02a62e9886705661cd4af7889f072a0404bab80a91c8609840e188469c8703340e192d10ec902a62e9886705661cd4af7889f072a041c08597571c861a14338867b015207d41108e93837e))))) (q (q (q (ReplayFast.packedGroup 6 0x66444a888f072a0acc43385d3023e001c511867b08022dc40df8019098606242d8932d139506262618ed9029e058c5b38189173b2f0453a418997aa4ea40c44b6797aa09361268b6716e52dc616c82d724362dc42d8959296e35d44b964a238c920e548b391630d1e1884312975b052e23649d48a2291b35c0c9684743a34604b400882992b750b0e1ca82b3015244fc09283db0e861a9c39a80470586113c05f80c50d8a1b4423f93db2e5e1124847828911b10b0e3a186a7008e1cd405483db024a44fc0759201112a223c1ca82b311fe5cac16184491c8652845b88bad04512dc6b9588ff023254dc513cee314d10b0eb9588ff227e03ac900917b083a0b0c9ed96fd144d1d0e05483db024a44fc0759201112a223c1ca82b30e76192489086850cf610043b28b7108124724b95974d0e8610725b8c0a9024a0e5439d86490566223c44a920101d644fc1ed91210cf610043b2868516e2101c1614b71815204941ca873b0c920acc4478895240203ac89f83db224219ec20087650d0a0664433844f23924f6c52296e31d9a0a2418a8b71173a2fce72c8ba5adf63b825cecb9d17492dc62ce8bb117e62f9ca7f8b70a30b176c4c28fc113063edc8c292b917e32fc45d8938b17e54ae61c98840a30b4ae45cc51218e76459c8e482c32dfa034c8908f5d802e051a161c4f709f2528416281812a590ace2e980a9056646149c397210e6a08ac0df93eb04521a9c02380f101ee03f41ca888f112a195c8089421226a512c00c84bf0282047c76c82db0a3e3d749af82c309ca406441c943ca70f4e1c054971105654e1e8c2873501520acc07e80fb01ae14bc4338395111e22548b18ee307b64b4414b904b2b1214743299196a5a35d1c60acbfd182a211c1db9386a30b219c2e9873b103251dc054873b10320acc07880f70ba60e548c286710d0a19ec2b485670976100488a8ed900321d949de5185872a02a439d8819056603c407b85d3087644d4bb781192bbe050c00c42b38152219c2e980eb024a0acc39a88190876461488a913528ee171c9ed8ed9072a460422b974d05365692159c0a9024a174c1598895101e568c88bc1a50b9e460424b8a2788ae034a159c0a90e76049489f80eb10ce174c89a8a2704524fac11580670cae06fc159889f073a21149c7829b28a6069416d851d136e0392159c6a7008e0e541ed82c3175a0acc00c4bad81464e449688384944f02a42e991350e76049490088671a12289c44f839d108a0464aff96dd2b460a5c0d291172b16547a513c0a90ba644d439d86a7008e049489f852f10ce0e54447819907b6046451380bf018a28cc00c84110acd289e89f86a7008e04645ea972b11fe54dc1448ee311b22ff41c2942b0bb60a5c4c189851f6e3f04ad28bad144d56962e3911725d21e24ad1553783e207cc41e87652b49295637d870114a92ff62da85b717f9314e42385db20da4d6a2c1c39d2e9a034c1b8839d007a304401d938d0b0618ccaf24c31a6b630c49f88c5294ab4e3452a53b9a7724ce2651cb852a6e2d82647c0c71eb21b6424282610d025b6c9444c8d9946323c2988c8c994714dc29e8ca2ae6b1a0c9ee572f9b6650ac20d8606adcb44fcb7295d4ae57004c00680d2a89b1dfcad14bd38e76203440086770cda03ac5e9945306d65132b8cd0df0dae1ceab72c29705120f049da8fd32722034aa96c0a30709539e6ec81fb1dbd52063119768981b16d42db85b3181951de44f95ef226951c650f8408815302a4767541b89d655aa9fac62d08154e6603190eca5ff0374a404b9d97424e2c5ce52b997124b145ca42c38eea0b0c9f18606a22f4f6c20c9116a52f219c2e9889f2e265d842068ea4a1bf03ac324929721be227a94bc6771002203495c513f8b12164c24b50df8e66480432487352dca4fd460850c3a2e20b5a7ebd56714a93b36032841c9d8f004c00680ca9d273b1c2ee4e638cae181a721c6292532102c89f97449b7739a47288db51cc65bd47354bd38d062004406945317a528d62188a3497eb50ac9ef4b7d96ba15045974a53a7b61072521c47f2835288686f806526be058c00c874388ae4f6a200c37905365132054c0a910ce174c3a18a210802294cbb0929725fd100651084010e621d0c2e7817d10ce174c52997610aba227c1ef839b091a10d4ab58a43038a4f7c41b829b0eea137416d4a539442100439887430ba6294c5be880f1006430c0e181c514aa4f7c1609679028d2df62e99135144129561cd90c305b60714a384a53903a44d2510cbf508021ccc52980a90e121c043a193dd2afa3b8c5be97131441294e5be84010e860e6c39886fb0e021c2439980a910ce1c6c15285d307be227cbb0957b18224e342be904f1c8641a40e281c3059606e49ef9453135a490c1b98263019a02646dd8a5314aa002c7eb8edf1e123c5c78e863b19c12df6200874307361ccc2e7817d0ba611242468ecd16fa0fdc9ef883705361dd4a3b4b7d88021ccc2e9886701521d0c39887010df611242468ecd0e124f74abe8ee3081a0e6c2e7817d1d26223c1de924327323a944f6908d29da2df4a734e93913e30449c685af1d253bfe7918ddb04163bfa627cc4f187a14c461f4c4f8a7a14dc6274db78efe36da95cd453141d413e8f284049b6f07143194a0f8c0e08dca96440197ea02a43a188670ba6) (q (ReplayFast.packedGroup 6 0xb7c11283710536195ca1190108b071d0c00783550ba64374433889f0152262c0be824d23fe57bc39d86ef248251dc8088583044a5bc45e790471b9e0e8cbac8b7d275241ba4c5c5d3034a1d0e1ef800e82f305fcb3b400f82f21cc4054800f0ba61d0c4479761049a030c4c58015028e29524c5c743111e221c00781790e664f74380870903e23b8c94b80a9001e05e4399870927ba1c040f88ee30e865d842e9888f049a031c5e786ef10ce211a3a1c00f015205e439993dd0e021c242e98743131603dc513498b8152003c3a185d3049a031c5ea8867113e05e439993dd0e021c2439881f11dc6262c297870927ba1c040f88ee3017a030c063931d1fae512c0a08939285a0b0a4c5c8670e121bbc423cb9f15711d0e00780a902f21ccc9ee86fb0e021c243778867112a066446c80c717aa1d0c1ed88471dc6262c20897129317328c4c548478e664f7438491628e8702f4061819927ba0e6c0f88ee3108e1d0cb89840d263a512c75283f72e4a181a423c6ef27ba07c477180c717aa02f4061839b07b64c74a25898b209654a442381630f99236624a812482f302a400781790ba6219c4479719023e09320bcc00f10ce174c0bc889f2e6a003c05485d302f2093443388d9023e437a46cc00f0152174c0bc824d017a030c433889f191e0e6c38d873b0d4e1b1c369825904a6011c46c80f7227e106cb97932b0ede5b7246cc0470ba6093444f811f0ba60934075913f2dca458cb9781a50322512c77196dd0b9e0b5c40787f90f0233442968449189e10046da8e651cce10946dd4401974a2a8a126d721024905e6054800f02f2100439a824d023e52d2126c0a902f2047c054817901ee100407e93b1001e0e6c39a8bd301e2035c0cc889510ce0984131910d07b6070c1bc8bd50c920064507868f098a211c206824d02e23b647524847a09654a43a395b2849b131460b84c505aa04e40a7824c880302a40bc800f1eb22f5408f84008e8714bc2249712880302a4007873b0da64f7407880f701fa035c20091630152003c77183db0e761b4c7ac93dd033222541cd88672896006442387430892103c205972526551d0eb8987431829211e2e9852f226a30540a0874320960b6c206840f232d1006054800f27ba066444a839b10ce174c0e1825d06f2516416b8143008244d480796f9089207c4771920d2e2623620bcc8950152003c1cd913f024a434c1ed80c3017a046c39d864917a6100450781790d0a4bbc98d8775144240420bcc0a9001e44fc09283db018602f408d873b0c922f4c50780c72506434c0759201112a08fc2e99163108e2774347841f082210349d5971b1d4a05e25e9c62129e9277627b87890eea283a423d1350876532208dc39b0d4e1b1c3698253008e5cba007c847111e02a42e99721108e223c1ce88871066046c37d87010e121ccc39880a910ce174c09281a524824fdc2c19477202208a400745838e6255ea007cee32bde0e741528583001e005c0a3938d25460b7414d912b0f9e11244ee484782361ccc423822927d62f4c13e80a901f6174c5fe81a498274f7cb3c801897fb3b6c05480f70df60e541dc811f000e50ac85d4bf5a7924ce25e9c11b0e1202a409288470e6608ac0df93eb04521bec38087310dde219c2e98bd3113e0694834806720221034625956727be03949f0852f0aba514c0a78bdf096a2e7ca8285db130625b42878be8973f2ebc1d583b5173d2f4e3849241072a0f6c9da8bf4908f174c42380a92e42046c2e988470e121c043998a27834a55f45134bc187560ed460d4baf8b6a4c042ed4b798a3e3b325b3cfc117062de499c8b74908f046c24a8b6707b602a40cc8895072a046c38487330e621bbc4338125248212442469163082210347719747108e112401e912b175e034ca2583f308fa0b649ef93ab21312ebe00b818128564f7ca13862d2a19211e60685d30a5e44d42ed8119130605bc7dd8fb72a5230c44234b6787b602a40cc889502361c2439986ef10ce458c77187432e265d1c4c5cbfd18a62ae247fc781273648dc95584fc8e87412c4d695288d8b0eac1d383a518b9062661c8c37182630cc61a85b51315046e08d80a90ba606240d285cf01f6049424b911708aa568c9c688450c921cea0c4c11b0152174c0c481a50567173c07d91808313174c054811b10ce227c159818885872abc29e8aaa856706942e780fb092e049422a9117289a1baa0c4c1a501f62f4a08dc1890d4e011c39a80a9058603c407b80fd01ae066444a888f072a0acc43383db11fe1b14a08942b11c2046c77182292e8e035c1ca97130e862f0496848ff8d4e011c47f8bd516ce2ebc224976b1c852ebe20e8baf1783412c295952896cf458c5b393eb2ee12ebe8088db11dc65c4c60a4b719be6108c70147438452035cb718eff0e8654a460a4b6791fe1a9c02381f103ea4fac14b93e30dd5062605482c3112a06245b3811f2e0d2d9e05481890e761924161849301ee22541ca811f0e76443400391e1090a19ec2be85810b5646bc200928905ad0626054873b0c920b0c06b8199112a223c1ca886703121a1433c840d14b61004a28875524460f6c18b8b6716e22a6c29c8a9696e32dc45d6cbaf16b92dc629c8b052a222d3a5b3cbd5181a4612511c54123590626054873b0c920b0c07b841d0926123c07880fd01ae) (ReplayFast.packedGroup 6 0xe4c35a80a29a6316dc2ce8d4c9a3b0e742d493349a0f0cacad44c63877e58ba579c44f2099291610795208ed30b343b4499780ae4692493ce6510121fec40388010fb2318c4cb8a45124e2bcc10b8ef295e720044cb88071cd1249e3ec8801100e1fec4048e6518c6265c4938a451ee9249e20f89ad1002201c631899715e6249c10e8e6895e71f6440088070ff639946318997101229147cb49278fb2200440387fb1cca318c4cb8809148a3e2c26681f715e60abc4938e9c95e71f6440088070ff63994631899710123adc522c1f7083e39a410e8217243226b42818a451e5a10847c08ed11ca23a6449282e500a623a48af806c948b3bbc2108ef6932f318c3418e6510121fec40388011c72265c7968f21085e36ac522821d0422374a522ca45042e34c46534a45885e107c6e98dc9211e2914157975500822bcc6dc8c4b218d265e71c8c630ff6201c4008dab1a0e265c6c48d971a3a10bc10e8cca932f20044038f2d1002265c2178f20932f38e46538e6a924f0b9419b8925124e3f344cb4dab9f463e5c6d5842f194e3832683ce651002201c71c841f135a341c1728c6303ee390c3ec82af0c36399c20484c9066e249e493892513723f347234d079d3a3a7c683842f194e36f2758c37b06ea0c52579caf5094a2bca733c01b00d938e67218647191f20dc41c860698c7107c6468801100e39947338c63008200dc3fd8809008600343238eb105ba107c20e87bd154a2a9c6478e39085e38341578dc89d633ac40ff81f91b91318e7338e6510121fec40388011cd200cc01a92190f7a0b7427e8f211e26107c2108fa31cf63b5471c82af09a6318a734ce691bf2381c2108e009cd339a421784291ee939a67bd84251f15399e40088071e5a39a4735842f1ccd39ae4008de49cd3107c88e4e6790023c82732c80110123c1a728cf4d1f023b4474c8eef05ca0abc19b4e478ece17dc8c14e439c86188c40388011e263cb42108f20836f00b40db4e438cfa29d2720c3ab0b724d9cb744e39935a401c74f82e51ded29662da8a59264d37ce2db85dd20da4f1a6e2c58d0afe13da6ddc5a509ee16142f64db59f0a3e4c2668f70948f36d45238499149936d625384a1190d36c659f8b510a7a2ca2658c5b52385328e2d584f6948312942558a40991f3adc7cb82af1ead323684787bd200d317600a960098a7169c8a185ec989f22444294c4b8b4a15347e14c39ac360f5a61bc5b5071a0eac2ee8983130a263c7db8fc111864c9c42083d30f2e1d541908826986b0e34972940b130a263c7e088c329861f7c1e94c33853656d49364c31871a1ad4987959698371decb934c178e5230564608988973f1b545cf4c1386622e0a5fec6d510ea213a5e8c8732ca12f0683f8a32976b0e6444794a4974b5b844a142a791160a9a5cfc8872c712e16364927497074e8c96c47838db61e0c42b4b67876e4be252ac3892cad289e2d985390bb528862aa81a293bb017c9d8498b876a502a47fc3432c5522ee1e3901e915b0e7cb6148478b3a2f4230cc0290c311d0e08193568d8b0a84b3c45838e1e52ba278c37f008e1a9c1b682628803080c45d424d876e47ea08dc39b25e102a602e8e4681471674658400f80ca4d7a005c0a90ba61d0c005824d018602f4007811f034a0f0ca2d400f8152174c3a1824d023e002c05485d30e86093405e80c3018e0e6c0078867034a05f42e7811b0e621ccc2008887102220140518411091a512c98e8c13038a509c12f92d30b620e0487b40a390ce003c19087430152002c2e9824d034a535c278811b0dde1ccc0638401110e0d345ea93070b06211c0e291d327be028ca9786c5191a2a141c685b52b95211e97e8a688b072e7c4238b84880313c4a6b889f06aa5d840dc971f20d2089208dc5d310ce02a40078743001606942e784f129ae093405e80c3018e0e6c190971921be4804075913f092e227c39d811b08aa1f64408834d100a1a9c369825904a60e8c0c894530a5a10042c192372796103c9954583ae024c44aca4401a0223714303840f22f610046da8e691cce39947288e411cd610c471c44f1903a22b20c4c3f914960062051cb110a7a2c52005c743001e0c8405488670ba609344c585cf01f6028c443834d0682207440d800b0d4e1cc468482b3092e480488b95d52e56115c8b1803d11fe11240c492fd058506266e28b8503122f049888b828017003c051881b103a20141a0834d1022221c054898b0b9e03ec0be85d30e86093443391ff0e761bbc38086fb260e49042c189dd06e20d9c1bb83a30322002c16f8039091a288422484f1028e005c5134a21a5fa2e1416185b510c213c44ef956b16cd002e2c18321054a0b2c895803b09fa1124161890b150a16d443089e71186002c8e4857d0a5a3bacb80400b81a602645ef85b510c241bc00589e7085e230c1eb8bb493bb05f419089dd1441289e06996792869288697e8b85155216d45e08b972b9527762c182cb225613f42248bfb0585160e2c188479e46376c1018ee08b075d1c42340a38152262c07d85cf0ba61d0c126800f10ce227c86e839d0b060f0c9fb924301460c0caeb823d248256322c1c5d30e86219c44f80a9131603ec2e7800f06aa160c39987350ce2531a2c1c743001e0d542e98867113e0e74054898b01f609342c18731108a1b3c88b80390076))) (q (ReplayFast.packedGroup 6 0x34fc23387230d4e31cc64d873b1ae6363a64dcc9b099a350a64dc00122c61c2464d4e639a7e00d45608001107220dc6a7864f0c0e18bc690805b0c76354c7238d791a85391e72387e72012267473e4d9d80b635e621e8092990f32d469f8c7315823674317871f0dde1a9c2c0858f1a761cec6a98467190e10f46bc8d429b3b34fc38f86ef0d4e31cc5608839106e181c69d873b08ce103c6434d7989ee35ce2668c9a9a031f9c3f68d648d7f1afc6804d71907220ccb734d6d823a54826b5c83910665a3a6b3c3b50b3a502a63fc02718fd34be6698d091a95336e8c48cda98eb18bc63a42019a42080469b4d25903a35b267fc837106a195418287ce998b311461e875f185133063ed8d52997b00fc93e4cb983fe3d9a63ac001106e20cc94e955b0f1531ce00085930b02120c68484809583107c5608cb5186f000488f4ac1829626ee6828d46916717d4690454f862a122e41b88350ca622ca057d007275e423a000c001015e08442a786571ca226ec2458d251989122e215848a937732e46b884311ad51afe025890e8a9f34fc057854f0c5e17d22a7ccff015e08440fb854f0d7e195c2fa8e510c12351c3918665133a40243b38d3a93532cb459186bd15811d9e01192028d7f572405785f5907220dc731454f99fe02bc1068211000220e441b86351ca2153c2fa8d9d0c56181a2fac0af0422083467f86351ca200042a786391072164c1c185890b02355c6a5862b2d41153e2a787231a8d153e31a81f7107220dc69d854f27d6181a2a7c5930b021a9c24085ef0bea008c23383eb129a253c80489a91376267435f8d470c7219a43ec854f1aca36a446e87ed0a3a36422a7c7590eb617dc2f78581106a163c3b38c7518e6319c3ec879d09ee153c46e8da10fd2359a4d3c59d186d24262908908934b1c846a74909906e20d432a83130fad237641b88350caa1f32057c0af1a41036e41b88351016036a3fec837106a558a057c001015e32d23c6ccbd085a3302245c4231979036e329851d0f9902be0578fcd133624344678909201234bc31d87fd03ee036c3c6848b0d811e363c68d3b1a8645446a9478d906e20cc166862f0f261e3426488111af20b2e307842b22b1036e0578fcd133634bc31d87fd03ee036c16586c19ca21b043068d528d8334fc2188e670cc90b2e3fe80db015e3f344cd890d119e24248048d2f03ee35cc1658431085635aa165cd3b0c7619940268023202a01dc2518d3e815f34bc057814b886234fa06dc83710660b3440b878c815f07dc3fe8d2f0d8218ec02681db05c6338c41a8d3b0046183c4d38d53015e199c3b087d90fce355c46e8d42815f183c011899d13464024467901522b2269403b845b099233bc01f82cb0296049c45580db015e339417d8cd2934f183c41b8833059a18bc3c9878d09921f641f68ff71ba51b0669787fd03ee20e42c98837070616242c088330c621b04b508d570ec2354c166878d1022356a245c631106e20cc166879309ea13a4677848b1a851b067288e651a7e1c844d188cf133a269c318804d0c7620e42c983830b12160473490f9047e3a7403b801d003e334c6778d151a96182c34b86c112a2116cb508cd11aae1d146a94e9da1f208fc728811719a634546a5860b0d2e1b0422d840f208d39a616591bd19dd35b61ef90dc9a5f1ff410d8d469a4b10946c04d058c4a339a67fc0011969339e41c88372c79333600e801f1999335e324822898ff11b41f54c7b89d21e2a487c42b226122ce28e87d68ffb00041148649000208a43128c8e85ab20cc41a85eb113500ae3d48d671a5e0b946824001800200ac16a91ef0ca6394463c44ed89da1e2a16ac2d50002107c01a85890b1e016c3fe852d237e468489f47fd85aa00ac0008219041e016c20f80350702164c1be858f230e023c09080ab0032049c09c87fd1a76108c67f8d251abe335c67380531c96009c04d88b28ffb18c448742d58002107c10c820f06ee0df402b89ad062e1ff428f82d5237e44fa63ccc791ada108c6be4c79884e10b46b547fd9a860004015842d1a7d075e02a91a0805708746a34001843a351c0158219041e08740fb800080fb04844e440019f9a0ddc1be8d211a6e18ec7258cfb0ffa26748048e69062e355c173807d03ae0144672800105ab10f428f9042800334dc6ab87e3006a20d46a180011a7618c421c90ab092a101c63f8c7b1a9e1bcc82c8c791eb2073a000c001006a477481e913d19de13246a982d521c539a669b87fd133a402441c8593070616242c091ef1a86194cb508e510c5618bc69d8d3f1a96391c6a947fd9cd2355c74e91ef1a8500ae10c820f043a07dc41989491336351c6908d370c763b5c6a9862f1cd2355c74e8d4322661ff469d900f0c1e13241f684ed005633ba74ec63b1dae354c41c92a70fda34ec33491390c9a3a666a78e6b8e4234fa734c63b0fc619a4333860f1a76394469f8e678e4239963278d4e9ca320e441b86310c0d391e30984cd08ce0f9a6b9c60f0c1a35ca627c399189d024602c8035041e024271cc62d1895297e44a834b2c19294624f86b3014529365288a5f0d7a2932528c6b70d6a2942706c6450ca208926e9c63b0ccd372632287330d1936f63fd90f28cd719ac27f41d98c7607626dcc3792c4530d61d5859d186936ae379906e9a6312ac06e8d309b2f) (q (ReplayFast.packedGroup 6 0x42e60008d0d004201342c4858f0a5a4a5c17190b900f14b4633d8ce6a57f00046908d0d03f632d2955c81b0e6a0f7c44e52a7806e449a3b4c02d201241043b4875f03694a8e02d918689db000441b836f10660df431084ed2c1d4a5e41b88352a1149f6019909ea4db17ec3e6523b8976153427b4fbd9eaa3ef4a145237895641f281ac26304be028481a520b877e5702901c37906d60b5a8fdc6910c8e390c34651f18dd218a424151ef835a091a888c0bf2e953e165548ab506622a927bcd70116313db631580b69c6b02740034e2d80224442715c7472d0111b671a846d1c5a119c715446d88d611b47b64e359f0a38d42348f78a3a70cd41eb51c38956177a8d7c0f9078e40728d6c3c7257d46862e188688603183c180519d8ba241d28c2c88b1aa944861dc9120a3070cf482551718b6a4c7a8afc4ab1b570ed46d55159877e58ca7a0ce612d5e3d027f8c3bb1fe1450e44a8f20a27f1a0c39f4d6b8b6a35aa89ecd3111c541d643c9074a263222c8975121867a49c288fc759257143fe1ef8ebb1bba0814780506f87be08aa6e8d0ff20de07e46e851178732598a886c9790a724b7a87bc0fd051143ce340873ea1bf090478c4d1381a60492688c0011a2634442668d18a18f22f4421505987024162859d4e71d6d3fae7f59338a0df3b740fe8f009f5f086c1f044ed89da0b5a454c39511513ea61d8906e9ed706b470b4f69ada24d6a3f1c11f000d1f7e1d495968fb71f8c3ed8fab0fbe3d923edc7db0fd23daa3f1cf691f5e1f8c7d450af8dc64f5a84dc3a707a941de0639038982f305c2ef50598002097a826c3b7175d410e9c19380a07b0e74999501f80020e041b7825ea02b0e349a84ff781f206a27fac32307125a4c9f84d63872a358a7ebc2ad1da9118623084e29f8721cca2e4a478b662942520ca47093e29027cbc819100e455a768c3c91da13e4e83b83d29f03219ca434f7187960a327b3c9831ddf3eec9f84eeb873e1b5c4284ed9835a3aca76bc6590fed3b4e7f5935a9da31c1c1454e9d8dae4f5a749c88f130139a67e893ac9ca30eac72848a9867a22a2733c1cb05b936461ca8d909ccb1dec1ce82da9cc71c1439e4e518712594cb2c42f785260c9c3d182f69b4b19040ee4d91852e0cf416d4d8f852e0cf41dc83149b1b0d340dc82dc9b030ed45d74d738756502a6b8c9851f824c926b5c4a10bb9358e1a583e09a6341b42eb4d2f8b52170c43b85ec9a57128c7174d259fd642c2682c3bb215d33ce2d48cdd8b7e17b266dc3c52c613366b7089d699ab17242cb4ccf8b9a318a666c5af10a532f62db83af1d25328617187ce99370e5cb224c87876634c263fc39514bd31d61d583d287df134c1f74c738e8e470418987d30fae1fe48094c4f8862183c01183eb216601da180cea7084648ea17ec30105f9313634c869d051530ee2fd86010dcd30de8b880d1002e08fc0a384c924152fee02c91a480ef012408a843100ed2b06308866493770e4c35a859d108525263fc8627108a43ca30ac61518fd22ce34c965d0dc51da601683ec8d8316a462746bf8ca644e231ac04300024ed48ce4001800234fa317c7e50fda361c3238d8089171fa46808d9087070d0482c40018002122c21c8c36800326ec24586310bea34842458e510c9e269400085bb196a18c42fa86590d7e22cc2c485811072164c1c196a112920b343178635158201343b48077119e268c3604949996a122c72886571376122c7288631158220e42c983830b121604b50864f134a34dc690804d1fea355a484c5eb1a4922ce3178001022e34ba3b4c659091618c45608001003e1da46848f3b19e63fd465e8d628ed3122c3188ac1000200746668cbd0ed118be3178cb50002122c89586a707020dbc1318001091644ac21c8ed3018e411a3b3c4a1194118be35387670c5d1da666c8ccf19ba5bd466a476789163944682864f0e751d869ef873a8c5f26ec31780690d4e122c72886590e46103c2458631158200042c985810b1e411c9448c41090e54743b48cbd23611afe034838107060ddc5fd951c8c5f122c21a80690d4e122c72880010b7618c456083810b260e0c1b7837706fa411c944941b09d20b6c68289bb0bea193c39d872317f63102245cd051a8e1afc2fa862f0c120004803848b1a0a31d40348d3f18e62b043918d3b08ce1d9c804899d1aa61d84a8e83051aae18e43ed86608ec330ec334876108921fa46ab80db1a6d1afe69d8d3f09162b0463a8d051a8e1c8c3b39009133a47c4690448b9a96122c69f80011a1234ec2348cd2891734ec6828d4718ea008c0348d051a7e321c2248c731582000441a860f213625244a990091f9a23444ce88b3189a122c6b58c9b0e365c3a245c60f116631d456086bf1a5618ec0268dd303b60b8c3d0848b1e751afe4598c75158217d43178da50ec23cec48486be990f31cc5608001187622ce6828c751a8e352c101862b116531d66828c871a8e32d463a8d4b193720e441b862b1cca181a63acd3b158218dc69f87210c1e326c63a8661133a4024753805b0002336c6848cd298eb31cc41b87d918ea35cc3f387e11b4a36a46b58d710ca64caa6b9c8390b260e0c2c485811b1a364431587db2d42364a64dc05b006a00046bc4c87990e32d46a38d3b006a00046ce8e630bea18bc6a98e630bea18bc2c7858109ee) (ReplayFast.packedGroup 6 0x8041b785811066163c16c84f705d630b46628d651a5a0b9468142eb98f201f2120c0010cb2088c100836f0b020df42c7899705ae4a9c27c82eb042630ac4d6824085d7265c2c78581254e13e4000837d06de0b5c1c0883710661e4c313825f224e00c415ac0db16e909061be8377062e00041b782d91a220ad417584cd1aca34b41208da885d70df41bb83171ac2349c1208d92856b0df41bb83171aba348c6ba824183f2309a03ecd470042356c41c8837106601f415a824105d6206416a951b000234dc686826d196a34fc1028c29084a459c69d42eb9ab600842c78833106e0ad4120858119ce188c27b8d431aa634fc1368d3b196a13342178c68856b0dbc1be975b19cd09b60008d371a1a0abc6a94241901a583a109c0010426343c68c82b119d5084e67a82af056a33c20ecc61f0425036e0008d0d19a609046a5407d9a8e00846ad8839070220dc1bb80db029e09b403e864b042e181ca3a809529de188c090828b0dde423c0b481d91a8634fc2108d3a83b32da4a4d8835179901f66ad802101b60ddc1be807d135a0c5a03ec3810b2616241bb8833106a0764175889b0e660a1c03e849685d7076441c8837106620d417591130336067404a92d111390bae02b8093011e067ca8d889c83b3015c41c883705d60764889819b012a19fc67342eb907220dc419883505d6444c67386770cfe22840cc809485d7015c0ecc1d9012509b695180010b260dbc2c0837d0b1e20642f582d509da15a439a82d9090e3a1427f80330f29036e6ad80212546164c2c0858f01b620642f582d509da15a43998735090e3a1427f864900b6464c0908a5281b700846ad85930b120ddc1be826d1002036c18a821722c6025499b869084db163c2c4852d2431084e39a86e483b319cc8cf40db90024a5a03bc0011a19008600086190042184468640219212356c10983ef0d2a036c30c8bf71256348402682e30002008403b89a3119e1e349488d1a80ef18ec74c86648043186410983ef01b624245fb892b1a4207640008835004226746e987a100ed008613686190426348431d904100422542136cd5b04260fbc34a80db0c3224245fb892b1a420bac177863b064220b441988350e8a1e6c3d38667192e3264623899b10220d3c7e68cab1b4e320c671826d071a08c685283d08043356c10983ef0d2a036c30c890917ee24ac69081d9000220d40108077844a311a010c63b000220b43d086671336268c7e688cf19c61bd41188d831a2e32a401081b520be01dc1c784009257356c1f782130d2a353c484861901b6000449582131a4124ae0268d0d0c6e076c7e6899b1cd62b02484c1d919691e3640287fc83b3186406d8d5b07de084c34a878d0002348469f8d0d1a9e33944d2861103fa09c402881d88f1b048402a80011a4234fc686863b134a07f4560808f133a00dc01890091a763a9c669461987de351a06dc3ef1a8e186406d87699a7e10b46a140db8fb234fc21180db1a76355c3b48cc08c33084c1f786191ab51da641b88330c5a31ea331d69f1279186634a80011a4234fc686863b03fa2694218842d084618443318cb51a8634ec4ce899b103a036c89990411f9a355c6a98619225a33bc67d851f23711a566a38d3f0d2a10b448446959a8e34fc34a878d0ed124264848d428f1b00046868d2103fa18ec41c8381106e0ddc41a84950c9e0a14672871900a21c6c4848ac11a86266c3f08fcd1aae32840ed476996561a566a380011a1a184469081fd0c761bbc3ec8811100a199c6a98d57133a266c8208fcd0c3244b46778cfb0d2a00cc4cb834d0f291a564d188cf13363f344ce90411a8e000468686111a4207f4652882d106632d4112802119c6311403b905f036a08bc1c984008bf31e3421884331af9084e1f78d5b0ed2351c48485f9106e20e485d8609092a34fc6a18ce5192a10b40008d0d03ee084c65a802100ee233c4d186690d2a1f6467f8d568bf300046868d3f106e20e485d88350e361c8ca9f8d4b05060d7c3148ce51aa634ec4958423005a17e464a8cb503ee242403b8d4322de23223b4c3ef0ed23a646a347699ab60fbc0008d0d1a9e351c31b86111a7e42e441985f5192a07dc1098ac1196a26748208769004206d469d862d0c52354c6a5873b0d2e59ac649476980023434560899d208240243088833005a49842338d4b059606d431384c91aa64d4c670876917f6350a64ac067211e16242c791b322b6325285cd0b91a8e34fc2118d3aa173351c69f8431085a32d46a180370426367264ac9090a593246000838106de09748bd9058990b1cc4b4b492b80020e042c9836f0b0220cc241892a8bf3016c1c0858906ee163c01885f9190a0a14847821323d2481c6ce852c990b00c492f4bfb903a32522fcc839106a193c38c43ef9ab620e441b881b190a192c10a8cff0c0e1a4465b91230c12188c39980011a7e34346a78d4b1a76354c6ab802d0d2e119c31e87450bf2411493c83ef084a33bc5fd8cb4990b356c41c838106ee20d46428649092a1ccc1428718990b192440d85930b02163c4848c9122ce32dc89184f70902350c69f8d4b1a76354c2338421099a3212648c909103620cc41a92ab043e07dc0008d431a4234fc6868d4f196a352c31f842f00421c7c9378ce500c2420485c89ad1aae32443ee8d530c42339a648d2d11921)))) (q (q (ReplayFast.packedGroup 6 0xb6441c83810b2620dc41983bb07c20ad444b85eb1132573c240878b028613d40a0956b184e036c5c98a0d172a2e3c30384a308da18bc6af448190720df41ca800105b220cc1dd83e1056a2264ae782d70b26160431687890902307c06d8a6a856b11941ca837d00020b5c16c88390702164c41b858107760ad413680d105160a1485d835f2abd0ad6232837d072a000416c82d7107220cc41a83bb07c20ad444d952b2b9e1dfc3c080db0b12297e0008839106e088c0f186068b132dd4aa1951c856b0e541be800105ae0b6441b883307760f8444a85890066050c3c5975b0c4e547411582b48b130eec1ca83e1112a11941be800105ae0b6441b85891066297c0a0812d03461e2c0cb975b0c4e036c61182830e75308e1118dd116e9297e1dd84650702297c0d18c291843515c1454a5f872a0df400082d705b21e240a34465872a0df400082d705b20eec1f08021107220dc4198835033e30842328781028613d40a0889b14be308c614873b0cde181a614c8370df9309e13690ef184b42ec1424c2390720e042c9858110661bac39890ef0905297e000838120b2097439890ee88cb0eec1ca83e1033e30841be800105b220e41c0883710661e2c52f880d0ff2308c82c846504b9308e1be800105ae0b6441c83811066573c53580db0eca4524091826d028e49c41158015252530861be800105b2164c2c48833106a1dfc99b889a983f5d343b28f5c9833550c2244bfb802600340664bf98a6a555a5fbd1df03152f362d283f1201a15642c684f8970b083ca774b6984762e12560c621201d2aae2b7886c94a716cc20049a58986058429649978f8a1efc303492b8b6e4bfa484c38d261e0f5245ec5af0f0620cc0be85cf15e612f42278497117a13b426f8856917b113c24b84ed2ad517662da8599117a4c9226bc531096e17648ea84d68ffb08cc3fe482d846640743fec2851fd23db412e44fb8b8622141df886c888f13ec22384f68fd3172443447b78b5246623d3c5c30b5221b42b7886e8f371c446a8425184a2095c1c2478d85d20b9477342e79d2a0b9c74547698b9a421237ac8530af634cc4364695814200e47e24667a2564ac42424633873e5a54456900b0c331b2c303456f8c9a15bc80546118f6e4f022fcc645241113b634c864f0c0d122e1c69740880316642ed43ef912644fa1f6c5bd076e3eec7db926510c2035c37793d487a33d7c7d282e71ded0bbe3a387f90fa508062e684550e16125a0a5c7d31b8e1f32057c03d1486102c316885680fb086c914402b806e016c21c841d215628cc203402180560bbc010807d015e1964000822324c6052c65a402b87a202bc015807d0cb200846ad800107020ddc111828507da0804690883719ca09c46a7851d238908063cb802100fa02bc100802b0a5e356c000836f106620d41be8c251846308420083ef05b230643ad848a8803008403e80af040220cc6118835184a1e5c177802b0a5e356c20087e90917122c2f58c1e891716742da940b0bb60d64aa944019aba108c6af43ed86ee000432c822304020df418b8d211a6e30bc6ab43d1804201f40578201005619646ad800106ee0df440183170446348469b8aa705ce355a177c0af00fa196401080010446008403e80af05dd0b562ce85b5218d09b601c9280842704840c79506815f356c010807d00561964000838106de0ddc2c0883306fa195c2fa908f00ce2de428e80af0632404413682d50e12084c1158551230e487412e86e90c660bae01b840485ab195c847806706fa0ddc5bc80af0a3a0c64808865904da17d416a862905d600041c085810b1e08ac14580fd232613fc2f5913485d72de4994838106ee155414580fd03450b56000838106ee18cc115828b006e03f4047426d8bea203c31382130e760b52109c37d211e14741bb865716f20c64808870905a900ae1f68021005617d431682eb00fa0f44000837d06de0b6432c826d104e31b410980410b1e423c2c487950a5909b603e802107da00ac2fa862d07a200041be836f05b218a484782eb0b1220cc41a858f0f2e26b41368c6f18da31c43de901126524f5c6038c57279e24a41c989cd01ae4ce463383fb2bd231a4a038c6a84db17d4316826c87db350c0008d0d004234dc015908f0cae0bac03e86590042000441c858906ee20cc41a858f0fda081c1f6822b200e458c6228c4718864e843de8bf9104e4f3c9f3876d139a30a49928c3c87db01f410387ed005617d4304908f0cae0bac0108d5b00020e041b78833106a100469d802d091606d44819041208a26741f5866908b61c6c6a9862707da097c3bf8c5b113a226c06d819f01a1122e03e82eb004200ac2fa84011a76423c32b8d5b054a354c1f6c02d040e49243f685030c1220cc41a848b0dda13241f6894f2012400c4ce85430cd2174c38d889a891720e42c4858f0ff21db42968cef0066438a200c00106de0df43aa82af05b22bb2175c76900f900ae03e802b0bf20baa1f7d21b05ae43c21e8c48b1a023582177c20115550bae010807d040219640009145005701f4010802b006e000432c82232239090688891e0805700841bb837d1ab601f4120831500021964111820105d60bbc63c802a85df1fe43fe402b906a311c1bb837d062a30b42c4858f0a5a00ac61f42eb80420ddc1be807d04820c5400086590446) (q (ReplayFast.packedGroup 6 0x14c8a75085a2d6214a836c6a72919417e07d81a8a0b33c5c75b81fd1dbd413e2d7965491cf00a447347b58f6a5022433c867225121be46196e884ef08bc13b458b86ea162c4375043a702410c7c8842b1c01411635e90418b4624224d9c6b5136540fe1e696fea01f16942ac85ec9fab1c14a534fcb8eb64fe2788cfb71f7616f4788818a9f8b12ac6cb4f938b3a4b7c9924f6d8736371a7aec59d12113c4698993c69dcf12ec2a6852c9dcb0f1c6414edd837a4f5a01fc03f09f93ab62d287b69d3b03f40d04e9991160e64b204e8f8b5e215a746d30723b221a2745c73f0d321d0266ec89319b904164448eac81ff041407f80192b565a6a735c6831cd308a401a82229bc70c3c1848384825304a402788a69a2b0a9468a47d5908a1f526e9c29d26c134b60338d2c9b9f17ec2034dbd9466423a6dcc043086e42049418a332511239e09488e69b5312f45794927904a249c4154da78c42187c4274d938b861694347868b0ab222042f64d83859a496a6bec023085245da6bac255049e0c2a6b2c011001a05ca6b0c12905d2056a6afc035249d35760bf931d09e1355e1308d538b7612126a8d5ab265120b61e08233050a07a4419839f105a4c740bf9620905b0e7c41983c1046613c482e882c9a9f0cc464a4d4ba1be387a655c6e119563f926a1c3c52b6d34461a08d109a7f224c8794251800209425fcc3af17f134ee0be94d498e719546394d3786e236e2522c059148934b600091f6949b1694526448190ea1202694c72f2d9d26962e589a49a4f0e5cb0642c187920b02691c3b9230534862d2923a9a3700e43ca47838b5e1e0a0dbc61d036d34663108dbc8c2321f43084d178d9a4ffa688c3c127cd343e2e392e89a1b0e9ca4b4d03ae2e413a507d3df141d34061c4939e99ff0f14b444cfb8c3e5a7267ac393291533c61a094ba97a7187c5e94cef8002373a675c39f260533961e2953c99c721ec6944ce19466334e0c0817f0832444400c83fd2141333e2e4899710d933161cc83bf1555330614f87529883129c2558c40955721e4555907499574a741304ca981ae171caf44ca5a5b241b45b34ca190ea529264cc95d25b10a361df887f0519325e3cb8cce992b3e4c2ed47a790ee1e9a649c0c72961320e419969098f70f04b694c79823e0972638cfcb26b931be1cf8e9c93b716d44ed4c6d871248da635c00b14f931a6167835098b714c47554c57ab8a4d6a621c49528110ad619f82b4985f170c6174c3f910244a261ec5c326dd30de449921698670e341988e6912f130be4409216985b40145134c2b8a723aaa5fcc15517f130a693295d926b52ff62d78bfc984f14fc200462f8a9a18ba612c59d0bb509c61388ede984716d44304c1f9016455a60cc40d098d2e4e2ce93f8971f0084519478d8b6e0bc61c98a5085cf2e3c17882e71d190bc6178878d1db92e3e782878d1d292dd61c986b5094a028a52fc6ef1e8129362ac9198945f218438f85dc83f73b0477281fb1bc528ae7598dd503f63b723dbc5c10f6d28a619183d6907b060c0d047cf80422bca3dbc8930bd91a961a38687104d18be2d28cdc8b2716942ad85ec8b1322243db457f9146402a27ac8010d151206361848110de15ec2c3900b06d61a92240c36706e6402c2bf86a488db500c81f42fb8f8a1fa2162c1bb04410b063838870856b077c82540db949a28a451586b3145d027606d84f1077608cc1ca837b056a027416b40db81b60eec1198fd3058212041dd8395056a0b0412c82dd046650ac31382c52aa2042c08f8ece858b0b0415a83bb072a0f8417d82c504b252aa162c3bb05f60b0406d8fd51fa608cca3f8fb52232286401d8fe508da0b1498e42fb85820eec06d8fd304660bec240cfb5038a00ec619446da18a2fec94942fb85820eec119839501b60bec06080c9058a36ca17dc2b50582096416e862705f60eec06d8fd31faa08cc1ca942b28fe0f841e686e30c021a64626883d21de035ca7b803d27ba203493d878b14fa17a4442939512fa29c4542892929fe1e845f242fb87760e541f0889914f90b0606d8fd507763f4c11983951fbe09740e182c12896040c94942c1872a08cc12e83bb24a618aca1595b521a6017c7f842b58466036c1ca83bb056a51942788384856b0eec11982b51f6a0e5406d82c1070a027604e82c580c2019c14242b58072036c1dd947f046643bc1ca86a70d32011ca1582b508fe18a417d8c24856b036c35380471faa0eec11982b50dbe0bec142900708da08cc1dd8395056a1b7c17d82850c3e17ec06d86a7008e3f4c1628fd52856096401c947f07c207dc9ee81e10246023c0a3841f0902225c0ce85e9110a48ec3e7816d019e30dc7478f111df6487c7854481856a187c1dd93dd024608cc36f82fb050a078401c808f01b61a9c0238fd528fe068c952932888db08cc1dd8395056a1b7c17d82850c3e1b7406d86a7008e3f5401c947f21de0f8439885eb028e401c9ee81e10246464cb2f81a30aba029444d85d109b9119687f8465040e56f2232cdc104163aca15ac3bb01b61a9c0238fd3007230ca06dc3bb072a0f841be8833106e0e04000802105b20b5c23280db20b2097431382b50f16290c407880d14be306215ac39506fa000416b83bb0702036c12e876505b241643138837028213b487740db88ca0e541be800105ae) (ReplayFast.packedGroup 6 0x5412acdc17f2b354e1692b852d270a1304a6c5505aa0a030400c53e5a656181c0e293e49de33bc41728f4eab4b081447e55a386f240d2ac9d6df13ed35362db8d4caafb109c7844b358956128459a50f1a1e255f23b3c4ab0ecd43c68789592ab3305ac0b18018ab272c2c1988ae8ab1b386cabd557da1e22bf24a2c3ab130625144c751838682460a437c86f13cd495e2be9256a1ff1bbc5d750f1a1fe43c2abdc297063d536636f94d8aa0b541400c55678f96558e3e18606a8ef51dc64f5561822e389aaafc77b1fc935a62418d69090d556e407881d05b5555e677825caaa71fe440282daa9f70004a7d554382ce4e5c7d080aaaa7b518c26189caaa57146ca958718a25b0f1c8965537898214b2a96c74b104d54ae1519490aa3b28cc7438020aa2312ec3b692d32a1b0fec651550982ce063c9cb95059f424852a80ca411e4153d62608752a9df1b5c7f454e796ba14fc5a254d5853a320a983c1b918dd297698391d92415293e527849f14b953464c09496a9930d24aa754c78ba6525aa61c1b91fbe09844229458a977160c84154b1aae24722718c7850ee64e3c9ef866f0e7d38a63bb876b10264f7c39b4e159c6238a42698e14a95f3c84254c4a914e952ae00a841ca6db4db41425123910e0e7c36b8eeb115a1dac8915487889e4264ab044818e0a521c883900109020d9c3d68d33271e5b02a53c8ad1a651ac668b8606848f079c50741b18d6206c412354a18cba4bccb2687f0a6a721cc9a95499826a562a124c0b30d6e092230cc6dd0c31525e75285631e594e1e341887b2002441c38287ad26561ce297fc5cd270e21b472186df0efe4bfa835c5ff20d552362cb93358ea2131a94bc881266943f641a85d11b524a5a4e0d0fd13814da644193689f030f247c0548b8b3a177480293388fef197419987f6a8ef082caf3492b8726309a462c5b7118a24aaa37c89328f551ae0659422a75b1c241f742fd8e121cf417e873e8d7302546df46ab8b7a0ea485085a3071a24249fc83d50d721aac49d8fb7275a4c9a4c9c745132551963418822a8b71684b53544d87e6472282ec83720b9511e8df8015098d50f605686a71a194e269c48408a86b1c249e9843b0e7d47ce8f9816ea85f1364579542d868658fc1b493c4a8474f4498a903885fb1a9c023861f072e349c11990d31fe21b1c10a864b285e181c41b82fca80f0e5c98153efa7a2501c81c4fc78042272a7d8c6b309463ec4394835d06b23f1a864c39b27de06e40a190c8a837169c2af916aa80f5ca498a53ff878a4fa64409486a453187c91453e78abe46629f1c6d928d54b9e14992e6829750ac0a553bd872229429d7c8951ac54eb69ad87450c7a264a8bbd17710814ea60ef8cdb01ae51ba9ccd1212732348a9d3c6470e7d4e8e3418d1d03be0d1c111937b1cd6041436781cea73f17349c3539b90e622b49c353898022131a395c4a50e554e1ea80886ca7070eac7d9931ea703156c61b536d82664db2836c59d05aa41b45d74a2f945e3d52613d2cf200a309a9b7c3a720f934de0998d051a6e4db60318172a6cf0d2c04e535f8d0242029abc32b07ad4d4e8008632a66b441c38287ad20024cac50786770e6d309649d8983139a0f4c61287eb274d4b16442901285db0edc418817b1f763edc176892e9a0f0e3496283d91a0d4cce819893aa65b0dacb325313945e5ba2987c8f513be4f1caf88797029e4482981c8952cc93ab62ad8eaca6030e347d8505fa0be48aa97fc1c527d14bc63e49120a4df14bc93752e98e16333a972c6790e814b7e2d69083109d31263c08d9090d33124897839d0ef615f42bd86cf0d861bd469983710ea621a437f938ea5a71ee43d78606a5a308e4ad552cd89765ab2958c3ab2b324c7a955d5f92b554a9e1e287c110e14a962609452a53b1be424049c588aa1b2c4e2529787f60ff43cd926323014a463ee8840a50316e4b3d52798b964e5c0cb4c439886347a937d38927b537166e2848281e70f2c3e494d081db03cc0764c2d8b3a30b44bc5263a4c62bca8e1c95d2385498e25f9462998b16b466252618ba22aaa92fc5cd1555494e40b881d10a5380e21a8439086e380a50fc05b143e42aa924c05b237d48fe43b9012a47722446aa52378832023a914d5150d113b9e2df8ee6a43f008494352098a124f1a8fbc44f0b4e05f42e0932902164f5438a8ecd0a4a00842cb51df911235528eac4071a4146e62028403001a287a8cfc0370995464e1e487a6a3070a5ca6951778eaa210c35394468bc317843034489811612228b7c57d233145ae2e1887d0bd9453e1e287a6a28b0e5485f5133837a19ec115512da8ae065a77cca4b2a3d08c61d58831045e0e2c1184c9f9eca382c0ff8ef89917322c64f4995932a3e1266ec55519b9448e11986fd2932582288ec3c126d915ae2b6856b0f3e143288cc6c90c0d43fe195832715d543c657b83231639438e03090808c3b16a442b402d805a1872143c3b9278a4dc40ef83790f2e59cc14350df87560e3461a859d07a61f943f592cd2de535ae2cd8d6aa18f0f7c04e4aab877e0e642d78aaaa183359489350b98b761e049444fed9fda2182517c94312ba24ec7db83ab0b6a16745178f5ca14b03e414450a18d6641023d5c7450fba1eaa0dad0c10369357e32388010d1131661078d5e8c3b316430e923e80a7))) (q (ReplayFast.packedGroup 6 0xef431947939d723b840fe8f228c6705f420b86330f26063c92b46b18f5e1ac23c9c5c7032e48040b0952a858701b4b7f839725ee1034b7f834f012a0d2c161806d072e59942e387930cee19b44048815141e1304a7a852d06f240a40c793852742111a9dbd61f04c54e860889201039a1cbc12f53858f2620242e3806d2dfe0e5cb32834b102a0b0c3368677141e53d481484c10a5a063c1bc834f20220a3404a8111039a097c36c9655283242ca3c9c06d05861e4c20b87411d165a8c3b688208f275bfc03682c30ba6068c1a583972cca174c0be83bd0f26171c39f87410db21b4c99585b12c7a123441b8596a5ef174caa752739e2a3c242148dd8a39f3c548c7d57d1e2d42be7748f3703fa3b12776c627239d0b0e206806d05863c823ffc83729b2407a358c7b90ffe1ac264fc03727e92f5ea6c94129443327ca3b8def04063bb2358c61910a101b60368a210d612dfeb55930894432884401c51f26511ac60368a2117ae5bfc0368819103a203c40185570aa214bc4458895051a174c5bf821d0d62025485794630d8a12548b184171dc6536462090d9156542be8578dc8a213458c77150afa2c6105c8c794d92a5e2b6a6e4c0c904c2070c6ab46b1adfe01b440e8b7f020e2f5c40c880f1006155c6e49463011e1b148378229037a125432b86b09b930e5c06481bb1546195c9c2405f80be01541144bd780da155cb7f888b0aa2174c2d8817d00422dfc5e9c51313952dfeb7f806d077a172c28f8196954706ec11148b384660e5c97b8ffe80db103403641f1a456068a036d6ff03e201b401085d317ae08cc1cb8d0520fe068c5768de3232107c603680952dfe2254bab81f115460b0e25584a7165108760c781a283e35d5c459806d043a0084b7f88951882174c83f81a3031e28cc0838417058607c474d8ef1231e2a9a459c06d012a5bfc4458895051a2904bab88b31547458c77190b30c4a49ca459cbd516fe58c4551421d80da5bfc2e98095257608723ded7472ca1087603685d32dfe225404a828d1116068c915901115da0f7c520821d101a1ef4a978bd31b92343a3dec111039a346c8599655082e4edc27e421d8ba65bfc44a806d012a0a3444581a302222fec576907f07b60f7c0108397043a1ef41c288b30a56209a459d52f0efe28644598d0e8f7b0de411a973a843b48ac8088ee302c2172c68d9655082e08741c296bf2a59087611b8fa1007a1db427e406dadfe174c0368bd704390b1662686e2843b341411991a7069e0eec9b38021111622541cb907f03462bb41c285cb2d7e0584151874b0bfe1814413821720c64aec857406d80da0b1410e80552a0e023c2e580c9006e598436686df031e442210ec2c500da5bfc1cb87bd101a2004339821d270a0324265538584c20974a6c837929e91ef616296ff0ba61ef45765109882e4b4c9c24aed83460f6cab747bd869e015c04781bb044641a40d142c580da5bfc2e982c50f7a200433f867315da345e30384951a2d2bb626081a3031e44223dec34f0452068c0c7952520221ef492b42c580da5bfc1a785d315da200493e85c703460f6c0cb89a520d20b14a8452bb822249f6064924495db5bfc2e98aeca48b0304742c1a307b649e2576caed034501b6b7f888b112a0e5c922867f00da087474296c7239f4aec1304e85a48a01b4742821d0ce619fc40696ff112a174c445834f00420e5c83f81a307b6172c915819702ce49f404784fd05ba00c42d8963d04c2473c2cb4795837251647ef40a58346063cb5b406d8ba65bfc445834f112a4914406867f0ce602944008a4103ee1f640d189a528c6006c0dd82211d6e40441718f1d00da3bf2052c021072e044483f81a307b62fec2e5922b032e07d411081b90376411c3ca963d019a13f40529472a48b5bfc2e981a3069e0ef492284bb2742595c0c796b700c24044a7294d30451595e2e5819702ce41a411495878446534e0dd808ea48b0e5c1a7888b0b624914a928055011e00c40dd841704ba561c1bc94d2aa4b05f4010906f037654f2922c3bd0b960d3c44588952456065c0b38aed011e00c40dd82612b0e33ec9224aeda4560d3c0f64adbacaa2bb40388adb2a4a2ba45868b0f0bb22c0a56dcadb15a22b9c2ec8ae495db2bb45978b2d0bb22c92b2acaa5155e2ae455b82c30bb1594e56d853d15ad594655188c5150d5936131862b04b959162c79685070959062068020a46f103491b563d89825a14b1cd4910c0d58ce0b18fa11bc558c66d58ab8a0535a142968419205158be1c88bbe9be310cc2138df0ac43127c6d54e658ef65884732562b8e7e1cf4336932aac470b6cb10d5f921194fb62be93ecac37105c507560f8efe19dc4154d03880618b4681550d8f125432b00c0652275517e388879b29b250724edc4ab13b519f60e2877f0cfa517a5e1c75927f1288e5118bc30a7e2f22a88c5512d6e15443dc9510abcf1f2462155e5910e35527b8c87b1ee1577e3128688abb314746214ee584663b92ae5c8731ee11e4e30185fb0f721e4c41055c99e42398408a8de4ab8b19ec39d55c18076431239cc6d7115a3bac3b58a0f27be19b439c5031a59a40c2adec4c1141d355e06496611aad528e7dd8fb724ca528c9ad4fefa2ba3fbc27e49c5873e16b425d85c70f7e1f144328619138a56de8418856ab67123494355a9a8c6) (q (ReplayFast.packedGroup 6 0x49e422b954282b3187cb09412f8a02240416e40a58b92408a00dc40d003501762608cf88037171cb7f801b012a0084036805d111e1a440528a411882113c37091eb1fca16bc8e480c91f9e13bc0c381ee80bb02942e9801b00ba0254036812f11363b3c2e98c6b004205f40c794190db2355c5199463012e15a40d98dd326c20a8434989a4814b5bfc00d809507be0294534412fadfe006c04a8879003601740ac806d2dfe220c348812f18820f7c771412f803601740ac806d2dfe0f7c09797650f79056670d9732825f0f7c0c78107025e5d9470d971c825f5c4caec95e72022579c74d8ef1154d020e2ff869280bb006c04a85d300ba31acb7f888f1106006c036811101061284253812f02b21ccc32481cd220a458c3478c8b18ce3224310875b03f505661ef8ee303e24042097c9332e8e30746228c47220a0ed431985b50dde04ba041d6ff07be006c04180a5a2c65d92041d6ff00ba223c00d808280bb006c03686912dfe0f7c052801b00da1a44b7f83df07b6174c0d1806d248648ac8088ee300b902968848c408123082c6ec40838f7a01b4b7f83db24860176b89851f1e29006e2e981a30106006cb7f83db2eae063c02e8091081a015404781bb0062098436980a481230174041801b00aa5d5c206808f037600c4130873520222a8a02ec083031e5bfc2e9801b00aa0f6cbab806d072e017471581bb00620974130837928fa0c5444d81e70dba33ea02ec01b00da5d5c041840d00aa023c0189011082e2b6a00dc5d3034610342e9801b20fe00845198083031e5bfcbab85d300da006c02e913307b60244052cc0f0632105c64e409181065bfcbab85d300da006c02e9135111e2f5444194190042063c89983db2a3e02443cb8a850b6a17744c18fb710be0ec45384091a0fe12ec05289cb082e13943628a0e80bb017483f805f881a2e3a02ec1a3081a063c83f83db072e0084404805f0122231402e409180421f245d3889a80bf063c1ed839720de08a40dd81bd03ce431467d905d04c60c2c30c805d9886226a00dc0832dfe5d5c03685d300360e5c83f81590db2407cb30809100ba068c273868500be4f7416180971ba5139e2b4839702b21b6480f907f01220174b309133036502460ac80910ad21a147ac8edb045102464e481590db2598480f913320fe0f6c1cb80910367041cad48c6b2c36269404b84e682b310340ac907f034600840b495e7113616bc37096612a79056620688088037103401080832eae5bfc03685d320fe15a400d81b3034644cc1cb805d09f2223c0ac4aed8e6a19c467d826289f306ec83790630ce256f202ec05d031e4244a898de30e6a08a20d9d6ff0036223c03685d30ad241fc010808307b65d5c1cb89c9226a02440acc5b12a79024689996c518d60244b1e96450ce2017c84840918b8e14b420c90db2a4d006e03685d301065d5cb7f850314822024171821d1d22006c0d190c52bce226ca6180971ba6518a00dc1f7047e006c0dd972920de088475b81830c961a2430481590365020eb7f85d315da2e8404880830112541400b8e8481232e8404885d300422f02265c4bb09f2132a5d0cba124563b3a5d0c5d32dfe5d5c576911b20512e6e5cd8ba0a23710341ed911b011e004c742511b837600c40d182610e6a595a81ad11b2436215a27cc037006613e2814caed2dfe5d5c036903507b6016c20b840d2052495a576d6ff0ba60244576927d11de5472576c5d303e22bb2831c5c70a5a303e20b87c3141d2e9e2d687c30f9618645d38857061608dc8414aed881a2bb2604cc0926ca303a576d6ff0ba62bb4b7f975720c644d48998407012201b42e9811118d648dc90090110d6148de68d84bb0a3e13e289ac00d037641bcbb18220a0c75d5c0368808974754545d34b9b974625e45cd4cfb86f208dcab183189013404440441ed887607b2462c31b0632192c8318379053e186412f46339f8218ca0f6c43d03d90246048806d0ba644d2048d6ff0ba6024446286d92cc2491436c8261090a103494448c58ba607c446280912eae01b467d9035806248da715c40d011d33ee67d868503d933eea0c8a231e29327614f8a0e918b1034b7f81110122223c64e83db2eae01b4a0c8f152ca62314b7b96570e6a40d266bc1631ba52f261308263037206f41bc8fa12c7a04e256dc1bb15464554130480999ae2e9a048d6ff2eae01b42e985c7081a10640489181257607c491e9011179233ec912958681232b6c2e396ff07b65d5c03683970ba6105c20c8809240203ac91e92572046226ca6180910faa18643e18cc08123098442b81bd012238ac3c852578832105c80890350b8e125c22b859519f61a246878223154609441508018a06b10645e448098832105c56d96ff2eae40a49158a4100da202478a50298dc648f45e446e399f61a6437188790e312f26a69826095b71034bab806d14823c5420b8adb174f08a4aef822095b741a4404d6532dee037472b46b18452088431292248c672e9c5e442c39f4240d2036d6ff072e174c03682c30466591cb3291910345155e7ff95c104bd0b0e03696ff072e174caa782c30aae01b43198d55102e3baca804633adfe174c03683972a9e0b0c2ab96ff069e02541a583450aa214bc146901115b50b0eb7f806d072e4bdc2e981a300da0b0c39c96ff072e1ac4b32834b051a) (ReplayFast.packedGroup 6 0x346c98e92411fde378c71a906e89e712343ca8a59010a31649da82d705b213cc9254a59892a43f409281812e991d2e1a183bf0e964834042801902464cc226ec89b077e029480883df0e96048418bcf1b04e309c472b41f1805a066460784dd0d22418c2ef89851f82174c623889b0b3600b40f88a5d07be0c5c52c8cd6862f174c44d81f114ba29b42e9889b10ca1a442e4831714b3416452c9764862f00842cd8b612ea6053c20c848d092a44ec52583170246024c8d28007006a5cda18bc5df130a3f04092931d15424ce455b41f18ba6226c43286ef077e07c4536916307be166c18d920d062e053c0b5816306d25d4c5b68b61263a0974bb2961704c507c61df81f099af2ad45528979156d303e2e98c47113600b41df85c910e2147478a4bc98f12050cae64b6587be37447718a59806a1064049480990821b8e1c88b6489bb00b41ef85d3188e226c01685df130a3f0401090631e2a44243888b79092a106424688650dde262446083bf0b920f744048123010a001c26e8a590dc62f246074a598632335c1bc8a58901310644c488c1130a3f04404812506320a7498e8c0fa1b6303c5354eed810a04923cac1b9263a52d47768794a2130efc2e4851d10e143f61a48395077e1d2c09288092482378a5b6c5df131223045b68c0f1511436e564933916ad40a635986b7159907c60f8833d24e21c44a3a5023911e0e643bd912f2982358c1a583712b11311e2068c67188d2b5e56b854115c5311e0169023188d3e6e597853d168936c62e98db0988f10346238f9b20522a12831c5d30ad23c5281ac59b1b5629fa814c59b14fe36ac5365023911e3c825acc49f16b13f3e9c694529f3700b42e9828d0b9221e4662840d0ad237345118c471f153d7624f84a114053bc653c853f15012f5e0209034949f113c5eb47678ece293a6bac0011ae9135e2d984d688cb0f7c2324b7f8a362dfa272c88309c93b6e36995c489cf139c9a342d185a253ea17ec89905f93a6e43994a69d0b05f487e4e598b9a4e6a529c53114a526561e689949c8f0ee48a24da9906e36a26dcc0011b7138ae18496b89ba70e24b174d6d873e53ba6abd4c12245120643a84809a5b006c53d4a1f8872287a434c87310d133ee21c919e99ab01546b64c9d8466469a560c7fb1581322e9da8d2c856b0f0415a46f590e61bd226bc59909ad2fde1d48bf698430f1c6104c89885a391a600c3a707523002016c02d14ed31ae5aa912916b9319e24c8a74988f127c24c8b28988b022c005402d805a2e9e24c89bc974b16741c68c9494b302ac00c49c58b6e277c47a8985278e4d6caf892650bb61e5c377814f01ae49ba4acc39d271a214a3dac59b14ed15d6377901104e23c6a237c3a7188907be4c788c3188100b691896ff03de00b45ea8a7315060e34237403f818600fc13041ef94ee29cc2ba802d0f6a07ba01fd047007d07be2e981ef114a2e9c06a4575805a2a0a2b9d48b26721af42b9895883df1c14206925c828f0a640618146805b29b4b7f802d14e607bc5428a770b6a166c2ee8dab131e29fc4618739188229aa237d441150907be07d922b005a29cc5428a8114ee29c43d0859b14b100b653696ff14e6271407d922b074e58dcae5817d174a13240f7844b14ee29ac5388a8114fe166c1c5822f18821adc9b7893d128215d42bb891112ae22bc460960708de0a4cab4872d0cba00b24e2cc4702fa16b40f78ceb138a1234a044c4781f648acae58ba594e22a0453c93570a7e2e9239cc8870e71311635e8f5c8f6b1ed45414c41874e565a60ec39d0f0a2142607c6b70e512f0635b916c8f6b3dc43da8ba794fe1bbc98049cf8716273a5d1d31d04c52e862da913c91f743c447d4ad386562b4a5c7d52f0efe181a5bfd0eb09d92b6e111921104512a8e2ca956a8543011c15084f093bb00d44ee412fa9e604ba520cf5b1f352776019920329ed272611b95b6934b08247624933872e5992477c59b2c4123163798d8090bf20e4ae14803a40213fa3a5c5c904520a345d14693a08e4f2c12f401b803627a2161d01f2819006e2e981a30036535c16144e58df2155a18ace59022a376a0fdc4ab1e4101b636c964e803707ec036801b05861254a9842c380363c842558a7e83f73b3c03696ff0036171c1de819702c2059ca8280c9022501b6767831500361d2c401806d087e1cfa036c85f09ca5bfc00d806d0e960b0c18a818f100607ec1de839705861cfc39e8f210cde4caca1582532ac237920fdc397077a0f84b34873f0e7a277430f866f03f61a4c995485f80360c543a5959d1007006ca0c8f208f971cfc39e861f081a105c34747bd82b21a220fdc7c30f9607ea3adc6990c8a1cbc38c474b892a1392349c29f063d18ce80f8397281a0f822abc3bf199d13e611b946689cf0efc97444e589ca006cae48bfb006238aa272c01b02250c5600d8b351e410bfe11983970aad0b0e02388ef05431a9c9e1401badfe006c11983970ba6068c5bf93290542059c0b096872b5107a60f48d048543103400d932902c25aacb7f83df013a0eec11985d320fe01b415094d71136320c15185ff0e9622ec520922510061bbc7a9848d03de2f3c78a94e71f522c2a150c01b0466174c81281a283df20cc0f741fb85fe58e20f8c7c91a4507be2d6924a839b20d466a41b3adde2ad20c3d24302c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe341d585b5186a437c612893d1f6e3f0494896f2889716746184365911640f2138c89507764dd499686ea805b00b453b42178a56147c410402d95ae00b424c84a1081a27e2016c44b005a1c5c5428217005a112c56b96ab04e227a4059810b0b3635ac4c28a7f14e2255c35b83651f51085e56b821684e300b42258ad7042e27a405982710216006c2e980d10352044c4478a0b18112b5e5d3844b005a0f1c07c956f02ce05840a781992456166c5768ad7165314ac8334ad78b3629cc5358ad70bba16d45424ad7931e230c56b83ab15092bb6990901d15da1bbc5908fa915f92bb6119901d263a4a4c14286ef1fbe07445bb8afb1a022c3a55dc3a521411c5e38b810b1b5d0a1e0b4828694bb391c13c8d8e90db1cc4608476d837e08aa143c343050d1c9604581248aaf105c3b6444b94ce3b3c2258abb0aae2974392859b0b6e17744c788c30fbf29ac3ef8a728e4b2bb42254557851a00b452e83c90b9216dc2cd8aed0bba2ca44c4898710f241d46629159118222fc43686ef0e1a2a041908a7f0f2e155c6028349183a1a9c3928c0f8cba29a2602ca7925da29ba576d32100592aee225802d157648c256bd59714e5112e918844b150a2b5c52ec499093e297256bcaed13063edc01683bb20660de47dd8c29131223046028c0f15ae445c8034c0f877640cc1198fb7278e29ac53f8a810d6e1e849798a7126d629a2602c3bb206608cc2db8b29981229aa576c5b70b3617749e6849914bb103459447cb841e0492225d23108963b3a22ac4a12915112e01683bb08961154b33911715d91156016889514ba1152225c44b0732223c3e5444b950a16dc6028c090932112a604d48b1505301652e8a6a98070d24b064bff8e0656e25d1c3c1217d2e7628095ea8dd71c2489f8b9a88ab171c38493370e7e1cf422a86770dd52e6e07e95d4970f03d40f0828896fb4e3c608416b82d659ea5b6c34124b12d9607e937e96c7127c35b92f295db03f4aed47cbac1a03f438487cb2c920a223e5c7090f95086e1cc960d077608cc7758c6f0dae2bb4b04821b0e812d86a3f954d0d4e1b740238fd928564c7407a955095db1b5caa64ae7911e22a256bc345256d2aee2e4936895430cf404e4a5d877608cc9ba4a59982a175a507d59b0031212e29e8f92901316d4698885a8f7318843a04795a7be1cf23a5c08504491b8e3bd952f22620d2c811938f0d061ee44114575a01638c44294573895633644dd44f397aa0a9c5e7402d805a29da26ec8430d4e421a239c40d165d112e137859b07264ce435e8fc105aa27142068b9c805b2e9c016426f881a2cb2109cdcd150900b6623821304de00b4059827115c90d96377847308964f6a138c59b0ae500b601689e884df084c016801b1575084e623802d042627a210bc01b14d5084e00d8a6b26c62a0a0b1c19914cd00b62068a6d042600b40b1828d206a2a12109c02d2286058a0f8c6d3283906ee54e93391511058e0b18f2082d71bbc6a0416383e2166c016888302c62df42da85dd130605ac0cc8b9c82d72df4511852f2599058e0b1802d03e2220c0b581bb0426066460242138b3606645ff8ba1180506ee0168c4703e2058c0dd8883150906ee0b5859b076a2ebc37781bb001604848088316837706ec0cc8a9c8377166c1da8baf0dde262c3cb85df130a3f0499c819907ba0f7c40486e315121d5416a906d08321a9c0dd8edb0ce2283c0fa86c529ea568c18b41bb99ae404418b81212ec905ae5368883150a166c1d98d4d0aea2eba0b1c02d03e2220c2cd819902c614bc5118ad716fa12ec2da85dd13062e741da93cf29720f7c788416389ba00b40cc81f11106311c0b1816b03762dcc19e83b90b36262c1da8baf0f2e1bbc691927128ea180c2fd800b0242343a0ddc5df130a3f040cc88830b362a7499c8a8918120664371839713160ed43cb841907be41b439a93b7276248320b5c16309ba00b40f88883150a177c1d983df1306458c788416389ba177c4c28fc1005a06641dc81f11106311c2cd834304de0d9454e933910121d545448397181200844c583b5175e1e5c10b816b02c6357498e82131c5658cca7a9491010a06eca8d822a84274834131873504e2084c114421786320c6c1bc829d053e079c0f2821686cb06644418b7307720d0c2cd898b076a2ebc3cb86ef1a4649c40f281630b8e002c042812123e909be01681f111062a1401683dd188e07c426e859b2ea6053c27983b31a9a177c4c1817b06863edc4ae8985077220c49ad92b71e221bbc1378291053a0a7c0f381e506ca1d2c76d932b263a2bb439d474b9f822a0c99c8391170d13ce1a183b90ba60e5414b95290016316416b82d9231a3c5226ec02d033207c4441802d07be2b9c5b185df130a3f044c1802d0772311c2cd92b7052e2e6a10bd32b174507c67908c47005a174c44d81f10a5e288c10b86912e26137452e8b6489bb17243e4960122c60f7c82c92552ec9085e016819903e2288c25d8ad70a5e174c623889b0b9200842cd802d09ba2194296814f042e13cc2a08a91197a2bfa279ca9b197a2c2a10bc5d3113617242978a23005a2b5c26e88652c0212ec29681630e9638ac01685d3113621942e4852f1446580425d852d02c61d2c1a183dd09e61e540428c59042e048c9da96331d6e212c3748d4b15951e561ee8495024a) (ReplayFast.packedGroup 6 0x1a4e24696d889bf34f486884df273a420a30ec233073e20cc224805b0246022c04393ab1fd234ac4228f5315010c5e44485eb062e2b4453a8f150c3a2a0432d915d1e2d18768c786490c390c5e2f587d514ea126c18b85fb0d26030c091840724e51ef67b78f83085237f2349c5fb0936066c2f58889073e16a43de8693208e2f5c203840306f20dcc1308037108a312c716915d0ca6195c8598225063e2ac45438ab929fe2a9a3dec6490936473a18bca750bd622241cf85a9062e048c939869322f6272494d461d91120e7c344927b0dba187218bc7bd09e220cc56f8379046e1c6486c88450c3222ec092805b083a53d43e190d5062e29b256fc4f1073e20cc131825d108a18645bf88bb024a016c62c92dd062e3d4c57148bb80c2272c260841c8fab1f5445d4995873e383245dc233111216a42f281a1078e40ec1e382a1073e08cc3498833132a2fec20e88bb2652123482449958466320c1cf88331fd25934365861928920a7c878835115bd1f562f588890b5233ac2e080fd0faa1c544ca47d58faa048c6818a749c1b1b7476e4d03873e08cc349849b24e51f5607e839f046620cc7f4825d09e2593409286cb0faa186462c80351a060a141b88e0d1a564bd4049954105b5383607e8125006a1d0c278807f00321b1424694169a570d5c5d183549a07048462c828899d70e7c11986930b5203f44168c9f0e2a0a240f195d4993f0e7c50494bb10ad282642294010c3127ce4fb8a05141239444f94ad18936128c4fc48b984660f04a6a40298052122c2d493e71171265632b8288805300a424549039aca4ca247dcf85132a388c1998b1c917329d424d8f20805300a479081b7894627a2014c029036e0e7c2d4885311720e7c80586a7008e1b2c42988330c325b5c3a48c9f015e272c09248b9a58613a48cc41b780520e7c2d4900b11f60d5c0fb810f047e3c4c7908b510936047c09182591cc2379445c8ec480eb2b545688ae280530e7c2d4900b0d96214c11f82a513024e3468182cf059a39e4762802919d6043c78981b71206233c7908b510936047c0918e611bca012403a4d038c4e23ecaa28cd12532480a675c40f1a052b4e56a8ad315c52b7e77d8efd08d2387247dcf131e0e043c11f8f21093611a4713811f024609647308de51d8a0124ad247a7891616a49a985a910ee33ac0d0839f2016214c31387a706e6464c99185c314da23ec4c08adf2a8a3a345a8811f2a763d025a8ce271e2611a47904adf873e16a443b900b0d961e9c1b98853271a3f7c0dc811f024638348d086551e81122e53e8a77091629fc5418adf0dd2067c35980d1166634ac4f44b3393d202cc5354adf95be29da583c19d15252b7e53f901715be2a0c0cf8b0714da2c66a6f89e8960f2a1453689e908ea03743778fb095bf405c11983bb15062b7c81989cd2ce22c1c8638a6e960f2a0c1dd823315be40cc4e6967113621acc0cf8d2713d229bc251834b06922a049798a6895bf2aec4428a849577404c54245338a66551a245ca831dd629cc2458b5116662c644ec88c31eaa2b7c9fe8abb160d122e2458a7695a30cc4568448b9dd629cc7c98a7f071a4d442458fd98336299a245c9d91186122a7d4ca7115024fc443e937714f53e4e53b8a7f071a4d444ec88c31eaa3ea47ec8f9314d93f664f489d114d53e4e3088f931fb2513c4f54fd984660e349a889d9118620d497183d70dde59f44ca839b27ee299a7d4c6b30b4624241d28a709f270ea48504eeb950a29fc7758a829e23066c54e4eeb94e629dc35985a30756242276dcb4d16a72d7ca7f8b0c96332d445a9901516310c36186943a9cd71674b53446d90ea4a744ac85fb08d930763e09403271e307267fc835073a4fdc43c919d067a455c35087c728064e3460e862b28b111b637f846c83870d0414b817d03863db411b89390ede33fa718d5ef0f0e1a7416c8251205d38ae2d687872bfd0ebe1d787a320e50b46a2282d091fb1c24aeb90f3211d22e602488fc8f730ef472c46f981aa1bfc37c91570dae3bac45c92df0e8e1ee43c84e1981f648021afc683068e1cfc3a08e8b0d9e4f84411876b06be4dea4abc39d0ef644bc1a082970d9e1b0cac493e128c907b64ab82a718fe1dec1a590230d0620ac0f685608e9f0e6c0be83c306820a5c98c95f905b2524449c82d127c21d3a6f1c8f913ca05726e8c33f2a5136be24f936e9a971744160870701f242941898d1e988f0e7c6234d4187964db468f4c47852e524462341c382fa3db41a081c328b131ce1cd93f684fb31cca2a414b829609f411e877d1a3d0a061cb81c3067a0a0269bc39703860cf470c4cd990f222a266bc3bf2752583237ac39b10e61dec89788ad0d961bd245cc8751dd64a748ab80d50c9a4e321e4c835079251fc119839b1da24c140778d5d263a22e46d94c47852e0f1419f8c46838706e441a839b27ee08d41e2829702fa52440e281c3280656aca04958d1a3d311e977938d0f8e079c8254ad7852e0f0c0be8c83046a0e6ca488ad6986b221c4c0474faaaa1d3a612d3f706821a748179458982b0d1c0ef8e6b01fe469c968962c981344846918e2d00c643b4add4c05a2621decac44ba799062bb60858d3726510bfe8698ff105fe07ac30c46a58aba1a9256bc3410ef624e4afc93e12b5649c2505d42b0df9255e1cc93028e2f)) (q (ReplayFast.packedGroup 6 0x2b0c56c8b3718022a4c446838b045e05ec0a48b3b1062310449d8fbb1f6e0bb449795f124ca53f409580e102b63c8447689550965052644685a9166e2c4c94e93ff16020cac1e7893b1f764fc45988705220e440417d814882b3056454185a9111a29bc5368a73073a402c353898114d634342ba80ad2e2e2d420acc2651506299c0ac823114e60cc45404231911a08c45368a7307660e2454283cf0b7a24ec7dd926501ae59ec78386ef2c92297a118ca6d054a0d5c0bd8a7314d62a145348231139e06b4148893b1d924adc1b392bc84cb0994541929d0b52220453789590dfe4e9c8d04265a7fe299c0acc2a506a243c40bd8a7314d629b45388d3502b1086e447821a836f0e2c9dc4159874e0c8c1498663139d02be9f886f31bc501d69b68c82805329f4245802914fe29dc0ac889110aa16a49f38a85122e01d40578159054e2154b8b8a6d16fe0a9c3798a7914ea0f947864159833e01d4057885502b22b6459d89fb29be2c1a0acc19f00ea02bc36089170c4e1a9c4488855073216a40ac86ef0a3615bc0ce8a852d5228144f5935b2936278c0a788c1036e29342068791224242720dbd56913f1056642a8a8500ea02bc0cf88912d52596c4f840af8d82245c3138891073216a4419819f077608cc69382a11906421415f86192b6a3fc417f81e305460044b3a88b280eb29dc0cf80d1033e2ccc4488e268053122c0148a7f14e629dc53580af111216a403a8159166603449f38ad11c3d05663088d1d033634bc2aa811b94de29c45338ff514f501d6057888900ea046c099cb332b41046e44485a903364f9c53a849b150a299c53685bd178102be53580750b521adc057887714da34348cc811b03362cca08dc52f10ee1adc5368a8114ce31044a0893f118222fcab48a75149a154c53c8a7b17f229c49e0914f0f2e0e749758a6e815f0e2c35b8a8514da34349c18b330b7a3f6203aca7314ee01d4057888901a22ccc4f484a31c6503361918a7080eb066c05787d914ce1f7c49d8fbb00ea2a143088fa880eb1f7c49d8fbb015e22242d4926501ae17049f380750bda0d9c1b58555211e24da057d23f14ee02bc54283ab150220f45339329019a565c53540cd829e0eac49d893d1f6e247c48892f914f605a453589e914e20e2c12487a106560d8a057c19b14ce0ea454287df127625047db88c115024be45358a7b0d6e1034ab48a7481130ea41b3838706d64ccc1ea407590a6402c31386e70d325812014ca7f14e6122c05780750112122c0148a7710ee0c5c53680cd150a1bcc08d8a8113d2128c78d8a6921d2197478b411b8236066c54d411b8236279c46191d314d1046e1d392f9081a066c54b40cd94da2a146388a81066a29a2014c0750112122c1cf85a910a6402c01487550d4e2ab459b8ad9066a474c32e8941127e230445f87270fe21bbc379879723422cea03aca7f091601d4057c889005229da03aca770112122c3d3802914e60e7c2d48833062e01d45368a81150a1bcc58c89e90946299c0be80af13c6279c46088c30e52218c1eb86a714de0cac42b8a710f0a1dcc1e18297081e507a057d4db0123103453d4075862e022c5428fd901220c8403a85bd07561bcc9ae938313c60d741c4891904ea29bc0e8931a812331c4536407580ea2b4c0488297263608dc97781e727190246190807515a60a5c08d408994fe29dc24587a700520c5c44485a90bca17ac048808909be08cc0d083c7015e54e48538cb2815f08cc0be83c719060e7c099823327ae3fa401d821102b1022611981a102fa0f1c641839f0112033405786dd02674ca4099810b078e1f0c206828f0612562a057c39f10ae06dc057929904c906de41983f92bde13bc92d922704c1033611989c907f226541e3817d073e40ec3ea823313920e7c41988571fd2420c2778459019902260d0817d04660e7c419844900b6022469594eb120209944228a81036e3d4a044c3c704660e7c4ca8089207618743eac7c30c3205e461047c3878e05f42769329081a05e482e958a8c3b08cc7f4825f148a05668628284812300a42f585e509161e9c18b88890b52066c048915d09be103c0ac868a89bf0e7c36e862110ad05661cf81590c3a103c26f967d0f86211430c80fd08221034092931d0fa21b123e1c2331fd2097c08f967e8c3b3574006861c89bf26541cf8159081e08cc4198c9f09be13b407e8411091a0494872931c89bf0e7c42b825f03721e44246909882b30484091808b1fd20564a9c922f05110246119848b073e20cc04884df08721f544e483f90c3a34ac3e188bb156a3b8c07e882d200d22ee45d8f231e623c0438f87eb1e5e211479949c9873e5514057964c8f870fdc3e147d58872043c119841f09160e7c0fb89952a8a13241fc861d0f8659f44e48b5d0faa2a6a4e4c8bb1e463774798807b0e3e23347979003108a151479985030fba1f4479a48bb8e461c8479c8f27108a1f9c79f461d84660dd46ae93b525f5137e119839f1066112402d81210246022c04393ab105a3fa412e92f51a56401c949884505120dc432782db1412123494a8596812308cc245839f1066187421c84df11762ad478b8d3d012234ac77e48bb981e3c5a26fc23309160e7c4ca954509be2d7454d8fb90fab2c2ca7f840d16951f0e41987c289bf137c86b90d889bf193c26f47c381fa) (q (ReplayFast.packedGroup 6 0x1304ada44d589aa15fe07d85cf16fe46022bacdb30b5e1e1c0a183fd0cd515c607d81cc8adf03e491585cf2652113c24b816502be44448df874320320fd46a845338b5e50fc1ce80fb20be22f424b92412032287c09244df87fa120a26ac39d183615fa120c44f04811276ab7844f2091126e2e7817d089e03ec92194990b2d122e74290188483566c8828b7f083209021aec39d0b9216bc419844f039a566c07880f7222200648f08483243a0104364804306ba265c3f48871108a5c8a0e6c5c90b5e20cc22791812b36080420c9111090e48743cd89970982424c0e64481923643ea238c5cd01fa5782236cb690c0d02d646980b488c71b6ca624459845e31048a6960687f30de414d955087df221c4ab4175a53a21d423681750f8e30721f2c38d27050f5e07b801887a70eacb5e43cf908a56220a6c87302990f1611b94ac86e323cc9f843638752211c618435d8e1654ec3cd899725490c7611a9330829b22b41cf90011cb24d4c1b8835d029a0c74428435d8afa1b2c30c884d1d361d4a198ca67062f055453843098f522c2a17fc39314d50996379826485f70e4453742a39fd64be2148c3ab1a4a4be2118c3351f91084e3d08b0482931bcc7b4403fa53a1be474d9156805300a453e803f05220bf453b819d0292299a0aed0e3092d052644c819f0426501c6e68a851d5a29b44f48a79285223e44f2815d081a05241188a7482bb29c41db8a7b054205540ae85330dde34fc53a4213833e084a150ca710f5229ea109c213202e4b8454182a114da27a4540958514e10a862d18899115229b44f48a8114de5844a14429194ee00fc53e8029033e034459988991c4d0a3e565879f158d0996571879f15b9046e540879f14f502265ad879f169900fe53e8029011200fc08d8a7284870f040ef834727c25a020b5ca69065e29ba099c13306522412099caa7065e2ba208dd4d703421c24a6b8233187a4b8407e937505120f0480393ad14ce2a0c54285bd1502341c538403f807e29da05bc6d30e8100fe5398a7d0052022401f8a6d016e05ac08d883d13d2299c09985a32dd25bac49d893d0eaa3edc7e088931d5a29e4534932514de1d3c8088a7103a64b1c7798a7b093a26f208dc83d016e046c4499129150905ae0b580b70756224ca3d86a7208204ca0b5c0b7270e2a1208dd297153d02de05b811b14da2a0409992e102d6168c4f48f5512763edc1d589090d4e5bac3aa8fcb17864be453d85bf14ce29bc53c817d0a9a348425d8c4b23ca05042069463004229d4956922b093a0d547a9416b82d61aac572416b82d60e347de93c9140a27b48e990b1066a24ec4fe8fc9048505ae5038b5b156e037419a8c38823702dc1d5811b026504ae1948b0a8237168c54093f912123f2c5e187550d4e29bc8648a78816f068461f8a84807f29f40148089023609940958fd9007e29b444992e102d60a8455b8329161900fe536889325c205ac190829105420a5c49c839b11264b8455b80b7210e0a3c2ad8781007e101c6dd428f8f2a1ec414740b7852e24e41cd86c727c202dcb0e828e816f0a5c49c86c727c2224cb1580b70e5e0c6c9068ee3105253dc2af9126851f0a5c147429185220a862d193c92d4e1a9c39e86ef10de4d6a148cab7065e2be20b5c89325c22a0c2de85a3071a4f240b596a6851f1dbca29931904eb57e494a42658236224ca37868307de1a9c377812b0756099413a85a3071a5a9c4e689d313b23edc4b588c310c221741e985710b721e5c1908829104614bc2aa855b0abe1d5459e84d5164d09d69708f1084cb0fbc377946f0d4e04cc2d18ed32d4d04ae08d92971509046e970811b02563f645418a81071a29b453493c9066a474c8588fc9127629e4121ca7b0a9a4b32095cfd925c2090c2d183a902562a12121cae516be2d6c55b888127d2441c1e291d906aa543c586411b82363f649708a831502168c2de8d0718660e345368a6f14e24f2419f8297290a210208dc11b026609940cd8a8b074e090c13a42658266046c1d4826504eb168c79089091c4e1a9c23380c32c9e1d04789867b080d09961d481330236090e2d18f2108d62422099d2e11505046e4408a84811329f4014811b14ee29cc5358133011227a44e88a8282672234044813284631274b37408994ee29cc0448a6a82935c5c8328740811308c41d582430462066c2d4814919ba299c1328a7b1a3a29bca7f8a71274629a40d680892d6105261188a810336299c2d48265075616f413a814901ae5bb4932427584ca0e2c53788631ca20cc449f8a7b2cf622fc2df862f0dde17b453c873f0a5e1d7476b426587562234121d045150508c661e8a8482930e74429900b0f0a1dcc37e938f0e7e192c144411b94fa00a408d8a7714da29cc0a4815997ea29aa0a4ca6b13d2056454185a9166605248cc823127ce3ab412186a71c52213a121d33b14ea11c453c4231966603445428a81188238cc49d849d1f6e29d4a7e855314f505664468a82829330fc0d0411b94ee046c5368a6b17ea29ca095c88112121a9c731411b94fa066c53e802902562a0c2408a7714ce29b468e8a6f14e616a466e8d1d112605241af811a829329ac1178389076605ec5428a7b14d220c42de81ad065e0f3c756893d128629e4488859f096e581c12184630af104ae53e8029021e1c6c0ac8b391626) (ReplayFast.packedGroup 6 0xef62da8c26865303cc5428a73077a16d44f48533005a29dc53d859b09420ca454094fd046234c2194d1310d4e276c1948a7e8a6716d42d78bb506ca29fc54089db22e212ac35389e52bde25749a18a78877b0ef453944d5a8c655921dec4d5150a2a0c1de8533275e29fa2bfc53114f114ce2ce915f13d113560be8a850b6a1354016801b14d62a04541839300be309c53c44d595022a0c08d82311acd126e3cf87a9146d12665098a1713762832245cac5259e2b2a1b3c17d0b9e04e4159435d911e525a195c44f0272504c8c090e30e750ca61de93ae854714c45a241ef90ea455c2d7836717fa1b1c36a87470f22369c3a040f381e629ba0e1c39d126d03ce0798a6c830f292c0a08135236104e6380844f1b524f7c9d283fb2ad503ce81f80f3030e04e41e5817d038600b41518a77046229fc53d859b093e16cc2eb898f118607bc5358b8323a60cac5348c4714e107be24f81ee8547070c0c381390fb20f342e988a501aa1bbc53b8a7f06522a0a0f7c1ef25b108c629c8a7a838704e41e685d3038608c42d7839d0ba20f2c41a817d01f6460424d953b1b8e3f94299423183860d7409c41c3830e04e43ec83cd0ba622940e191570796187420689ac830f219c09cc7d9079a174c09c818711462604118802d1d4a2a145e7811b14fe29dc379849f101108c609c84d5030f04e41ce87d904621b5cbb08187005a2f3c7528a85005a262c9c5879f04c62c12118ca85030e00b409c82a301f608c2151c02d0fb23a945e787d90236262a118c5cf073a20cc3ec85d30f0e2604af786c30e6203ac24b8457047a4fdc3e8901128a64e3c207920f0ace2fca0c3c139073a1d3a09cc13914fe2a0c5178a8482731f641e685d3113e0e9c09c818717aa00b453b8a83150a29ec1c692f90b6a08c429c89df13ca29a47e0895d1cd6175c35384990e821a1453a4187818e1b64a988485296a1d0432291650da504e61d38139005a29dc5418a8514d60a8c53d4139972e0e9c1ea893b01f655947db86ef127d03ce81f813901e6061c37a8a80830f03cc540839d079620d40be877b2b9621ccb1a885101aa1a6430e877d1aca08f40328db281e7219c07981868653127c9804187805a2a0c1c68a7714f6291c53f40f38916219c1e685d3030e229407981c3846e525a079d15701aa193406380f30f7e40b4a6c94b5079a0d545858ab50652542a0c3ca830b3a070c1d38187172624243aa86a7018e17441e5883501f6113c30e831d09360f1424b9251109215f403291bf07e6512c3cd8d330ea5061e1e5859d074e2e4c48487550d4e031c07d8849030d122e43383a71506167453f8c3114d508de1e588350b56122c24d415982be292a079c3cb2456029407987c902d255ec19f8e1a827340fc0ac8a85027215fc54085b52abe2b5c0168a77054229fc53d859b093e1bcc8b688090d4e14c4af78a78827315fca608b5d2ec2530446986d7073a0e9c09c802d16963a944c587a904c62c2a09cc6d70f4e5d84a60839d018e16bc7f28c9325b649440f894b5262e32ac3b98a19059a121c1b9823708124f942c681390cde3a944ac472994b21ca2456c38b2af115fe2bf8a8489ab0f342e984d48aff22b42bf85b52e1a4e0c5f7457f873a1dec2bf85b514ee29ac53f849f178115fe2bf8e8e915b2a041f788ad110e1dec016912f14d629c453d86a7071608bc96388b307a6277c534832112221a0cb1482448e9f16bcac1817d01f6173ca43415982b22a1211ac235242903b6076812529f2065a123c781097e0504aad91b082b3056481f8a83145e25ac01688bb14f629fc720879705420f0c14b874f0682412c49c876f048e458a4b5ca83145e031c0be80fb0b9e4604327885d14fe1b6424281f1215604924acd0ff1eb1255e2ce852f0a6214dc53c917714e925062988bae82b340fc4a08a7702b22a0a4a0c0fb2aca29ac37783a7188224ec7db893f98462a1249bc7871302560c451491b8ac63a9478a49058f3e502a479c5d31302158c7528f8a91db00c487a48d38b322f7245ec56914463cb245dcbd515021c5c54148b386520f4a37ac3cb0de922b644388718b5e40f2437c7a91c8121ae06386d91aa6324a11fc23f1e7a4d14b5948638e0e1cfa430cf372d76379242ed6db1b52536242bd06b098d20fe1c8882f107d213622785ab20b63e1c80c484787f647223f8c7f11007200c6f887bc90071084216842f1be91fc65b88dfa8fd301940b747df81d6200a3eac087010200623e1c12d217904e60be8c83027208d49cb4139827203b40cb47a78186503a0a3cfdf069a36340a392ee8f2b0dcc11b8cce8e4f0e7c3c395ef05b21a9c02382508dff078c37cc0fd2c05098e1e180fb0c3a05940af931d04c2098c09280351f411b7606391ea8da703ec09246cb8e1243da1b3c5af110e1b54427876b294a0d9cb21929d1a66557430346c78daa21d494e8ca125be0d9c37f886b0c8e1cda355c0ef27211a2e77491d91e8919ae2e38663ab3644421afc88706bd187607d9242898303f42e384c08c330cf414b975b0d1654e43238d2289ab16bc26a45e5878e05f42e79329089e412424d448b879603ec921848b02ca057c88845a39e024acc759459f86960ee414b859e8497011c1cc883317460a5c19e96d5045a08ec125938d28c1167e1cc91171809130622791050b2e)))) (q (q (ReplayFast.packedGroup 6 0x3edc54c94db153d004e2eb81f114da03cc10783b9052e0cf407380131152223c100813b047a14364c192b7150908de09d823c84032a6c54e8237153d004e2e98013113622a2009c33d052e0e5428185d304021e1caf78d9105b218ac9cc850d00261b9c61d85d58c0a1f32286c33d052e0ee439342018a06299c1d985b31d4a08041aec9830503294c53c4201867a0a5c1dc8fbb12da4adc0c58b45029e12dc89087970a1907162ed8a2724724f3459b40e783e2175c1078cd90276039c810823c8277167454140e794da07c42eb820f01e6336453380e707660cf41ca85b303164fec0a780d71b1e448414b82012806074c8b140e787660cf414b83950a063a945ef8eab2766053c06b8d8f2242564409d8c5d038a039c3aa82d903820804a01420f8bae07c453680f3041e0d7414083b316a6167453894ff02aa30ac5ae428195362a3454e8a9f075a0a021aec0af0a06174c749835c8b93172454a40af815e299a1d7c3b30b66176c755898302aa3edc58494db161d083e2eb81f101e61d9c0f880f314ce29c49f881551f76260c107823d0ada16742ea83af16b51d9e28181710ba621e443485631d4a0cc474f44df97aa083c5138766847b289c540420f8b664b642ee859d16b5079e52985b30a063a942ed859d168503de2d5844f01ee03c488884df0031079641a85cd2351004e19e82970b560e5441995ef0f0e1e0caff86a70d92364416c81e51b1e43b4009823d008e391a0f2c3b9072a079410781e70c0e38d4a1581a3120e5044092486990f226020e1c59914f104be09794c107de21a40bacafd29fe2c82097c5d3163a05d458a812f03862c84589859b0c3905d62cc8bf90c3a2bf40ba8b2090e71a1c115444b96862cfc2258ac4815f2a1453f80af14e11efe58094ff1675172658194ff1689139606393e283e307c453d44999f822712245cfc109310af633b826f8da21d020f8c7f510a200b42eb826f03e21da415e852f11660d2ca9788952c1e4f7c40442bd805a2ed45ef85c70b6e176c4c194a3150907c60168395106a0efc14688830b92499caac81f109ca1b4497287410c461bd455182bc84df29b4016848b0ed209bc2ce87bf081a36c47cd8dab10cf129453a47bf84de1674016848b0ed21efc06b91050dde3604542426f805a122c3b4886711660d945a1853d04dd219e01687bf01ae07348828bdf0dde36045af47bf876616dc0c693b311f216644f28be126ba2f6a245c02d07660a343df8867116600b42e38aab0f7e2f7c14685b70ba64ecc2ed8eab01ae26140a79105081a3f042b4887305fe122c4dd8a7e90cf00b43df828d10ce22ce2068a2290cf00b42e38aab0f7e2f7c14683b32766035c882840d0dde219a439c0c72952517a433c5b717be176c4c488c116ae2d6c3958b2c90a303cc7674849a4ea181a404c73d0e7e19b49d247f581e6299a194ca89153a2a541948a9e8f7f20d467047ad845e27044dd479590f63f543829107200203dc3d6935f0f7d07c61cd8d2d25b6031c0f887948f7f4e9439b47b3873a32823d3c59d17cd1e8e5f492b11721052635a8393029108c61188be48ed3334c02f42418b322f6a0e6c5c7106616bc0e682408ea7325caa3472d871a167488146e39942070a0f6c6e303d91c2e1df86d390fe358a345c7d502491786826948f2765175e07992308a7f16ac1f884bb2b62104ca868775274a1782299c9c70fe90ef61cb963e86cb16bc1b240f381e629b2194c39307790a062ce861c846f14e43cf8d66840708a402b8ada83fb088c73496cc81e703cc537414b82962eea097c875130103ce07985d7025d07ee41a817d146608da0a5cbbf17162edc5dc89bb200a294a097c9e9029634b4b7f801b06520f2c0be812f19fe55dc7b682811a6e04ec3aa81c50286555477c41c58b663a945ef85db130a25a45408fdd14f104be8168867003604bc0e281fb166a2a0c43c88f283f717445558a82838b219c0978d2d0b6616740e28b350bba26244608a8114fe29dc35992f30e5a29a432c83492905071641a85d102fa071457984b510ce174c097859d1a5a16cc00d83cb150229c41188a270f4607ec4c183df12da543c2888a69029e06e40fe41c59a5a16cc2ce85d3025e006c75285db130e22fc4c1896d0ac62a045388a790f461d64b458fdb05ca3b82097c5d107960d2c631887f19364e7c3bf8e43038a04bc6df8a6883fb08844ee8ef883f707ec1ca85d102fa03548ab94c90e2250943e990a70e8e36a42b18ef71f463e7c299820303fa381c3698ed483f717441e5834b0ed2318c43f8c9b25fe1ecc9cf91fb29b224e4a448db705323a1485e414b93d25bfc194814b10f2219c3a98a8305fe07ec0168b3514f616cc53f8d9714a22b0a0fdc17d150207ec02f8a7b0a721e9a0fdca811d521ea20e9c1c12e71052e19496ff10ce1d4c1ca85d1106a05f406a91570e161efc19e8349029600b45198aab13d2455c3cb885903f6074c635853f0f51074e6288c8103a61a2a3dfc3292dfe0e541e583e08f532a0c3d3ca6b0ae629fa3a9c39507960d2c43f83e08e9f14bcad796e2857b16ac82884bb0f120feca1f82bd09fd1bd62e988bc829719341e5817d02951b4ea0a89008d8f2c7c58a8abf223e2c72361c539163919be3d18a388c3b14e4482432981e60ca42ebc19914e514ce5c0875916f5) (q (ReplayFast.packedGroup 6 0xa241bc823b0c965d6c30343f780a20b0e15294950025014615280130216014213ec44f09150146152801300a24ca20e3c33f2c590146152801304fa404c13e886913020a94009809b00a2174c16081a905860fdc79685b30a0614e43619439038d0fde04d8503054a004c02881930fa229241e385690efa35940be85d30ace022c6898233073646bc7e99491050a42ec2c7858103c21e241fb905709fd0b0e43482a5002601442e9827d058206a42d58d5b075d064e0ef91a702ca0cfc0af8239037e0062028c2c3054a004c2e98ff7054a004c994805104fa026c2d98503054a004c1e385d703260e1c1b58869050a0a2c81580630ca24a7c46991bf038e14e43ed843b1e59071e5ad8b5514a22cda0c9c2c30bae09f4279819309be0a5c43482a500260f1cb6a88bd05920c0c1448285047256ac0a188d30c2e0b7c0e386f891a71e243ba95b4917b05f41e3829722a6356c1c282392b562296afc8bc92a2d21a613e809b0e4f140ca6344df8136140c1528013078e0d542b484df0e4e08ccad347278136140c3be8d65054a004c1e3974d023203b226fc3c70ad205f42e985631d4a137c6cd8fd28baf13cc02882a500260f1c0d985d706d60a1414580630ca24a4c94f815f222207b409295ab2bda199c01980e305b9175e2798051058609f404d8503054a004c2eb85ab075e15bc1c091908baf06cc1e3817d0ba6158c75284df1b360a5c0b2815f1746444411c81252b5657b4333803301c60b7a279c2c32dfd0146161827d0136140c1528013078e060c13485d310660e744c085631d4a06a4736810f265203a446f890d00a215a469d84de80a34ca4736839d10660f1c0be826905c60a5c0b28ba302be5b548a98239003257ec16483031f4a3bdc0288da489bf0d542cf449d906613ca245c17d2b1d0b0e1528013021609f41528013033222a404d849d0586137c4c293090a06034499494f1297e122a161c2a500260f1c13e839507c205f42eb823305861b7ca1595508baf09f41528013033222a404d93290a0653c43be8d65019652fc4f4449d84fa026c28185d329a109f62eb849d0ba61c2c04d8503054a004c13e88a511463fdc1ce83c702fa347c3b38d3b22a60e1439385e5067e21a483c82df02e653e462e8063288608948ca95ee90d30cfc39381c1041a1b9c14497271c7a1c4ca02857d1f9d17961ce8e312c4509f615280130216127415280130bae0d240cc87b1072a026c28185e51a3e1d9c833827d26f11ec67ae8b3513f517962e98349072a0f1c99487170ad217942e9891a8baf0a94009810b054a004c2eb8d1f0f0b419c81593788ecf0de414b8d408baf174c45183df0ba6226c45182a5002602742eb8e2b06f20a5c8c845d7854a004c0cc85d68e4f1e143b9938d280a56e224ec2a50026174c24e95e3114506fe0df95f72405127615280132652063c0cc849c8e1720d4419889a893b0a940099329093a0d241528013072a026c28183c70ba61c5c2b4870b2bc617960e983c702fa226c3e888330f0e0e1416d86170282286c0d381730bca078c35894428e2f0d241ca829711fe077c8d38289047246ac955470b8136140c1528013093a0d2404e8395078e35943be908d019615a4af182db2282174ca5e889a8ceb0f1c0be9153271a0b6a2f2c1e30cea08a224ec3df0bca0e541528013078e174c04e849d1a3e226c71595ef0f060fe224ec2a5002602742f2839502fa174c24e82971c56226c6e38d432e7e502224ec09b0a060a94009809d072a179408c817300c602741e385d3050a0de4715849c8cab02741ca83c70b3d17961ef82a50026175e994809b054a004c04e85031d4a174c2b18395078e167c14b8619265e57f45ce87651dfe53b44f6459f9aca57f42b4c37926d9026e53d82a50026026ca4a802c87a33f045f892b917122e549c58b988137026c0cc81f114f60a94009810b02fa017c91582a50026026c1e8859f0582404c5ef85d3116610342b480950d2239b47c58e071f3e045451a459f854a004c2e9849dabc6226a1e8c2a50026042c2d788330b960a9400983c702fa1272160c3951805026e04d81f1805a29ea04dc2a50026525404d41dd81f217446a58ed129261c1c1608d1f06f20dac14489b70caa018c17782df19da0b6a04dd6ff03e2167c04d87a7162e2d2c5a68717169d06ce07c83c702fa08cc1cd91af018e50ac3fe40e3989a573a04dc5d3114a0a9400980f9021e0f1c0c18269005a55bc915816702c244440f692790a3e02bc77683550a56401c04d8a230366104c1fa87d5144248b4242409b9cda38dc7d28ef707a2026c028864101c607722cfc1f1054a004c2e9924683e307c453d44f38b5e0ebe2b785e4847b00dc24141f190660a9400996ff005a16bc07c802d245617920f6c239242902be25d901a8027175c0f885b301e6174c009834b0e1602bc44a81ed115204ec11e8a530bb6172429785370f0220ac3408201152108f64c18fbb14ce083e9f88a7081cf17fc2fd87d6815f03cc53681f10bae004c385834b0a06039c05783b9052e04ec1078c4914ce4e643dd87b10a1a2a0c53f85b30bb614dc14b839506961e0416c81ab279a2a14987891119ea29dc53a8a4f14d5083e09d8a7f150a15fc4624201965e53fc57f40e786ca222c15384f301ce24cc2cf40e78b92294c2988983075e) (ReplayFast.packedGroup 6 0x6a2071c77b01c6160c6884087854a004ca4a808682c31dfc3b781a70dfa46b204dc76f05a6026a0a5c3151e29023e2be930c810f0a94009808f20260a9400985d3078e00cc0478087029603e414b8341265e460c994815f001e44440f6868a82970d041e84087829600cc0438365054a004c2e9834b035206cc07c834d011e21c41e3816102ce4ca48c885691aca4234b844167878e05f415d82c722561894a1991530895058607c8160810f0d9415280130ba600cc0a5834b035206cc1a6808f010e20840b380e7039652dc994919105360dac10c41cb81f246b4144837906d6456c0068c5d0395059e07c83c7042e55ba043c365054a004c2e9803302960d2c0d4834d011e059c2b09007010d112e372848487ef3cdc4d28de4810f06cc07c83c7050a0de41b583f70246199c043844a87ef03e41e3828506d60de40d9845b024a03141fb844babea0b7a1fbc86122563cdc7308de51e42313c7894167854a004c07c8033069a05861e3956f02ce05842bd95a722220de41b58125006b00d4b8a4365854a004c2e9803302960d2c2eb81a88447088c53d414b811e0a9400985d306ca0b040a581b30351088e2e98f79054614c41d5844a82970a94009808f06ca0b0401985d30352052c3438673044615842c288250fae0fdc30b82112bea0b7230bc29b01f20f1c142836b2652423416d43f7854a004c07c83f68b0b00cc33f82a50b0a004a1fbc0c51dd9088e019867f054a004ca97858082970d9415280130ba6023c16081a901f200cc4388bdf078e05f41fb857b044620ac411852f0f2e052c6b98a8484470fdc438877f0ede038c11181e3034e1f5c30388290ac2022c0f088390e4a08ac05f82d31b65088e11482230246022c957457b81f20f1cab7816702c249e488881ec87ef02143b64365854a004c2e98365036602740d443658066023c152801307ee185c1b2932889170de41b5848a86cb0d9433a8d65211a15ea33ac0f9078e059c0b0911103da49e4949852186f20dacafc43659056208c29080e71aca0d9230bc2a500260fdc01985d78efe16163b78581ab6a0aca2bdd24d05b9122ebad945087ef0a9400983c7011e174c1e8c1a9072a0f821b2d08d1ccd023e15280132bc6023a11ed5f92bf907760ee8e72811f0a94009808f0332174c24e88a08433359484681cb83960b7a101c0c5047907767858f29116a3caa047c033054a004c2e9808f06820a5c0be83c703520e548a98d111b2257e4afa41c18a6214dc592408f811e00cc15280130ba606a49b38365012315fc3d489e8811f0a94009810b0066024404788010ff20a940098a7b0ba606a41b2834b072a34b41e3956f02ce05840ee81c129c641ba0e0c2a500260f1c01981c104324b4a047c2a50026042c01985d3054a004c53d81a906ca0d2c1ca952f1a5a0f1cab7816702c2023c0ee8203104e19cc33f83d084070d941a5880d01c62b6c0f18583171d0776949858103ba0de40718765090a42e43e182d6811f29ec1528013078e55bc0b081670066174c0d4834b072a203c40c81dd0406078c1fb808f006a53821fbca7b054a004c1e380330ba606a41a5952f27d60f463038219989a160a0eed2930b020de4afc409ba06e50da028c5030fa2071c10c4033854a004c0288033292607740cc83f70136260415f4309878e05f411993d90736282c8d742bf950a22ec539409b813600cc39342198ba6158c7528fa4838f432c1848b5c8327064c0e341e78f120afca1b41dd854a004c02880330ba606a416088a92bb900ce0f38297054a004c10c80f90066064c19f93c480670a9400981e7043206642e980510136140c0ee889f073a05f486e8ba3047203e4019848b060656ac14487312bde158c75283d114d1122e0be83c7052e0e748a980f9032e16142bd848b060a0a24381886c891755ec0f58fcf16f90f4614487330f2600d49504033854a004c0f382190332174c028809b0a06077444f839d02fa43745d1823901f220b414b83f72e9a0494af580331aa108660f382970136140c0be82a50026174c0d483df0432063c52e8f8d11ba448210cc5d303520f7c0f382970136140c152801304321c5c9e2421983ce0a5c15280130ba606a41ef932f072a01445508b9d0015079e10c81e700a2026c28182a50026174c1e881a901f207745ff889f0fa257bc524938e87a308640f380510136140c1528013078e0664b1283df0fa22924085839517fe122c26f82850516078439886fd03824fac5e49427011d086615280130216079c028809b0a060a9400983c70ba608641aa81a903ba227c3e895ef0b5a5d8452486cf0e6a0f44aa8421983ce014404d8503054a004c1ca81992c4a0f7c3e8809d149204642458a6904324ca22c0d445252508666b28eaf02e6018c77141e78b02079c04d85030ba601441fb82a5002606a40ee889f0c2e175c9949307073a03e45ff83c702fa15a43be908d22a6034c9c682df0432049230bc051054a004c04d850301f22ffc2eb9329073a0f1c2b4908d0ce9175e04d8503054a240c009458180a213fe15295dd002513ce1e78c1087a30e741bc823b079e3044381873a83cf0a94009810b013601441fb888f03ce2614152801307be02745e79625072a140c1e3890326523a9415280130ad2423416d875507a1137e1bc81d3034d122e1ca87332596))) (q (ReplayFast.packedGroup 6 0xe5405481df056a374466d81d3061a03be07a87e281530a5c1dd839501da04640b388650f821f1cae39111000e00645e49436814b174c15280130066024400581a501a600d414b83df07760e5444d8c0d2bde1e1c3c18e2b0d4e4c6417081df056a3744054928b04520a243cb8d5f029e1c9437780ad014a5274077856d17d22e64288907312de0d64488824a81df176c755898506b224441258b98814b30345b580a50ada14445b78b7312e227844bf40a58bb6260c7db885b16e500d614b83df07760e540768035014a4bc40a3870d114a5662076c23901de114c05f80aa81a700cc048800b054a004c2e981a5072a0eec1ef80ed08e2034a0a0c6ab170e444400c83fd02860214ba740d38e16226c3e8878301a629240d98e2a806b1c2c44d95ef0f0e1a9c02380d31c5657e416d8385028208e400c80f500fe078401a828881a757bc35380470f060de41fc80ef01ea047c2ba409180660a94009847101da00cc00582a50026174c451889b072a0eec1ef85af01fa02440c996d518f6077c15a8dd1232e06fc8469318812303f406985af0fa202440d986030c0a05820d9c6f92b6a078c2364091a00e02420c9c297072a57fc3b981670f9a07ac6c78e2d2bf9059e14b8395181105869c6829b1f9e09d416d40ed854a004c07684710065051e38987c5241503b62e9870b00660a94009889b0b5e034c260817f0832444400340d38bf617f423140c3ab620b3cae8409185120a1438a870f06f213ca01ac40d0d6100ce2e981a3001700cc01a82a50026002c1e3817d073608cca158cf1012203e48d787fd018602f40698233078e0a143c080ed25de0784a2540ed82fa33c498440d3869a4642048d3672dfd00d60198035069a0d040b34035806600d4152801318fe024407c96fe81230a94009932901220a5c1528013265e00cc01a800b02b21e041e380d3003208e448a40d397921484142828b06260582048c2a500264ca41528013006a059c5ff80330d06002c3c082e1028e024401683c70efa15a407680d3050a018c0b981410f960b720b3c4ff006902461528013006a0244019416194921bf20a3c2c3006903b63c0836b09be0b6cb0e8a1b136e08a204dca7f093e29da01ac09b054a004c0198035005a03e407687671a3e404c812906726f20dac4db955281db026c1528013006600d4005802d01f21e041e393290b9e051c1a0834d232235943be80d301da04940a090c12e161574a344147854a004c994800b006a026c0168033033203e43c083c702fa174c0b08147032615a40b388a1124e527c53a4167906606ca0a3c781078e051c450882b104a122c8158284828f20cc0a34161854a004c994809b006600d40cc800b005a03e43c083c702fa174c2ae802102ce064c2b4816103670e742f2838482cf002c019855d00420a940099329013600d40cc802d01f2174c0a3816191421ba453f8a772052127c7ca41478f020f1c1ce89812bde0f3c612856881370a940098033006a026c00540e9a25613ac16e409b8b5605f42e78da9075e16042c780210aba5432043c81d183d00d601a80870f621ba40688a7714fe2ccc8148e2e810f002c15280130066174c0be805f26521e041e381a9072a0d2c1f0809b010e562a04dc299048d021e1ca83c702fa0a5c9978d9105b257e41684035801600cc2e982a70351002e043802d00660a9400983c7006a026c18486cb265223f49ba800b06f20dac32b908f240e0584045823c81c7059c567409b854a004c01a8033078e05f404d8233073633c48d7942b232256d43bf814681370a94009803501f2021c0168033078e174c04d91ad050a194499481990e1e038c1a681930efa3594069908d296656d43b782dd170a0492071d02526520f1c1429191253e40ac14b8d11047a0e744508823222a209204dc2a5002600d407c8087005a00cc1e3817d06f20dac1c0932901c60d340c98e651aca4234a59920305b6026c3b786fe81c700d40cc85cf054a004c994823907020dac1bc80f9010e00b4019817d0ba61e14071823d0682359410c80d3211a18242ff85fb01ce5c2c94f9299249a4d5485280e90b62228441090b5239503a61528013265200b401983411aca423407c810f0fb2060c134883b225e207409294f92182049c20f81b3037203a40ee8e4f1cb6397472a863b191103a607488db11be26e44d187630bee1d1479d8e7d1e6906e672f80e911b623940ee8e7723363c3a0d9ce5701d2236c80489b91e3a17cc3b18e151b6a1d1430a8f7281c70a94009803501f24ca43c2819906d6021c0168033078e174c3bd80e31142167c40b82231e59059e59d948b16bd00d601982a5002600d4048cc7f2dfd00d60198035069a021c01682a500260f1c0be810b26520244119839b19e206e47ef877d0ad2430a048c5d30352021c01a802d00660a9400982c11116024453d4035854a004c1e381670396042c48a94cf03660de41b58034839700cc152801302ce072c1a095dc83970a94009810b02ce0a9400981b329ae1c2448a800b09161cfa0d9c033054a004c1e3877f0ede1bf4aee828b047634420b3c03302ce0d2cb7f4167854a004c0858087005a00cc15280130ba6059c0be9329036633c4ad580d10e8506ce99486550351059e043802d00660a9400985d3078e05f49948d6519e20a5c07195f9072a) (q (ReplayFast.packedGroup 6 0xada0e9d3730f29072e4188537013d07165bf80ea837f03ac65141bb9f763edc90495f083730cbc76c41b781d211ac22c41b38a123a420c9c293064643320c3d2c707b228a20b3c32307a5051e1c989b2825f270c95c411981ee460207ac17f097e079204fc2d50d76027a074cc41229a22b2061c6a7008e33e2052d5b523760a2a04ec44f266d026e2ef85db09560902048c4d919f100d627480e88067166452984b723ad002e01a82a50026002c2e9803315420692044cb4b04262d3a028c15529fe2d6465e4033813600d4152801300660e6c11993670776027404492db27b20f2401681f10fa2071c1ef80511b5a29243198cef18f25542044c03500660a940099321006a00cc152801301224d9c00585d31136022401681710fa207c40e383311d41024604e83bb073608cc4198b6081130e6c11983bb013a068c06384f12aad00d601a82a500263e045428035018602240488c35014a07c407a85370a5e002c533817b06820a5c152801307822f540168c0d10624adc28689cd0bba2a0c17f884313521a041c1879722164f1c28289e50af2117c53b40f5818600d40448091186a2f5407a8a84814b00d40448091186a0a940098c7f018600b400581470a5e04bc29b81191db60504052820102ce2b3c58783712671059e01a8681054a004c4d394ff094227d43848b9b188a1baa08cc119153e548c546412f805a2a5c5988b4f169a04bc58b4147818600d40448091186a2f54016800b181a03d42ed8a9f169e3d9c58740918122051c0b0c5391501051e06181f08123030c016800b181a02445ea85db130626147db8fc102322a040f880e396ce2a12044c035054a004c7c080c3006a2f3c016800b054a004c0448c7f01c62a7c5908b4f028e2d141d4872d1d562d7c0aa83ef161d04be56381b71609038e00580c3005a2f3c04480f501c60a94009812f07820a5c1a092b706ba07c2097c02d025e29ea07ac0c3005a002c60685db13063edc152801303e2299ca7f83b71d564f1c0a7879716da29c2044c0c3005a3a94152801304d2002c01a871b01120246061802d001600d43da809103e2299c57380f507522a0430e8a84828f0a8c5a7412f8a621722071ca950a622a5a061c0350186174c00582a5002631fc0d2409f82f6176c4c18fbb076e2ebca0592652be21a5c31e87a50a1624d4271809f1261030e54080c30a7229ec01a80c30a82038c297853f14e9038e77880c38ba6002c0d28035054a004c06181610b6e174c0718147072a556444183211a721e5c097865902762a0429985da825f220c43140c38ba6002c0d281610ba600d40718147018604bc76d859d02ce2eb2097c5d3028e061c5ad8b5d0b3a04ba061c13b067a0a9400985b70bb6030c4c141878ba6051c09d816794e24e2c54241618016299a0a3c39d176a1b8a071c0350e36002c152801304d2038c0b38f8101132f7c0a38c0d0bb605844c283b71f822ebca05863d01120a3c1c982d510821ab4309899282cf00d415280131f02038c5ef800b054a004c0a385b70bb626147e0816102ce1b1c5ef85b70bb6260c1db8b97192a251419096b514e1059e071800b028e16dc0b08bdf025d05865ae8b5f159e24ac5a2412f854a04bc009414786522a6a097c5b70bb6260c7db8fbb077640cc614827b04f2441207ac00b151e2c5c09783b71641038e01a8bb5013502be3b487a6806b29fc00580af028e00d40b080f50b66038c2e982ff14a22b0c1b18b1282c303d42d98bd516ae2a745668b1f16720e2c1d4849f20f9038e5498a9d05e22a2201aca7f0016051c05782a5002600d40b0802d181a299c0b380e3093e2cea0bac5c91c7e316a0a3c00b0ba6069453f82a50026002c01a8161028e299c542816782ce0bfc53582a500260eec4dd86b5139a3f0416a8fbb1f6e4c3caf893c70a1254d45824167815e2a0a0a3c0af054a004c01a816114d6002c53385b7028e2d7c5ba8472828f04ec0a3813b0b6e059c297840d165a14f425290311685059e1db85e082c30eec3694147893226ea0a0c02d0f7e2cc2057c2a50026002c01a9231073a0d2c1dd888b07c102960ba8b168137002c91840358016174c0d280af006a2f5400580f501a6261404d85b31f8204644c18fb714fe2a045b380e31f764fc40a086e9005a0a940098395067a335c0b38619014a219486c414196022af499c8b0c823306ec54940f5805a2a5c5988b49158e1e345a640d38b6600b40e240af801648c41528013077600d41ce802d001602bc14b833d22b2303401987b501a6176c75280fd2bde38ac62681d30dcd034e4c18a6701875ad454240af815e002c01a802d054a004c4c08ea5202602463da802d181a02442ed40af806a00b40058879181a1ed404885db24724f3459887bf152502464c18fbb1f6e299c0f881c727e24f1c5d94035806a002c15280130ba602442d581a50582030c34880d30a5e5b8cb8980af09765cc41fb924f215d034e01a85d30186034c2b38f2c81a700cc04880c300423382061c0330122002c1528013006a174c0d280a507760e541f080c302e2292c74380a988224442052c3c1072a0cf41f04091812200d4a634091806a103437a4035806602442e9870b00160a9400981a507760f7c0698297006a02a444d80a50f0e38ac297874f056a061c25e91c5028102a614b83df0776) (ReplayFast.packedGroup 6 0x9ba0e5c121019d07062d788332c76113c20c866a834b0ebc0d241b994da0eb400987f515e205542988752836f423c3654119909a03d408c416782ce002c0dc816701e6002c0db8af9013e2bd401f847126262bea0dcc19915d506de0b380f3093a00fa0b3c0f902ce00fc0fd8193840229e207cc19914e6059c01f820103264ca40a7819914f203e42d5856e83270e4404f85b302ca2a120b3c167150600fc5e8803f0a06064c0fd8ea4832700fc2d783cb02fa16cc07d81e503f6490c25a814f0a1e25c44c3828082eb031c370839f1fd1059e0cc809f0b66140c01f8167163e2d5c5af813b1ba60eac0c39383161a2b94159856f0dde16acaca8bae82cf2a14539803f0b5e20cc04f85b307120ebc0b2ca7f02834e0c53640e3903e1d0204fc15f01c637340b28175150a00fc00580e3176a30b4540889502820e4422d8a6b013e06ec4e6816682eb299c0cc80e282cb00fc0718bb51505057e0058a6e81c7002c0718a6e82831b64a3d886a813f167441785b3013d038e2e981a5007e525401f80e3028221ec15e8ce2828300fc07181ef1ba6140c0b282d1007e07bc09d815f046d038e071800b007e064c0a08175163e08041b38b1482eb002c071819302820e2453683a7027616cc5358c41127a05d483d4141807e140c2e986d50b5e2e7c4438141012e213c3a0947b0ac2070495988151cf63f5c7af4193801600fc281886b2bca1a0c09d8dd31eb21bbc0c98ad516420ed45d785372e021394588419394da0e9c542813b175e308c4ef81759f82059e01f89571505050636a8887210d03e65398a85032629c2071ca7300eb2a147288a80807f00b453d8a7701c6002c069803f0b6e01d457c8af505f6294203ac0e300a2034c03a803f0b6e03e443f81410b6e2d5c9e6945d13063bbc58640f9807e16dc07180f9277a30b45aa40f981a62a0a071c0511b9a01d2028c1f10016034c1208075007e16dc07180f90776059c5778afb15ea01441db861d279a2ba457b8983068a58520b3c0e301a600fc53b85b7150605069de8a7e81f302f4071c07501f200fc13880e281f3002c0698241007e03e457d83b70c3a050457b40f981a600fc07c8a85028301d444a800b01a6090401f85b702ce050459c83b9280e4c0c1a282fb15860da40e592b71646273426e416780ea034c01f81670772501c981834506d24adc4e68a83267229aa0b3c03f29fe29c207cc241005a05941d980f90c3a2a0207ccb5f185a2d72069c02d14f6059c01f80d314fe29dc2db81b72799034e0698fc301f1034e0168a7b02ea1ed40b3803f01a606de4c18fbb041d05d60168a7b14ee059c03a80f90f6a034c4c488c110f20e64b1f8a7f093e2a0453495031fc503e603a803f005a05d4153966704ea29ec0c180f882eb01d40ba8167007e16dc01681b705462d3c5a48b4b0b360edc9e6849f130626241268cb11f763edc4608ac70f4230a45b18b0503be2ac20dbc0e3007d05d605e816780ea373403a888f007e00b453d87b50732060c071966502cd038e3da8a81144e260c7db80e282cf0a9c07cc31702e901d6919803f94ce06642e981a5001600fc0b38a6f14e600b453d80750b660e243da8a7714d629fc24f93bd182641f45c68a8315020e94542963514e101d68d786ef01f20f1c0be87b5005a29dc53d8a7f0b664ef424f8a8316ee01d468f8a8482cf00fc3fa8a7307121ed40168a7714f629b453f85b31b5d02f653b8a6d150a23bc53f403f801600fc53780f9017a1c1c6a58d1f214a29cc0a781d11a0229c205ed4d701f20f1c05e8a730d96490c0e8814f1a02002c53b82bf14d62a145418a71182a1af41d5816b262102f6a6b8a7301f20f1c00586cb0e12245492181d11c320dac0a78d010d9629ac5388b65060629a49a081b8807f1fd401f80bd14e629b453b8a6b08de2a0a05ec03f2c6e29b453980bd07121ed4005802d14ee29ec5358a850432059c0db8a8114e206b41af8a68817b1ed45358b8d150900fe016803f017a53340b28a7b1ba6098c168cb1f185a2c72131c7b504322a020b2cadd15ca30b4571415f931e230c10c8a291502384453840bd807e00b41318a7b14e602f407d8a8505a2061c53883c3248605940af931d0d15098e0168a7b14da29cc3da85b30bba263c4618dd3213500fe005802d073e1b5c39c826306a243c453d8739005a00fc1cf86d704c61f440e38f0485a72a0c8868a8080eb08cc416807485a3319c53b42c78b9a031c2d596db01ea487436680f71a664604388879b10ba0decb0e4219874e0862161c3a714aa3f449b242c1a1321b1215bc0bd07ad00ce29880328177173c05d42b58f6200a2151c02d16610a6e01895ec851f1b4497241ef8f6607ba142c52f1005090e2ff8242807f21d401f40f58b5603d213acbcf0051092e0bf88b8848f05f4772424197aa00a2009c2a5002508d60608234817b02f418e423d82fa54f20dac5a1178502ee0be92628173186c0da40038176000c05c41b18dde43ba06cc2af055a135a058cfb71f7612ac6f9904d174257c49328b670f321e74378804f01b2056c47588ab12a202c40d8423b8d6e127c394413d8eba12e409e933c84730edc9d98509125107761c781ad03b9088e80392fc83c716d40f142198b6614e46a7421786665282109c499264908066b88a5283c70eac64a41dd864a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e401785b501620364696815f071229ec0668c752cf6250c4f486ef12ba034c04d415f838603e401780b101b234b42d781538b6a176c4c2891d000629c45398a6b27160e64540888b2c8e214c534875503b9036606c818714e103662da80d90293260c09ecfb7258e29c206cca53176e28445da809a8163070c06c802f01f227a4b7f8bb51a5a29e45358a7b14fe02c4b338a80816316d42ed8987117e26144b4891113063edc001875d027a02c43fb8a67050e29a208cc3ab0712000c6b981e3175e1e5c190816b0dde447206cd6ff038603e4281811907322ed401785af1066000c2e989e901b2222c74c83450346214c3dd81eb04fa0c6a06cca790b6a176c4c388bf130a24444c18fb70a0629fc540811b14d612ac30e897f0eba1fcc3f7838f06c21c7406c82448233000c01985d3046646147f292c32d06469c8cb8343043a4dc207cc0f9005a29ec0c98a8281f32f3c01785b50bb6263c46180f907560e241ea40f9805e2f3c2da85db13063edc0f892c714e22f3c01785b50bb607c407c89831f6e00b42e9811914e60e6444793032c7e158c53492bd1daa06b4535411980060f04119824b043635b46ab8c6f177a00ec0d8897e81f32f3c01785b50bb6260c7db92c714e229ccb338bcf005e16d42ed8985122229fc07c8a8114ee29ac30e838f06c209244f440f9805a3b3c0018aed048d03ce227917481c32474ae882b92b61037e016859d00060edc6548d4c817b1e7c10b40bb868658b205ac93b128606ecb7040138b5604e4009918080a316d41d58c6c8007000c5364013a3924fcc1fe80ba800702f400980e1054e04ec001817d00a202d406f88950b9e00bc1da8a8301e629dc6d48139101103ce2da84a108aa32c453594070541038606f80bd00a2000c009802f0b6a03cc53c80e114f600b42068bb514ea2a0c253884a81c3166428182010a622a0c4c596670541037e05e8051002600bc06f82a70276457c53f40bd80a2004c01783b5000603cc0be80bd01c202d453d8a81049a18745da87b481c3043c53c8a810b323aa430e85d9175e34b453d8a830dde034c01640bd800600bc02880df02fa00cc53f8a81017a45c4255805f13ca326453d40df94fe070c8af40518026000c0cc89e88027174ca65802f076a16d400180f302fa00cc009839100a227a407c82b30dde308c4ef8fc1264a037c0b2836714f1037e58b805f1629004e01785b5000603cc01985d300a2004c1c4938313d203e415986ef2cf60c8c0708b4920be2c22009c0f3006627dc58f80f901f6004c58b4051806601444f440bb804202ea009c1c10399000e5338a6d005e037c7678013007e000c04f8149023205463b48a7a8293004c53741198b3a0462001c59d14de000c53f8a7b1b5610344334003807e116c087800314fd046653c821314f5037e76780df007e027c070ca83038229ea06fc02f1d9e00fc06f811901c21da45f340e18b6e3b3c0098833007e338401f86dd089e00cc5f18ba90f462e448b886f317720e3c4ef89e3054e24444608be50e562f14070908a8233037c1d9803f14fe2a0c8b886dd13c2279c53589711186310453982a7150214e42b5861c81bf037c01f8a7f150629ec8b886dd039a278c53580d7123209da06fc3b314fe29e437985991281034eab99104816b017c016402f80662a12001c59d04020e4441883b30b6e05ec98f86f3029236ac46289df13c227947db949b1ed2129428485051f82054c0a882390d5e1aa439185791082037c22689310eae234446b88b7129a24d400183e70c8609ac0ea88af00f60aac154802e8067002c53780b5031a00cc2e980d31ee206a404f8a7a81a7034c0dc859d1076057c01f81af031a29fc53683a718622e4c535875f018e046453c41b9816a057c0b3818d14f6572c54141198b9a0b1c0e98118831b02d40c6815f007e059c2b88a7a835f00cc539418d831a034e069815e831b00cc5398a6d15020b0c541415f80665bfa05ad231006700cc05a80d388e200fa05ac15f006657cc01996271d9e00cc1268a7b2bc600b2019c0b5031a214401980b5035e17446629261179e46743778dcd051a1ee453b8a7f14f629e453585b30a6208ea019c0b5035e17446629261179e034c8ce86ef10f237342e9802d056a29dc53f8a8114f629e42b18ea50b6612dc3ae80331b2a36642308c16835f02d4767818da4be00fa0a3cda9081e293a070d3f3015a4cfa05ac147033202d400d8a7b028e03cc2e8813b01c227a4255818d10fe537464d8c630f2e29b42d985dd1306247c53481fb14e10636255813b14f616cc16980f2828f2a0c00980b5028e21fc14689331d9e29ec01f8013031a2ba416381b8831b00fc10082c714f1051e09d81471a5a00fc06384f114de2a049b289d712ba299c01f85b70bb606341318ea4831b20d45198a7a828f090453740b594da02d40cc8a6b016a03cc54180e100160bec417813b137608bc4e689e909563f140a385770b661bbc9608a7b24161f2453840e19b9a29fa05acdcd14ce29b40058a6f00162a0c17d8a6b105e0ecc2db817b045e29fc6438a510d6a26ec3d6883f139a275447a892f1226063414a824501be03840d788a70169098e2db88b30bb509365418241985a2a02059ca6914ee02cc7b54237a92a068a10cd573290d083e3378a6283f70c9497341ef8cf6) (q (ReplayFast.packedGroup 6 0x98407380db1042006c79d423f86064044017806302d208ec2c1920720c2423c22480cd0cae0f7c0b9889d100a2044362860707e600a211dd20720c2423c22480cd0606404432b80630c5217d40b981711c2604d4873803305890336181901120c247e48ff888d0c520c0c80891b302e2384ca4a94d70a8e033211cc38d17ed08de8b585a7005108c60cd802e819b0f1c5ff80cc83cf1dd40f3422f911a33ca116c5bd17ed08763e88f44843717fc936421789623aea109cf2f0e3e3cc2107c123053612141f8809282df53d4362816e8067169c22780328413067c0174201a3aa34840208c4a83f7089411583051add07c60fb86b882c3133c0b041eb8db644620f4c5c10aaa02d20f1c4350ac9077643e939e83ab04cc7128aea83a710642088564839b147421a921283874a1cb8241c188b600a20dfcf3d2d963cda0ddc87d01a906e62af80b483630ea4a3693fa835f4fcc60c41a5889e17040d241a9a50e131a0d2cb7f092d068e2d394b127a1066676391be832717ecad6418d826e0e120c3c5a7239105ee1d980dd090251e20bac7ed028903be0bf80ef237600340b4416b808e21845598d3d0e4635120b4c0071c6a059e1bf836d008e1a9c96b416586fa000416b40f581ea03dc7ea407b80f6232c4aa815e82c7031c36c848482c3109c4b08ffb02a5000e001894a82bf000c2574153800615120a8c0030a9105260018542828b000c2a5413d80062d1a09dc00317b104be0018bec8233000c62a40f9800612ca070c0030959037e0018a0081b3000c5f5409f813e55d2069cd47041232d2066c6fd034e0a2a05ec61f23d902d62d488890bd900a600180288167411c6de92888163000c5e340af818e4f42051c3f12826211427b409f90be155a04dc09b14823d6c7b087e51f4d026e3aa898d1eb63e743f58f6280eb1684097405f8fe20a1402f87bd084a3dda02fc4312ee501466ea8efd022e387201fc1151ca500ce2e08596805f000c53e402d883e01e200dc49b041d002e3a484c68007002c537801b00ea000c02f8a83007e14bc016802f14ea14dc0a8402f8722167401f848922ee29a44ea891327e63a1c35380ad018e47bc535402d94f200cc04f4003805a00bc2da809b00ea006c541839113d2000c6968a7b00a21034010859d0b6a14bc53a853d094e29e42ee80df0b5612ec4c28a671f8205f42e5884120a21d5422884472a2101465358fc514fd000e1c8800300a229fc4ab89cd037652545334051872216742da8fc5095601440518a6b0bba29cc4c180b1027900b6017809b00ea006c297802d14f614dc0168a7b0b6a27a45418a7714ea11542508d6b277a29ac4c18a7f1f6e1a0496389a714e2501c539409b80362a040b08a7b0a8226f203ac00300ea0eec1cc809b007e05d4057888b222e4af453496b314d502be04d801b00bf3bc40b0805e8137000c03a83990136222cb2382a7003615fc0f890711a5a1a9c534823f14d5027e2bf8a7a8137006c04d81611a5a07c4535838f02c208c40178ef114e22a0414988e3064e15044ef80e114e9026e04d8075073220cc00d852f1de216b40f88783046212ec767817d02d2172c2cb913b08a2559a04dc161003501d6b7f803f0b5e20cc00185d30349017e0a8803e806714f44de401b80be006c0b1801b0066017c01780750b6a027c1d88a83013629ca04fc5b517622eac1d5809b819a2e9203ac03f0b5e000c41983af14cd017e019802f00be0edc2db800314e204ec54185db175e4ecc1c88983128a1bbc06b82ed14e608b4965405f803600bc019803f0b5e000c0ba8a7114d60e3c02f8a7302a60eec2cc82f514f20a9c540405fa9fe29ec001803f02ea29ac1c785b7128a01d42008a788067006c02f81630006006c02f8033005e16d401f809b013e0d14b5a89830bb602bc5ef409f805e00cc05e409b800616d412683452d6a260c09d85da80bf00cc017813b01a500ce00d803f005e017c53c803302a101d63b4803e8067000c01f817514d616bc04f816714fe299c0198a7307320a9c9b58a81268229a432e8333035a5acc1ef85a28067059c53383b7013e29fc001803f02ea29ac01980752b2e1de449d80b51f6e129407e935b14ea1bbc1f8855d037d017e01785b5003600fc0018599080204644c38a73117e2ed4b338a7f15021d743fb8a6926d6058a00dc02f0b6a026c00d8a830b3a0e442ed89851f8221043aa80b314f607c425d85ab017a1544aba8ca3008205140bf805e817b16d4541859d017902ce00d80b3005e2a0c2ce85b50292176a059d6ff016603641c8802f05aa02c42da89e90006174c53584550ae629dc11b8a7e81631a9c00185d3280e02c453b86b314fd0366059859d005e16d405ec5db130a3f044bc8a808167006c54140b1a03e02c200dc09b005e02ccb7f82a70b5a27a400d83cd02a629c454087b511c62ed44f291c314fd006e00183bb0ba6006c119907f174e068a059d6ff0732026c2d6800313d202f45da821b111e0344535963f268202ca05ec09b2dfe0a9c4f4802f0b5a000c5408a7f0956177c4c18989130e3edc46088bf017a29ecb558ece817b12ac1cc8003194a25fc05e8a670dde29a40ef810b0511034e08c8a728163034c0d1409b813600bc0588a7881a705f41e08233072e3ffc1c280c901820a74a2b81e9003102c62ec8a828137) (ReplayFast.packedGroup 6 0x17b4645863500d6077c04c827b00ce10349e895b500661d4426282392222562c89681a0814f065c0d040998052023e052813e80d701ac318804300024ed40048283011e09e4138929924ea195c04c8606814b436413e8212813346ec07e84c50066037a047c06b04fe09c494c800100864ed431886570056290c23d810b139626448dd84c5026e00fca1b90f9072a0682035c00100864ed4059840d04e2023c35380010c62010c64593b50c6a02cc004929900d6404406b865700ce06ac4e5809901e203ec00c84c5007e181c0f590f90d3a391c5398b9714da116456381b1151102660008043276a18c46458635016608340048271253201ac32b89cb0926125404786a72022035c21a806703a206ac06f85ed0132005c0538101269a131c3a48751254e209c04d823914c628745188a3d25aa11643798a2d1eb2280a04cc0df01ae006408684c5007e06740f58a0713de27c413989f6811f0004318804319164ed431a80b3001209c494c806b0cae019c4e591e10142047c00c803f21e901ee0479317090e14b4228956280d7116c20f81f70cae00ac2d3847b092a1cec06c90d900f601e2027c5250a5233e2004c0290002010c9da802f0066000402193b5016618c432b802b0012013c87c802f219e170421a85ed0222043c20f863503ee322c0d5808f0d4e02640938299026a131424a88e10c0e1a7411c81a10306042c80882e300d62b2458d845915c101ae3c78079022e099c0358e911c92231a04cc0010c62010c9da865700560024088806700320404000863100864ed432b802b001204440338019014e013c87c810f03420e54a108e472856029480840799bb237743908de0809f000402193b50c62195c01580090222043c0338c8b00f2029c027808f29b2095c3a883852842439c0d04079a76a195c015811100ce006401f804f822212547ac8493006633e406c827d21b21e3c08b8ddc8013043c02193b50cae019c31880010012028400c802908fa50c44e5803f898a345a004c00100864ed40598435083e18d410681f70c62195c0158c8b029600fc13b87ed001201e401440098002010c9da80b304d6000402193b50166395c0048e91009e18c432b802b1bb2039c31a820d007e10d40a58c8b04ee1fb420f81f7253245e404c86691342268c80188cf02a246f428185091ce24d3c78f40998002039c02193b5253245e405986350c62195c01584350012098c6458277041a07dc13e818d27ba0a9401f814b191609dc3f6810f0196026472b8dd91d2209d494a83cd1ce20cec00f8129124906360218c8b276a0004318865700560024131827704fa4a6403381cf2a0a0954127818c81cf010c9da80010c62195c0158c8b04ee098c2e080e7092209f203cc079022a09ba13ed0d90e421c8c79c42779cb6377408a8f16831b124413a91792842063213ac10f0cae019c24881a121ce065a138c00100864ed4059826b87e200a2131c47f005104fe39d93d501b1039e24880e6801318d41068043276a00043188657005602cc01f84350296107c0fb8c8b001237646ee87ed00f2102c264814512b6268c334871b0e421c8c6f08ddf0d320964373407988b611fc1358dde801318d41068043276a00043188657005602cc01f84350296043c20f81f71916002478b8e570fda01241318e71237a23344679003134605d40a8866909921344281929914863c7423e847921b212448e640098c6a083402193b5000218c432b802b016600fc21a814b021e107c0fb8c8b022a396c13187ed1c76007c137840b099205144ba897b12b6239446889a300f219a40048723027e345472e426f88b611fc72e826b8e4619a44cf895501c100fe77e803f1ba9098e8a48d1b07e24f74068424d8bce2f4a125c649010b2f4c20e407f810a01fc00c40938022005404942498ee25002123c22123160c6a02fc05f089229d2005c9cb17a6136c0054245838a56d40754241a08629d207cc629215901ce07c927f00e5006e00d89fe813b170404e423f8da24e9464796a484771df46b280ca80bb01749d2412b9b8608ec0958b1c84770cd41968afc84730f6c1ee8384846f13649f6422d891e48aa10cc03300ca05a20fac555046d07ce97086d5251a223482785a90b8208620f4c1a323c206649ea40db87fa4e5a066c029019a221c36a80db0e6d079e5da81a081b719b433b80cd110e413ca52876b06d62122066c887019a413c01440cd8ed61ddc9ef40b1819a1034017920720c202c4066852500be0c0c03180db2226409c9da814f004200ca0a7c4071c72101206dc30300c6195c0f381f48163195c181806303ea02c40f3814f03a20c0c06680db00c6195c0f98b2f016207a457f8321152257c447b892105f21e8459541e9936a0c840f4834d069e08b46058c7718fa16f411c422d864208b4179892311f257c4548422d86b60a4c603822d18c9079e8fb802881cf1cec06c40db8606404459480cd86064a3c80880cd20ce48148099067100a018c181905702e240941ef970b2d910336181802f019a066c0b840cd805e17049039061211e11241819011251e195c0318169019a20cc2d480b50bda0f7c0b981711aca0d4409a90e7073a00cc83c81e727e903360318169240e41848478449005e0334947830314f608ec11f8a4d23324f4c0b98d651c2659d486793f50222))) (q (ReplayFast.packedGroup 6 0xa4067c033005d013e02784371d7502860d58eb6809f009c6e08659009e07dc97e820b23663aca027c0cf0052013c4d180a10291013e0678161004e370413c8eb9031200a41f8865900ee342ca74820d0c1a182c7608ebd009e11dc23d8eb7239a124410b4161804e09e432c863b0c723a8c76180b1045640aa050c0271b8209e475c818907e2007c00e80a11cdd05264b288cf0052116c0138dc104f23ae40c48659005a012472284950509033e32c802704f2017a050d1491c2d009e144843901423adc14482791d723ad4013843f1d763b143f6860f0fce1f847598ec11d8647a4751863b02c239bc16789491d7a119c39180cf03ee092412a899e819f09e475c8027051210fc75d87e71d823b143f68eb301423ad40b08e6f0fb246d202ac4c9099e452473740279d6a009c70b8289019e0384144843f1d7609f402a40e180b6462202ac0a1051209e475c81f7212a090c4d040279d6a072c0508eb7051209e475c802708d2093c722805501c2133c737850103ee10fc75d8ea7201226741068495042d03860708148849f0a2406b80cf881a033a0e5c289081a072a121d00302a1028628181cb0141087e0a280e19ff608e2050c24304f2028475980eb01c239fc0588ea30a06033c10f863f04f5090e21c8288843f03ac28180cf1d6e0a2475a821f1c2e10fc24a82431d75087e07580e11cfe02847598503019e015413c8eb90d2a548473781f7043e477475d40eb8fb203aa070c28904f210fc75d84391d6a183c0508eb31d9647a4751863b0a063adc0678495042e093c4cf895503820382050c503019e3adc14482791d7210fc21c84951d763ad475f82170fda183c31b8301049e385c4cf80a112aa038422d965e85133adc13c8eb900ee342c07381651d6a329c75d4243842e0c02075c50304f23ae40c680eb1d763b1414487e10fce1fb47618ec11d66090c01480cf0b4e194c21c82ef239240e44a4833f19a9090e281827901d63b1475c8ebb0fc23b0c3f38ec12356063429a813b00520fc422d8eb50c1e090c4a68955050b3adc10b80e081d700bc13c8eb9031a140c03b8d0b0052169c1428ec31d961f7473f8ec1086e18842e091c9089e00cc84c84ed026a468c075428584f23ae40c680290b4e116c29a8647051639fc21f84371b823ad402580230472254c468802d03ee4724142922c8517191c13c8eb9031a00a428180771a160a2c76087eb1d660c1c3e9874d00650a2e323850304f21d1c91191db0fa630bc18991e7087e0882144cdc104f23ae40c685350a063aec3f087e70fda3b0c7608eb323a23a8c11292fd009a00a4557821307e23ad2143d1b725f90a1613c8eb903ea19e438d8eb7004603844af89632012400c8a882391d8214d4140802e8507234493b42818e8e1fec0a881450a0613249118d2f0f1509fe26691511ff60512109c0230c1e243c01488c908b6084a12bc69904ad09f631b827b892a3afa109d009042509e601785eb1d89071e7d58f990e423eb2044c1c7011109d62d38273886a4722138ce2d1d8e47ca137d12b22963424806426baada4fba133c0e71bd508be2a9822e84c7193c76642578c9a44e212ac95501c1094601b814e849f107c3304249883e19920afc41f02bd054e20f815282a3107c0a84243883e0f9a11cc41f07d1084e20f83ea8293107c0a44145883e0512106c41f0cd1038620f80e083eb10a453a41ed8cbe29d20eac42b14e901c60388a7480df01bc53a41d1884a29d20d7c42314e906ae2178a74831b14ec53a4189886629d20bac43114e905962168a748297196c53a41478b9a051a09fc43302e900ae647802a826716b4124411d823a23b205ec72f017904a63028242821b0dbc0b241019a3a00ba07dc041080e102427087ce81d304cc0ea8aa881cf108453a40e583ea00ba059cefd1e061c8c78040ada52a272a04dc7af2a6d026632384f4811f08cc1cb83bb070901ae0bf8032801300a40008043276a01ac31886570056002409280ad0132404464581ab018e11fc87c808f2482391c5398a6b01d229b2004c099202201ac004800100864ed4059865700ce322c31880df0b82026c9ea840b0156125c2c6869b0c0e0a7c22b801901ca4704188818904a2073a072c29f0c62010c2058cc1149233440e79221061e0942055c73b014a280a04dc00901be17043188043219e00049da80b3086a17b404c806b0c6a083432b8067191606ac05580e50c0e039ca9f8a032836221443b8865091a079484c84c5013654145188a61147a28b435a845881cf195c31880e50c0e02ac00480df0b82010c8678001276a02cc21a85ed013201ac31a820d00ce322c0d588990e6251bc24691e10066521cb5080ad098a026ca828a31147a03a451640e58156002406f85c10c62010c8678001276a02cc21a85ed01324044035865700ce181434c86a1273a00040d7829d026a08e406cc0e5034102ae00480df0b8218c402190cf00024ed40598435013240440358635041a195c0338c8b08160364350869f273a13bc25f80190156039c6ba80d081cf1a9404d8a1481b3181c25e91ca813301ac0048001008618c404c8029276a195c015806708fe04940f680df0032170467c84c509da4f5204cc02f000218c40218c8b276a01ac04c90cf0b820364349840a81b317043188043219e00049da80b3086a) (q (ReplayFast.packedGroup 6 0x19cca6c4041805222240168917054e0e640ce8855033e591c8ef88890b5e03349f3826b034900b601780290b5e0404066888923be590c0e4804114d200b40258af4805b00a48ef88890b5e0334026802d15910136014804ba7a64f9c40f81ed1e6d010601488892c8604048ef81c900822a940018f07055e0ab47a18e790ef2025a020c0291112590c08091df039203340018f07040e07e41028f371dd2379432580590d1a157c90b84450b0e4624806402d835a000a013cbd321c5008e23f873500bd00768b485f92391001600281ab03ea3c22002cdd701ce3762001c2791d72009c6e080a1000a009c6e082790096013473f8ea3000602c47594003804e37040268ea30cae012c73f80030fb209e475c87eb0fca3b044588ec2800b001400180eb081a04f2002c029004e37040028ebb086e3ad4011864904f23ae4001801d1d861f7476087e51d661f6422d804103ee08540168ea31192231c32090091f9a08e402981db099e39fc1718e6f025a01940b6819d18d101062d382791d72000c7618ec50fca3acc65b91c8803b00740028ebb0c8e000c07587d9004e370413c8eb900ee342c21b8eb5004635f40168ec1119a18843a390030c0e054c26484cf158200bc3c88e6f1a5e16a41ce82cf2446592c295822f0a4e091c351830a803b001475d86470006009c6e082791d7207dc00e8eb30fd607fc7608ec51d4618843a391e70e6a181c2c19162803b001475d800301d6009c6e082791d7210dc75a801d1d824544266894f2006054a00ec0051d7610dc00187d904f2479c017801d158234bc1179222803b479c31086471b2616949119395045e0b3c68c40058006009c13c8eb90cb21fb43f08eb31d86088c00182791d721f8476186530fce3b043a387d9004e370403b8d0b0052084c75a862d0d7e0fd41f8802f08a21e2c86785271a5e1f32001c027009e39fc0018eb3008208ac00282e305ca401c7514005804e37040018eb300823aec10582791d7206240278e7f00960014016804f1cfe010475d80031d66231c7e68e4b1d46009c6e082791d72062446690030456458c803813f0992082c46789a3041a015475b805f0e46085c75e84950e1e18a4521812527c204445124005804e37040018eb300823aec10582791d7206240278e7f0096001400e80231c2e3ad40568eb701be04fc2648a431d7a1c8c106899b1342268c4749055119e055c19c8337277e0e2408a81b081bf012c0c480ad0a0e082c4b9897b11d223444968157277e0ce419b81151f7d02b6478815080ab009c6e080031d66010475d820b04f23ae40c4804f1cfe012c7618ecb05d205444b9897b11d223440ad8005005901060018eb3004e37040278e7f009609e475c80551d863b2c174804102a210dc4b9897b1d6a3adc7e688e911a2008c65c8d6102b649dc7518e6f024e045c08a80671c2e391401c951880ab000c75980271b8209e475c805503ee07fc75180ad03ea3ad46469166815b009c6e080031d6601540ff8ea303ee191c13c8eb900ee342c91a8437200e458c75a8311004609fc76086210e8e069c06f91c680ab013c73f80550082009c6e0804b04f23ae421b8eb5004609fc0168ec1119a18843fd90030502046202ac041004e000c439802908b609e475c80271b8204bc2d384370b823ad490b802304fe087c76084c9128e4722020c0271b8209e40508eb88007009c6e082791d7202840278e7f008239bc0138dc1003e012c13c8eb90006192421b8eb51d6e133c0a2821f12f6119c4688ebd005a07dc65b8ec48007009c6e080411cde007c0278e7f009609e475c8ebb00063ad475b80551d96088c01688cd119e400c4d18145041a134439182171d82095c75e4055804e37040208e6f003e013c73f804b04f23ae40a8897312f623a4468917f038200b2020c02702c23adc02a82231d7609e402f91611d82183409d84c91b823ae40c4804f1cfe00a412181510a06010446789a3041a53a410b863b1d8a4d2c7514041804e37040148041009601dc685802d277e007408a8e171c8a11f40564243804e370413c8eb90312013c73f804b12f6256c46889a3005a083400e87231c2e11fc75e422383ee0a1a02ac13b0992058411180551d81088e0138dc104f23ae475d8189009e39fc765815112b6268c4b989bf1d8618e430687ab29d2070617181f7044504ee0138dc104f23ae40b08ebb0312013c73f814512ea40241658eb500520fc45a0813b0b4e090c40281c0848709e48cc41c19d76009c6e082791d720624014900905963ad41f88ecb081a2cf20b0c2791d72009c6e080a1004e370413c8eb9086e3ad4011827f1d82015406fc4c9038101561678096809f09e475c80271b82013c75a81f51d6e008c02a8e1708d2045c06f816124ed037e12181f7004e37040248e45009a3a8c0278eb700aa385c08b8a5b01be40e4014405584f23ae40138dc1009e3ad40fa802300aa07060a289752012070411c405584f2015475c424384f23ae40138dc1009e3ad40fa8eb70486385c12488cd200601540a2424984f23ae40138dc1009e3ad40fa80651d6e090c70b8023277e043c08a8e45031e125434a90e11d7e39bc13484cf028a25d44b99009135644dc11c85f10bde128c37b424383ea11a408b81cba77e0586465895502bd013e0138dc104f23ae402780a08293) (ReplayFast.packedGroup 6 0x37e2035c0e703ea3802002c0051e163c540e88dda80ab16ac01440418796010453f93e9005d01060178a8300d600a4af18859010e01540138a8100e20104539407182fa20d4019871b0ba20f2c2ac8237029648a42f58f3680d721640438a8102fa00a4af18055004e066c53d806b031a27a42548f1480d729cc014844f10b2021c5408041028e504c8458a6d287a29aa020c041074e29b202ac83502fa00bc2d3803300aa149468f4055906a05f40c78523188501060da8a78804f00bc01485a70b82009c44b859327ce067c02a819d008209ac9ea91bf001a3b1ca1140418052009c44b85c10b26169c9f3819f00aa013c0f486a70082016453f906b0042131c019836d11aa3624b2384a913d9013e00b801128d5009e54080290176067c02a85a7009e29340f4819d27a601c401386c103ce2154274806b0349009e01480bb033e01542d3804f149a07a49e980210112180c2fd819327be4f5439f80b3004d022601485c10176067c02a85a7009e29340f48089274a02cc6d44089805202ec0cf8a7b00e201542d3804f149a07a4044847503322132044d06b14fe008401493d30b4e2a14b4b81a50f9a1e7c0e38dad004d01c601480bb033e01542d3804f149a07a49e992c500b22a1453f814b004201c408d906b03261f348aa8faa80e31a9c2e0844f0d82011c964406baada40e2027c0bb00aa013c5408a6b033a29ec533819f13d229b406e817b2a661bbc23a8a8480ab00a40ce819f00aa01c2027c02900b202ec0ce92c5150a067c03580cd01ae2a04027942d0111013e01480d527a6159413a804f023624a2027ca7f13d6013c916935881ab2a1c55a95331561033601480bb27a615940cf819d00b24b140268a85019a29fc21e843b2b9227ac502909d26d64d644f640bb910a2a140cf8a7b0b722264035819d14fe00a42d3811b202e0edc1f68929278e26c406b89e527aa23e4377818b13d22a0419894df14da02ec5348fe30cba12a408a8c570d4e4fcc8e48a790a6a380a066c02901aa0334448811b0052216403581a320d6064c3e68e94819b21640358029019a037c0d1906b03261f3408d8ea081bf00a406ad3d50dde526c53340cd80524f4c2e085a7089e01ac36089170d921b6c06693d5034a193cada90832132159467e8cdf087a27a408a8cac819b00a4360883327a6170422780cd002e05fc00880cb2592078c81c40cd8d8220cc01493d30b82169c22780cd207255b4077803321324b2426340cd80521b0406693d280d700a4017819d033e01ac02086c1112248ec13893d32072033627481e280d700bc0cf819d0052169c22780d512ee468c0668135034609c403591f110721b9206ac02f005217040cf819d0b4e4f543f4864f02fe04d401981e5273a323c38c921d04e2033601483bb0466033481d87fe819b067c014819d019a00cc09a87e8819b164410c40b397964a32056c10b1d3902860be87e30341027624a8d4880fb125406a4071809a170c41a80290b4e06841df847509f60e5c3268071242e15642a9807d089e165c04e874d29b102762e188350b4e165c8a5934d0e9a0fcc09b963880fb00a42e192170b2a011c353914b088206fc53f4071809a068423a84fb0c9a21642e180290b4e01f435386cd0dbe113c02390a8809b00a4038804d27a629342a981a1046600a41dd903b0ffe35640478033026e4cd2038c04d046600a40108071020604240d08397077603bc1c28033026e46ec064825d20a640e2038c021009a00a42d3844f27a60684682908f00ce05a4943404d950a00a46aa85a70b824f4c0568021013a29fc03880a101ae4f540d290eb003a4f448e480c90812156ca17804d03da368a038c09513d62a1c25480711c0102b654280290abe15642a98a7b015a035c0598a992a662d52059c0b315362a7454a829112f902ce96a8265125102b62d381a504e50276014809d27a6113c2e08a850b4e00840d083972c7e0224acd862f14fe02b405080d7034a08d40e99661003102b6a5789ea81434b543798a6c8113022410e409da7a617042d385930aaa4f9c01081a1072e0d3c1f0837306ea5a1c2d3844f0066508c6a490eb0a36102426391c92d8a069203eca850b8600a42d3808700fa42242f68565108e339203ec1a1150a0efc1cb807d07c101363488ab5156601344f6407d950a11d41cb8abb0052170c2d38087013a17b403e80ad1f6901f627d85a70b8617b41a48e8d012a0e5c1df807d057659b40b59491014102760438a85072e11d42e180290b4e17b404e825f015b13e41bf80a188ea13ec32685c30b4e113c0f290a90a2a509204eca8509f600a4043835300fa06f4b3684e714f606fc5aa8b0915320bdc57a4087950a021c04bc02f10fa184407281711d2e0cc453d4087950a00bc014844f012e513ca6685d1079605f441a85a70c22506c43e81dd0066066c81692a927a61b7c721921d0b2606748a5808701924a5431881f12b3e52241138ab301d202ca04bc02f079600a40cd81bb2836169c07281dd0332487203bc55f186d01662e085a7013a0bf4af4870911324664a1a810901de068c39f86d119ce092a02ac5a7113246642e083970db254c4b3693d123921bec38086230882032430384091b524e041ba81671f5e1a3a027c40f0c920136254814b1f21012e1a38c9d0252077c07f96611cd2)))) (q (q (ReplayFast.packedGroup 6 0x7b6a11802e83d747dc01741e99dce00ba082c105005d079e807802e83c730dc01741e1985e00ba0efc62f005d0776526802e83b71edc01741d9979a00ba0e7d199005d072e697802e839336ec01741c78d8200ba0e0cc53005d06f69ea802e8377485c01741b9a7a600ba0dad3d1005d06c6985802e835b403401741a792fa00ba0cfc5bf005d06762a6802e8337156c01741998ab200ba0afc555005d05462a9802e8243170401741198abe00ba076c88d005d03a6440802e81cf170c01740e5912600ba05ec5c5005d02be44c802e8153221401740a5833a00ba03cc897005d014e2f6802e809317a401740438bce00ba016c5a7005d005600a8a7e803f178c0174015805e005401485a70e36170400f80a501aa4f54104806101e2047c3f18121243a406401683f5081e10d400c8c8f27a633e426281eb0086458c8088009045607ec1a3968d1139010e0178029002a007c9ea8121005a103c2d3811f243a03c4030901907ea006405287e30b82323c67c803f00f213143038135026210d4206845b021e00cc0e593bf1e363c5478b8e711dbe3a4446390b71f9a1bcc029910f010e3c7c17195d2806707dc0a2402d805e00a42d3801f27aa005408f9019024201843f180a50e3600b4096807902ea062478a402d805e00a422785c10b4e039490f802f008600a41fe8011211e1074b8285650e9600cc0168c910325007e017802901524f44091802f0152005400f80490bd606fa024c015025a01243918f1503123762024c02f1bbe3c640d580e6803f00bc01480a927a2031405785a72392170400a845b021e0fc41f980bd27a6103408f864f0822323c888817f00664a5409a84c50f3656d4542801f01d2377c78c81cb03ee458c0a2401f821e3c5c6ee8e5b1cea057c024801f0506259a074c02f033e043c3918f151d22376472b8e710092007c93b88cd200603a43ec81b902a229cc5cb8509025103a68e28f1f0a121f845a540bd805e09d401440a9805e00a42d386a7008e02a490e9019017a2362072c021012102f6327802a8153048c054802f0052005423f801d0bd6379479081751e6d02a60178029002a11fc00e80c50d4e011c2d3871b0ab210f424a8411222217ac05481a503ca4a5426290b509da189c3158f4307ee000c7898e9701d239e2054c02f0052005423f801d087a17ac20891110aa6009c06386a7008e1a64377844f0b4e11c4542807f0db618ac53983f7172e29a453d822b06424a0203fc02f0b8256d4b5082c0803b048c02f4015805e00a405e801d0b82113c06a80a9002a10fc21b8991030e187c0b084ed005e03142d391112756439200ec02f023200a405e80ed0b4e1c6c0cc864502a64f4c387858924f6206c400801d01ca56d4362807f13220314063911103b207848e482211dea29240e74199817a00a406ac0d5005d046605e80290e3603f601785a701fa4f54322843b003a054c9dd88190aaa207c2ad841d2432423c006937d1322088477a8ccd018e56040c340bd805e00a42d3871b0332191405e8119010e157c2ad88590eb647249e880c51de9046621d8152817b00bc0cc85c10052485c08c802f087e104424a8437024a061c888861f02c21d6c0bf80bc823300bc01481990b82485c32285a7023221f440d88010eb647249e8803d1dea1da48478ecd06360b9c5384199805e00a438d819903364f54324812102a6021c53686f31e363c9c0d58de083370664014871b005e4f5432490e30aaa054a0ccc029031700bc9ea8437023e40e2048c091262905ee01785c100b6287c630942e82db01840bd816d031606646ff81af1c1106660ea81d11f1d05b6017844f0b82169c0cc816d034e367c7c78da10356066c7ce41a7805e113c2e085a7031205d46c28f891b0e066e943942f28e105b6017819907c637fc7048cc719920594019816d1c0a13642aa9470833300bc22785a700220ff40cc8dff1c12331c66481650066070c7024199805e113c2d381991b3e3e3c6d080330356070c7ce4199805e113c2d3818902ea36147c48d87038600ca0c5cf7d1bee05d47b9417b805e113c2d381d7040600c467d903882db00bc22785c10b4e331c6648df71c0a50bc9a44077805e170403b93810b4e1cbc8e4948127a102a607e80ed0faa02a4092416b805e169c36d944c819b00bc2d380cd03d23b1c0c9841c82cf17ac01741618c3e339a0adc02902af40e4017415381ca1a220a7c003145607e41028dca828f4e9401440b78cf602da0a2c05f22564bf209fc44f0b8e08fa09ed081001a3a0a09dc5a9111a17b2097c18902ca3762096cddd1e2e06ac79140df81be04b46bf8189197504b60d581651985037e06f8cbe802705f42e78012825316e41d58fb3264d049e53c8503004e2a0c5398291150102f63cd873310ee02f47f980c720ee0fd40198125098a0ada08cc0e5244904262d391e28207113c014410188fa198a07fcf471e9e07d46f440eb8a3245ca074c4d311cd039e79e85eb1e49039601786230c3e061c01440df9af605d46c540d781ae37bc7ab817522ce3d9206ec0df01ba07440d78dec81bf3d1c6f481d51ea103766f381751e95035e6f78f4d03a23d5a06ac0fd27a903369e894230326003420e40bb886a4a140a7841c81130e2c53540719f3e05d47c5406b80d63dec7c581d11c0d01ae0358f750356) (q (ReplayFast.packedGroup 6 0x113c1048d4900b203bc04e811d21ea00440b1805f00165904013400b82ce08344e58085001607740e3885682c7064c3248833038e002c02f409d87760184129903b02c5023e22780a5041204840c381a3007a0274077901f2376023c09b80ce82c70eec0528209072e032484894d902f246ea0afd1b900bd04be0978ddb02ea3c520acc1871a12055a0a8c64902a500e60989295217a00e40ab411f814a05c208cd0470449041e02684c3044103a60ce821c81cf00f494140a199f2102a04bc10702a203a407380e50e0a025c0fd858b0142574c014810d805a113cb50410783c200a2082c0bd0341039607280fd809a038a079cfe114ad038e0dc8028816b02bc39f40a1843607eca12409781d2441a03bc0b5009b028403b881f02be046440e804d01c6025c0798dd9035e375a079c17503aa3c2204bc0a100ee207c40e8f7f009a057c03b881f02322074071809700ee207c40e8f9081c7016c11c40dd805a02ec67c9315014e004400681c2814300a4016815f004e066c08c80dd262a00440069705237e06f40508fc681bb013403b881d01c503360e180ce812f0744079404f9bf205d47bf404d80ee2074405881f0232057c0cd8087009e008442c801514fe00a4066804d02fa07ac06781bf034a25dc0ca816d020e423cb828137063e0a82027c08710b200a4016801502be009c03b88170232066c4199253036204141b681a1009e033c0f584c7034a180c04240778052025c06e811902be04340c3814300ee047c5e8875b01fa07ac0d0411f821a00a404b81870c3e057c08c81430c8a323c34c80770d4e055c403881301ba047c694818529b2011c36281a1019e518c7cb81eb0389050e227812b8242057208fc18702ae07fc08f8162821b04640af810d211e08a4534811902be04348478ee2821b016c08c9187012e056a07ad23d02ad03ce0d78e0a812f025c0af819b023246e4079800d262a008405d40f382be066c08c91b9005a10748df86030bf606f49c48fc6812f057c0cd81192372037404b91bf014206f204bc1190336025c00691471dea059c411409782be066c08c91b9211e26b40e68653001a102498a85ff01e602ec0be8eb1012e1f5a079c37d06ee153a06ec15f004d035e0cc81c8815727d45428a0710de27da053c4772e2d00d601080f2800300040ce8026800303d40d0819b006a0d54000819d033244548718e88806b066c0cc8001003e059c07a8095033a44548718649224a1a3c0db86252dba029a000c001033203d404a819b033a088c01a80dd025601141e181a0808b0a5c847800f2a5100d60cc80210332066c07a80950002088c1aa80ab07860674847801f02ce035cabd818f04c605640cd8199037a125c22b95ab02861f7c1668045043e00d206bc19b06aa0f0c0be801f033201541648653010a065a055c0f5034100d6ae480aa8003059c0ce802701ea06640cd800106ae23ec04a80d6800300a427584d909d2066c0008355006a04341cd82db06f6033a000c0290496067407a84eb09b213a40cc8095052e08ac16f80010492423c12686a7008e033a126c861037e2aca124d66d225508ae1b6836f019d06de47d80d681eb00a4124802901ea015480c40f5805209240cc819b023e059c0ce801f005203d4123801481eb1a440db80f523021d6c0c340f781ee05fc115424380b6090a124c24b04920052125c19b22cd09260b3801f048f1d0439f86a7008e04e2121d219047346fc39f423780b656cc8df423582ce1d02119c03d1d063bd411b9178845f061c2278121005a50bc94380ba8433144c067421589b2033a05dc1b5019e00f420485ff0bf652ac263403780b600dc05d41d788860862080c1011f1e06246ff410182ca06ac704402f8c9206e4227881b196e459c105402b805600bc080803703ae00a492481bc80570404017802b042a048c01b81ed005e04040158769042900ae080802f006e08bc1198231004200a40cf805b18c200dc1fd8217005656648134233820200bc10cc037043108be25d929484330bac09181ec82030864080802119c200a210cc029005e08bc09282190242014c0de82330e660052119c02f045e0494080812122f6037c1958014820300bc1178125004200f494d84091dea06f42ff80df019e511c23c812108320402117c11f00c2001c090848f045e00a401681b503da004401085972e0a105c11f8014845f123c090811f00c2001c02a80210b2e12fc07b8028845712fc067422780aa12ec7e340fb824203ea10cc055005a4a6a0b1cd29037900be00a8029044e00b410c802f033e06ec39a91c8805f058c0f0811f211e04840dc8187037a1b2c0178c84844f017c091815a844723ec1ab80dc8177373c05d4221897e159210fc0d104a609645bc851f2b164e4c6398356810b0184042421d80aa132a10cc02d090a120c39a858700a5042689592990182042210bc02d03023f9a015c1e90ca600aa09dc229001208aa07fc0ff02760744133413b9bce06ac7a4402f827600ba084c109005d061e0c3802e817702ec017421584a200ba109c26f005d016602c802e809f013c017404d809a00ba106c24d005d07ce0f9802e8417452c0174203a2de00ba100c201005d068e0d1802e83ff41dc01741a5834a00ba05ac0b5005d07ee9ff802e83f330fc01741f5a83600ba0f8d2c5005d) (ReplayFast.packedGroup 6 0x1d545428a83150200242de8d0721461cd401a8a71139a4f2402f81d914da022c74096b4806f00041f88199005a035c6e2803582ce001c091802280130774000400780020054003818b0e75001e00a80010012066400383f100be1ccc0e04009802a00b400487410c8a073c00080152c9e0a3c04687408013005401680ed0e66059c8f08001002a025c54280e5005a048c05f80c500be11e41f98009024e29ea015d01128420d0c18c401f906e1314067400780020204045820e800300ac003802b02ce007c01581670002090200fd1150015001e0b38034800300a400380210001001e00f802a80030054000802b009a001c2b28513018608d2003c0010056059c12340018056059c0038037005600a4311801f006a00043388c8f09b203dc0929179005611740054007a90241940da94811dea0034003802b0086059c0268565014e008428b800a806f00ac026915c806b038c21e800b0a3e00da005c03f006a002c027c05b01ea00a201fc00b0246002c02d802b006a00840038043003e08dc00a804f0e7d00de1218014806b002c0108035005600dc0bd81df03ad00d667d800b8066002c01a80291c0206bc6fc8ccb007d00d6026802103aa05d47ba8d89006a00a201fc04d004200d601a82190ac900d602680eb285d002e0058ccb1c1600cc0268021005219240a9803f01d600ba005c0330042002c6c48f91006a00a401fc02d009a192401f80eb010a460201ac033009a05440758d89009d002e019803500160134075815103a235dc027c029005f19240168187089e1cbc09f815c801700cc74b802908b601340a891670e3607dc0178073021e045408b800b22fa389a005c02d00424784117817d001633a2017c04d01d605444d7802119ee00bc01fc04d01d60544016872f0466478201ac02903a2013c6d18033009a008401a82150ac900d66d18021043100ce0358033006a00fc7c881ab1c1500fe0c481651c0100d6035803300e2381a019c033033e077c029802d20c900ce0dc813c805f00b439e809108ee030c008800d07fa070a012c1f90341007608281ba803302bc0dd4017947e28ec51e8b1f0eb21e7c03a4009833e104c20a8c8f141d000e0fb8121003a00bc0338017001a1044019801d002e01840de81f7005e0484033800d08220064012841b0012106400183fb0c6232bc05d403383ee10240008030804b18a42764019824217fc2048da90002037a00bc08f002a00740fb812100ce00d41f9840f004a002400b80cf003213143038135086a000c0178ee307be023c1fa840d14f64bf401985bb1b063f94a6c803f078a22744858805068202540558a7f04ee04543918dde8033048400e81f700ce00d421a8003005e0fd400c809301820512049c121003a00940fb8067006a0fd400c8435000600bc77183df012600ccad481a0812b3c540d98f1e812703c4092408f803a07dc0908067006a10d40178003011e1b640a2408f83ee048400e8067006a000c01783f5089e00b400b840f07e6023c84c8009019e1d34362801907e2042497e408fa74a1d82033d167011e45a201ac021003a113c090802d03ee005c01a8001250e037201ac1f7003a00bc018c12f025900be02d91fc803b00b40fb901901c20074012816700bd00760fb8159030e009400186490e6a00747fc843f029d009601681f7037201340008025030205fc46a86a723c2061c01e81d30031002e00581a0804b06e40fb8001009a074c001844f005a009401791fd086a4afc066402f837207dc000804d03a6000c016901902b2552a012c0250372000c0fb960b257e033c083843b10c100960dc81f7000201340e98003089e0094008802f2312031c1099548805f055c21a81ec804b07dc000804d03a6000c2278121005a44448f0815701f210d495f80dd038600d2001c0670006005e0bf8007222205a2001c1f7002e019c8fe9163089e00b4012800301aa2644888802b0e1e0fcc03f4009991e0fcc0104003801207dc32b800322c64a7c99481a0801307dc033801723fa195c001801d00120484016820902d200942328052804b07dc033801723fa195c001801d0012113c0168435004a4a1c847401783ee00b403380030cae007480c802f030e1a9c46a844f002e17d4943908f087a00240b383f6805f462402f4017830e1b6c36f86d10bfe00b480c81f70cae000c00e916300ce456c8338009009a00bc00b80111b3a032c104889d07ed00be0fb8001030e1a9c46a802d2032195c001801d0012019c22791112a4200940d480ce804b034c13c401d805e49ac012861f030d000e0fb8657005a000c00e862322d2459c04681da803b07dc0018657005a061c80c861f02c205dc0678031003a02360269268803b187c00e900722c60f040338121005a014c01180992a7201dc03c808d034202b40de8c4d1a520614ad4408d826a04dc18c4031830e187c016901922c6019c06a9111098a13b200ec067005a10fc8fe80932032444404a400383ee0024033802d000647f480c8031011a00b403391fd203200c46bc801c801300240ac4003813e000c10282071bb9027e00196191ba9027602a809e811f01340f1400b80521254047847f089e00b405282090242352402c80ef013a43d408e801102c605b430f8ce71396002c101807902a61034013416d805a023c23f80a50242))) (q (ReplayFast.packedGroup 6 0xfc76f80b904223ada015ca81002a013c0208029005e00ac019818f009a00c432490e300765362015c021008203f40248029005600bc0be80cf089e0064043804d030e4784018803d001a05f432c94810c92027425f8a7b1d9a04aca8f85b90dde0e8c7f6402b82fa113c067802b007204c427080c928c600cc105402f80ba00ba020c14d0081013e20680150306069c540808714f62a0403985b9003229b41f28a8280970eacabf85b91c99011e41a88330035011609080a0803b0484086400180020072005c00b02a1010e0009570801b12a4006403b8242026a01bc06f001900d600581928067002c0d2402b824235a2012c1212d41008ea6f800c803f002c372401b8016227200cc00b14fd005e227802d0372356c6ac9286802b002403c8a808027072c0204011801606e42278e8702d64fcc1f880810126211409984fd04da0912007c1eb02164ca40258d65024200048c087150e1e113c01684112a0a05a400f807f29b20fcc0c3400d800227a2005c0e50022002c04b8a85001a29ec007838d023604a2007c00f01da2a0a008c00f015e039458e80010022003c0068a7b015e002c04b8a8513ee53f44f288f928f2069a008c059001e02bc56a400f8026000400c800d001e005c0d08191002a002c03b803f00ca00440689675016e05cc053873f120e096c82e93de80230484000800f001601dc00c801b001a005c0d08191031e005402780e5007e00b403681bb047610f40c39181290e1bec3688907002213b4ae4905d07420cfc3ed8a048037048400581e71486029a00cc02902ae0484014800b086a06ea00bc00b081a048401f800f023e0ef41a1800b00ee029c45481fd062658fc05281e701ca013c37680b50ca2018c1b4816f028d003e0078028802702ec005400f807e07bc00580770e7e029c276801f001602ec0908001007e07bc00580770e7e193c006849501c610d421e80a70daa29ec03686a7008e1bbc74580430a5e079c04b80e50022113c05e8157001e241c009822504520c8401d96cd19de0d241d195c913de005c1c592810109004e000802b01b10046090864d089e42a2007c12106fa5232006c40d0017048400880af001a00a400c851f00150036008803f001a028c1a183b906d2003c008803f001a02bc1a1908f18bd003609080110052006453d80a5015e003403340118002068400a80e50042008c019802500220c84ac983c3003629ec02289f280230004019802103420054009801b0022059c005911504c61cfa008c013024200442c68033002a0084579802880230004090803300aa014c00a81a10042006c01a808f002100d600080348037048402a84bb045a165a009c0150066009407280130fa2020c32982272c96015c10040138002048401980550046009403480530042068400a80e5003603a4b0081e9031e00dc04f87350e66343c0098a4906a203fc0738db904c2014201bc00101d200fc02f805b027602c4046401b82420004019805500460094034805301ca006c000803700d604047028f8902ea3e72035c08b00510046847805f00220232034c00101ca059c0ce87d1003601aa019c001004600344fe4023801a29e400081a10066059c038802900d2008c00081a1006601c40b3800d14f201ec53d8091031a3c5408b8e2081230394540407180020684019800d01ca00a40388a7900f629ec048818d150102460008167012233ec6ed407b800200540748227022101c60068a79000200a40d0803302ce4a8c011c0230025015e0908139230100ce000800b031e044cae48057247900be9518156801b00cc264800d00e200a404581b8801b00a40908001001a00cc20c8169005d003600081210066026426490651dea5204016800d012a107422791e1016608fa019c03300ba4a8c0ad405d800233ea019c0010992008405f8033015e059c0d0805d0022057a02ec001099200cc05781a1002a059c02480bf0042105c0609329018641a4808823d007a01741ff802880bb0484201805d00f5030e26480bf2512089401f40c1899200cc0578015004214940a440338066002c28f8070817f017c0b3824080f700b403d409380aa024a02dc4bb00b500ae0159162817b01340e940bb80ee47e2056c04d1ff902ae01681e4814f593c01f40a3815e58fa036c06d007d007e0bf801e813f19ec01f40998ce200fa04ac6d91b91024e0cc80a28123113c0ab92a30242017c047c73302b9023601f811900bd022e3998142810b000453180f314c900960008dcd004901e603c80fc81031b84a0940778d0a00fa03ac001107901ce090807680e301342b2406b80023e640058d65213e383c0ba91151f55019e0b88e970016066454a81551605005e000801680a3000402840598052525402c800880c3000c554403f8052000c5344011817a05f4067803f097e004409c84d480b702f410b80da80a356fc02889ee809f00040f98028807f00442c7931501750046008800d07fa5c1201bccfb009d001e0008103000e00d667d805b247a06b40144007809a001c01840158002425a004c0010341001e40d80fc800300a4000820914e5000600386a70002005404b80e50daa00241188a8514ce2a0c5408a79075616f4683945b1fc229c44e693c906425ad45364009800e005436a800101ca025c3538209046206641f88a67006e) (q (ReplayFast.packedGroup 4 0x24005802d089e00040cc8167000e000c006800f081a086c20785d50049000e00480050016103453d80010332059c00396991509000600780050006002c2068a7b0002004c542801b0f3e004453c85351e56000c007800d0016006c0b58047019e10343a687cd0c020072009c013001100360be80098012000e00183cd034d002e00280190296003478b800f0015000e00c8183002a005c00181f10011000e002800f002a060c0148a85005a000c227840d14d200840a5800d00124dac53887a1001635fc2938f8e802f060c0138008802b00540118a6c802b00a45428075004e02a400b400f8fb20012003d15702fa06e403e80ab1a3e1d3485a4005805200540028a81078e042c052817d03d606f4039840d081e1bbc3878a7b000e003c030801f010e012c1c4838d15f1007e33e92b4800f0054052800503d6103453d810b037a1bbc540808714e6022402540059502005401580050052021c0528a73000e103453d808900961bbc0de8043023a02b401f4007814a103453d81f5005a01cc0be81b502ae48747438033003e00d41fa8c8f032a518c34e8045026e0e141c38087003216e40a08a72800b00a45408007002a01340be8003037200bc00280311002203431180fb0032003478a8efd1ce2376478f8f1d09a2266401b82b10e8a) (ReplayFast.packedGroup 0 0x52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40121 : (runProg 6 (evenMask 217) (s40121,get4 s40121 0) p40121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h99 h103 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4049 u12 12) u14 14) u76 76) u78 78)
  have u81 := (R (R (R (R Z4050 u12 12) u14 14) u76 76) u78 78)
  have u33 := (R (R (R (R Z4051 u12 12) u14 14) u76 76) u78 78)
  have u97 := (R (R (R (R Z4052 u12 12) u14 14) u76 76) u78 78)
  have good : Claims4 f s40121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3083,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R (R Z4746 u12 12) u76 76),Z998,Z998⟩,⟨Z1758,Z5226,Z1758,Z1758⟩,⟨(R u113 Z2511 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3298,Z174,Z174⟩,⟨Z1192,(R (R (R (R Z4918 u12 12) u14 14) u76 76) u78 78),Z1192,Z1192⟩,⟨(R Z1971 u104 104),Z5689,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2671,Z7310,Z2671,Z2671⟩⟩,⟨⟨(R u103 Z341 103),Z3493,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1391,(R (R Z4993 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2188,Z6276,Z2188,Z2188⟩,⟨(R u103 Z2819 103),(R (R Z7637 u24 24) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3756,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5085 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R Z6608 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2988,(R Z7767 u64 64),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3099,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1036 u88 88),Z4789,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1829,Z5337,Z1829,Z1829⟩,⟨(R u113 Z2550 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R (R Z4937 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2045,Z5811,Z2045,Z2045⟩,⟨(R u113 Z2720 113),(R Z7397 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3575,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1413,(R (R Z5011 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2225,(R (R Z6404 u24 24) u88 88),Z2225,Z2225⟩,⟨Z2846,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z3797,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R Z1552 u78 78),(R (R Z5112 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2335 45),Z6668,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3006,Z7830,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3181 u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z4859,Z1114,Z1114⟩,⟨Z1858,Z5378,Z1858,Z1858⟩,⟨(R u49 Z2590 49),Z7061,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z283,Z3335,Z283,Z283⟩,⟨Z1341,(R (R Z4956 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z6004,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2757,(R (R Z7509 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z495,Z3617,Z495,Z495⟩,⟨Z1443,(R (R Z5039 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2259,(R (R Z6466 u24 24) u88 88),Z2259,Z2259⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7684 u24 24) u64 64) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z924,Z3854,Z924,Z924⟩,⟨(R u93 Z1590 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6794 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3038⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z3235 u64 64),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1144 u88 88),Z4901,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1930,Z5589,Z1930,Z1930⟩,⟨Z2649,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2649,Z2649⟩⟩,⟨⟨Z317,Z3395,Z317,Z317⟩,⟨Z1359,(R (R Z4975 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2171,Z6118,Z2171,Z2171⟩,⟨Z2780,(R (R Z7571 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z551,Z3691,Z551,Z551⟩,⟨(R u29 Z1474 29),(R (R Z5057 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2290 u76 76),Z6508,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2967,Z7720,Z2967,Z2967⟩⟩,⟨⟨Z968,Z3883,Z968,Z968⟩,⟨(R Z1654 u88 88),(R (R Z5177 u14 14) u78 78),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6825 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3087,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1005,(R (R Z4750 u12 12) u76 76),Z1005,Z1005⟩,⟨(R Z1762 u97 97),Z5246,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2522,Z6872,Z2522,Z2522⟩⟩,⟨⟨Z183,Z3302,Z183,Z183⟩,⟨(R Z1197 u88 88),(R (R Z4922 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,Z5758,Z1975,Z1975⟩,⟨Z2675,Z7318,Z2675,Z2675⟩⟩,⟨⟨(R u103 Z345 103),Z3500,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1400,(R (R Z4998 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2199,Z6350,Z2199,Z2199⟩,⟨(R u103 Z2823 103),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z746 u16 16),Z3761,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5090 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2992,(R Z7801 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3103,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u88 88),Z4804,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1833,Z5342,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R Z6993 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,(R (R Z4941 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2049,Z5938,Z2049,Z2049⟩,⟨Z2736,Z7494,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z408 1),Z3585,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,(R (R Z5017 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u99 Z2233 99),Z6426,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7670 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z3813,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z6704,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3018,(R Z7841 u64 64),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3198,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),Z4865,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1870 u104 104),Z5383,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7088,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z292,Z3352,Z292,Z292⟩,⟨Z1345,(R (R Z4962 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨Z2768,(R Z7521 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3632,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1450,(R (R Z5043 u12 12) u76 76),Z1450,Z1450⟩,⟨(R Z2267 u12 12),(R (R Z6474 u24 24) u88 88),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u113 Z2927 113),Z7690,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z931 u81 81),Z3866,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1594 93),(R (R Z5154 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),(R Z6805 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3044⟩⟩,⟨⟨⟨Z141,Z3258,Z141,Z141⟩,⟨Z1148,(R (R (R (R Z4905 u12 12) u14 14) u76 76) u78 78),Z1148,Z1148⟩,⟨Z1937,Z5610,Z1937,Z1937⟩,⟨Z2653,Z7152,Z2653,Z2653⟩⟩,⟨⟨(R Z324 u39 39),Z3422,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1370,(R (R Z4979 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2176,(R Z6166 u64 64),Z2176,Z2176⟩,⟨Z2784,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2784,Z2784⟩⟩,⟨⟨Z557,Z3708,Z557,Z557⟩,⟨(R u93 Z1485 93),(R (R Z5063 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2294 u76 76),(R Z6538 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2972,(R Z7731 u64 64),Z2972,Z2972⟩⟩,⟨⟨Z979,(R (R (R (R Z4733 u12 12) u14 14) u76 76) u78 78),Z979,Z979⟩,⟨(R Z1734 u33 33),(R (R Z5182 u14 14) u78 78),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u80 Z2477 80),(R Z6831 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3091,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R (R Z4761 u14 14) u78 78),Z1019,Z1019⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5315,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2526 49),(R (R Z6889 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z190,Z3306,Z190,Z190⟩,⟨Z1254,(R (R Z4927 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5783,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2679,(R (R (R Z7335 u24 24) u88 88) u104 104),Z2679,Z2679⟩⟩,⟨⟨Z354,Z3528,Z354,Z354⟩,⟨Z1404,(R (R Z5002 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2212,Z6364,Z2212,Z2212⟩,⟨(R u103 Z2830 103),(R (R Z7650 u24 24) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z756 80),Z3765,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1507 29),(R (R Z5096 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6644,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2996,(R (R Z7807 u64 64) u104 104),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 (R u29 Z3121 29) 45),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1057 29),Z4823,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,Z5362,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z7013 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z259,Z3324,Z259,Z259⟩,⟨Z1323,(R (R Z4946 u12 12) u76 76),Z1323,Z1323⟩,⟨(R Z2053 u39 39),Z5978,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2747,(R Z7500 u64 64),Z2747,Z2747⟩⟩,⟨⟨(R u65 Z441 65),Z3591,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1426,(R (R Z5023 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2243,(R Z6446 u64 64),Z2243,Z2243⟩,⟨Z2868,(R (R Z7674 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z901,Z3826,Z901,Z901⟩,⟨(R u29 Z1566 29),(R (R Z5136 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2381 u78 78),(R Z6723 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3029⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,Z4874,Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z5399,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z7100,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3359,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1350,(R (R Z4966 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2152,(R (R Z6054 u24 24) u88 88),Z2152,Z2152⟩,⟨Z2772,(R Z7530 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z525,Z3639,Z525,Z525⟩,⟨(R Z1462 u76 76),(R (R Z5047 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2271,(R (R Z6482 u24 24) u88 88),Z2271,Z2271⟩,⟨(R u113 Z2939 113),(R Z7706 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z936,Z3875,Z936,Z936⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5160 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2424 109),Z6812,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3048⟩⟩,⟨⟨⟨Z160,Z3263,Z160,Z160⟩,⟨Z1167,(R (R (R (R Z4909 u12 12) u14 14) u76 76) u78 78),Z1167,Z1167⟩,⟨Z1947,Z5616,Z1947,Z1947⟩,⟨Z2661,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u103 Z330 103),Z3430,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1380,(R (R Z4984 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2180,Z6192,Z2180,Z2180⟩,⟨Z2789,(R Z7605 u104 104),Z2789,Z2789⟩⟩,⟨⟨(R Z561 u76 76),Z3719,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5071 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z6548,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2978,(R Z7743 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z985 u81 81),(R (R Z4737 u12 12) u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1749,(R (R Z5190 u14 14) u78 78),Z1749,Z1749⟩,⟨(R u49 Z2491 49),(R Z6840 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3095,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1029,(R (R Z4767 u14 14) u78 78),Z1029,Z1029⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5327,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2530 49),Z6949,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3310,Z194,Z194⟩,⟨(R u93 Z1286 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z5788,Z2041,Z2041⟩,⟨(R u113 Z2708 113),(R Z7361 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3540,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1409,(R (R Z5007 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u99 Z2220 99),Z6392,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2835,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u80 Z811 80),Z3787,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1530 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),(R Z6651 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3000,(R (R Z7817 u64 64) u104 104),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 (R u93 Z3151 93) 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z4848,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1848 99),Z5372,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2577 49),Z7039,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3328,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1330,(R (R Z4951 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u45 Z2090 45),Z5992,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2751,(R (R Z7505 u24 24) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z455,Z3613,Z455,Z455⟩,⟨(R Z1438 u12 12),(R (R Z5027 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2248,(R (R Z6454 u24 24) u88 88),Z2248,Z2248⟩,⟨(R Z2888 u88 88),(R (R Z7678 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z920,Z3843,Z920,Z920⟩,⟨(R u93 Z1580 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),(R Z6763 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3033⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3211,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z4891,Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z5434,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,(R (R Z7111 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z302,Z3382,Z302,Z302⟩,⟨Z1355,(R (R Z4970 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2164,Z6080,Z2164,Z2164⟩,⟨Z2776,Z7555,Z2776,Z2776⟩⟩,⟨⟨(R Z535 u12 12),Z3672,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2279,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2279,Z2279⟩,⟨Z2958,Z7712,Z2958,Z2958⟩⟩,⟨⟨(R Z959 u17 17),Z3879,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5173 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),(R (R (R Z6821 u24 24) u88 88) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3052⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3294,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1186,(R (R (R (R Z4914 u12 12) u14 14) u76 76) u78 78),Z1186,Z1186⟩,⟨Z1957,Z5668,Z1957,Z1957⟩,⟨Z2666,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z334,Z3465,Z334,Z334⟩,⟨Z1384,(R (R Z4989 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2184,(R (R Z6246 u24 24) u88 88),Z2184,Z2184⟩,⟨Z2815,(R Z7622 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z618,Z3730,Z618,Z618⟩,⟨(R u93 Z1493 93),(R (R Z5079 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),(R Z6568 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2984,Z7749,Z2984,Z2984⟩⟩,⟨⟨Z991,(R (R Z4741 u12 12) u76 76),Z991,Z991⟩,⟨Z1753,Z5198,Z1753,Z1753⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6847 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3084,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z999,(R (R Z4747 u12 12) u76 76),Z999,Z999⟩,⟨(R Z1759 u97 97),Z5232,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2512 113),Z6863,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z177,Z3299,Z177,Z177⟩,⟨Z1193,(R (R (R (R Z4919 u12 12) u14 14) u76 76) u78 78),Z1193,Z1193⟩,⟨(R Z1972 u104 104),Z5716,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2672,Z7314,Z2672,Z2672⟩⟩,⟨⟨(R u103 Z342 103),Z3495,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1394,(R (R Z4995 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2189,Z6284,Z2189,Z2189⟩,⟨Z2820,(R (R Z7638 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z724,Z3758,Z724,Z724⟩,⟨(R u93 Z1498 93),(R (R Z5086 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R Z6616 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,(R Z7797 u104 104),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1037 u88 88),Z4790,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1830,Z5338,Z1830,Z1830⟩,⟨(R u113 Z2551 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3315,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1304 u81 81),(R (R Z4938 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2046,Z5841,Z2046,Z2046⟩,⟨(R u113 Z2726 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3578,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1414,(R (R Z5012 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u99 Z2229 99),Z6412,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2852,(R (R Z7667 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z3799,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨Z1553,(R (R Z5113 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u45 Z2337 45),(R Z6670 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3009,(R Z7831 u64 64),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3182 u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),Z4861,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1859,Z5379,Z1859,Z1859⟩,⟨(R Z2600 u35 35),Z7082,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨Z285,Z3339,Z285,Z285⟩,⟨Z1342,(R (R Z4957 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2762,(R (R Z7510 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z505,Z3618,Z505,Z505⟩,⟨Z1444,(R (R Z5040 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2263,(R (R Z6468 u24 24) u88 88),Z2263,Z2263⟩,⟨Z2893,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z926,Z3860,Z926,Z926⟩,⟨(R u93 Z1591 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),Z6795,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3237,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),Z4902,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,Z5591,Z1934,Z1934⟩,⟨Z2650,Z7121,Z2650,Z2650⟩⟩,⟨⟨Z321,Z3399,Z321,Z321⟩,⟨Z1360,(R (R Z4976 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2172,(R (R Z6122 u24 24) u88 88),Z2172,Z2172⟩,⟨Z2781,(R (R Z7572 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z554,Z3692,Z554,Z554⟩,⟨(R u29 Z1477 29),(R (R Z5059 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2291 u76 76),Z6516,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2968,Z7721,Z2968,Z2968⟩⟩,⟨⟨Z969,Z3884,Z969,Z969⟩,⟨Z1712,(R (R Z5179 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u80 Z2468 80),(R (R Z6826 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3061⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3088,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1009,(R (R Z4752 u14 14) u78 78),Z1009,Z1009⟩,⟨(R Z1763 u97 97),Z5248,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2523 49),(R Z6873 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,Z3303,Z186,Z186⟩,⟨(R Z1198 u88 88),(R (R Z4923 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1976 u104 104),Z5759,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2676,(R (R Z7320 u24 24) u88 88),Z2676,Z2676⟩⟩,⟨⟨(R u103 Z346 103),Z3501,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1401,(R (R Z4999 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2205,(R (R Z6354 u24 24) u88 88),Z2205,Z2205⟩,⟨(R u103 Z2827 103),(R (R Z7645 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z747 u16 16),Z3762,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z6630,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2993,(R (R Z7802 u64 64) u104 104),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3104,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u88 88),Z4809,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1834,Z5345,Z1834,Z1834⟩,⟨(R u113 Z2555 113),Z6994,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3319,Z244,Z244⟩,⟨Z1317,(R (R Z4942 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2050,Z5942,Z2050,Z2050⟩,⟨Z2742,Z7495,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z420 1),Z3586,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1420,(R (R Z5018 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u99 Z2235 99),Z6432,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7671 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z883,Z3818,Z883,Z883⟩,⟨(R u29 Z1557 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),(R Z6706 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3023,(R Z7842 u64 64),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3200,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1120,Z4867,Z1120,Z1120⟩,⟨Z1871,Z5388,Z1871,Z1871⟩,⟨(R u113 Z2605 113),Z7092,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3353,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1347,(R (R Z4963 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2145,(R Z6026 u64 64),Z2145,Z2145⟩,⟨Z2769,Z7527,Z2769,Z2769⟩⟩,⟨⟨(R Z509 u76 76),Z3633,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1452,(R (R Z5044 u12 12) u76 76),Z1452,Z1452⟩,⟨(R Z2268 u12 12),(R (R Z6476 u24 24) u88 88),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u113 Z2928 113),Z7691,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z932 u81 81),Z3868,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1595 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3045⟩⟩,⟨⟨⟨Z147,Z3259,Z147,Z147⟩,⟨Z1160,(R (R (R (R Z4906 u12 12) u14 14) u76 76) u78 78),Z1160,Z1160⟩,⟨Z1940,Z5613,Z1940,Z1940⟩,⟨Z2654,Z7156,Z2654,Z2654⟩⟩,⟨⟨(R Z325 u39 39),Z3424,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1375,(R (R Z4980 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2177,Z6180,Z2177,Z2177⟩,⟨Z2785,Z7582,Z2785,Z2785⟩⟩,⟨⟨Z558,Z3710,Z558,Z558⟩,⟨(R u93 Z1486 93),(R (R Z5067 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),(R Z6540 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2973,(R Z7732 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z980,(R (R Z4734 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1735 u33 33),(R (R Z5183 u14 14) u78 78),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u80 Z2480 80),Z6832,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3092,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z4764 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u99 Z1799 99),Z5316,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2527 49),Z6903,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3307,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1255 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5784,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2680,(R (R Z7336 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨Z357,Z3531,Z357,Z357⟩,⟨Z1406,(R (R Z5003 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u99 Z2217 99),Z6376,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2831,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z757 80),Z3767,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1509 29),(R (R Z5098 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z6648,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2997,(R Z7809 u104 104),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 (R u93 Z3141 93) 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4829,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z5363,Z1838,Z1838⟩,⟨Z2574,(R (R Z7015 u64 64) u104 104),Z2574,Z2574⟩⟩,⟨⟨Z263,Z3325,Z263,Z263⟩,⟨Z1324,(R (R Z4948 u12 12) u76 76),Z1324,Z1324⟩,⟨(R Z2054 u39 39),(R (R Z5982 u24 24) u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2748,(R (R Z7501 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z446 65),Z3594,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1428,(R (R Z5024 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2244,(R (R Z6450 u24 24) u88 88),Z2244,Z2244⟩,⟨Z2871,(R (R Z7675 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z906 u17 17),Z3827,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1567 29),(R (R Z5137 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R (R Z6736 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3030⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3207,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1131,Z4883,Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z5407,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z7107 u24 24) u88 88),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3372,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1351,(R (R Z4967 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2156,(R (R Z6056 u24 24) u88 88),Z2156,Z2156⟩,⟨Z2773,Z7546,Z2773,Z2773⟩⟩,⟨⟨Z530,Z3641,Z530,Z530⟩,⟨(R Z1463 u76 76),(R (R Z5049 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2273,(R (R Z6484 u24 24) u88 88),Z2273,Z2273⟩,⟨Z2942,(R Z7709 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z941,Z3876,Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5162 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,(R Z6817 u64 64),Z2435,Z2435⟩,Z3049⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3291,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1169 u24 24),(R (R (R (R Z4910 u12 12) u14 14) u76 76) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,Z5618,Z1948,Z1948⟩,⟨Z2663,(R (R Z7231 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨Z331,Z3460,Z331,Z331⟩,⟨Z1381,(R (R Z4986 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2181,Z6216,Z2181,Z2181⟩,⟨Z2796,(R (R Z7611 u64 64) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z562 u76 76),Z3725,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5072 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z6560,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,(R Z7746 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4738 u12 12) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1750,(R (R Z5192 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u49 Z2492 49),Z6841,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3096,Z35,Z35⟩,⟨Z1030,Z4774,Z1030,Z1030⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5329,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2531 49),Z6953,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3311,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,Z5798,Z2042,Z2042⟩,⟨(R u113 Z2713 113),(R Z7370 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3542,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1410,(R (R Z5008 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2222,Z6396,Z2222,Z2222⟩,⟨Z2840,(R (R (R Z7663 u24 24) u88 88) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z812 80),Z3793,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1531 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),(R Z6652 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3003,Z7820,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3158,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z4852,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1852 99),Z5373,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u49 Z2579 49),(R (R Z7041 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3329,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1335,(R (R Z4952 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u109 Z2110 109),(R Z5998 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2752,(R (R Z7506 u24 24) u88 88),Z2752,Z2752⟩⟩,⟨⟨Z459,Z3614,Z459,Z459⟩,⟨(R Z1439 u12 12),(R (R Z5028 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2250,(R (R Z6456 u24 24) u88 88),Z2250,Z2250⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7680 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z921,Z3847,Z921,Z921⟩,⟨(R u93 Z1581 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),(R (R Z6767 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3034⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z3232 u64 64),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1141,Z4895,Z1141,Z1141⟩,⟨Z1924,Z5470,Z1924,Z1924⟩,⟨Z2645,(R (R Z7112 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z303,Z3384,Z303,Z303⟩,⟨Z1356,(R (R Z4972 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2165,Z6084,Z2165,Z2165⟩,⟨Z2777,Z7562,Z2777,Z2777⟩⟩,⟨⟨(R Z536 u12 12),Z3675,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1469 29),(R (R Z5054 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2280,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2280,Z2280⟩,⟨Z2959,Z7715,Z2959,Z2959⟩⟩,⟨⟨(R Z960 u17 17),Z3880,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u80 Z1642 80),(R (R Z5174 u14 14) u78 78),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6822 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3054⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3295,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1187,(R (R (R (R Z4915 u12 12) u14 14) u76 76) u78 78),Z1187,Z1187⟩,⟨Z1967,Z5669,Z1967,Z1967⟩,⟨Z2667,(R Z7277 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u103 Z335 103),Z3488,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1385,(R (R Z4990 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2185,(R (R Z6248 u24 24) u88 88),Z2185,Z2185⟩,⟨(R u103 Z2816 103),(R (R Z7633 u24 24) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3732,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5081 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),(R Z6602 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,(R Z7753 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z992,(R (R Z4742 u12 12) u76 76),Z992,Z992⟩,⟨Z1755,Z5205,Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z6856 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3085,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1003,(R (R Z4748 u12 12) u76 76),Z1003,Z1003⟩,⟨(R Z1760 u97 97),Z5234,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2515 113),Z6867,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z179,Z3300,Z179,Z179⟩,⟨(R Z1195 u88 88),(R (R (R (R Z4920 u12 12) u14 14) u76 76) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1973 u104 104),Z5754,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2673,Z7316,Z2673,Z2673⟩⟩,⟨⟨Z343,Z3496,Z343,Z343⟩,⟨Z1395,(R (R Z4996 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2193,Z6288,Z2193,Z2193⟩,⟨(R u103 Z2821 103),(R (R Z7641 u24 24) u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z741,Z3759,Z741,Z741⟩,⟨(R u93 Z1499 93),(R (R Z5087 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),(R Z6622 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,(R Z7798 u104 104),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3101,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),Z4796,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1831,Z5339,Z1831,Z1831⟩,⟨(R u113 Z2552 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3316,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z4939 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2047,(R (R Z5906 u24 24) u88 88),Z2047,Z2047⟩,⟨Z2731,Z7490,Z2731,Z2731⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3581,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1415,(R (R Z5014 u12 12) u76 76),Z1415,Z1415⟩,⟨(R u99 Z2230 99),(R Z6420 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z2861 u64 64),(R (R Z7668 u24 24) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z3800,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5114 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6680,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3011,(R Z7832 u64 64),Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z87,Z3195,Z87,Z87⟩,⟨(R Z1117 u24 24),Z4862,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1860,Z5380,Z1860,Z1860⟩,⟨(R u113 Z2602 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,Z3341,Z286,Z286⟩,⟨Z1343,(R (R Z4959 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u109 Z2128 109),Z6008,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2763,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3619,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1446,(R (R Z5041 u12 12) u76 76),Z1446,Z1446⟩,⟨(R Z2264 u12 12),(R (R Z6470 u24 24) u88 88),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u49 Z2895 49),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z927,Z3861,Z927,Z927⟩,⟨(R u93 Z1592 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),Z6799,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3042⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3242,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1146,Z4903,Z1146,Z1146⟩,⟨Z1935,Z5598,Z1935,Z1935⟩,⟨Z2651,Z7130,Z2651,Z2651⟩⟩,⟨⟨(R Z322 u39 39),Z3413,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1368,(R (R Z4977 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2174,(R (R Z6124 u24 24) u88 88),Z2174,Z2174⟩,⟨Z2782,(R (R Z7575 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z555,Z3694,Z555,Z555⟩,⟨(R u29 Z1483 29),(R (R Z5060 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2292 u76 76),Z6524,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2969,(R Z7722 u64 64),Z2969,Z2969⟩⟩,⟨⟨Z970,Z3885,Z970,Z970⟩,⟨Z1723,(R (R Z5180 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u80 Z2471 80),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3089,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R (R Z4753 u14 14) u78 78),Z1017,Z1017⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5302,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2524 49),(R Z6882 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3304,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1199 u88 88),(R (R Z4925 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5772,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2677,(R (R Z7332 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z347,Z3505,Z347,Z347⟩,⟨Z1402,(R (R Z5000 u12 12) u76 76),Z1402,Z1402⟩,⟨(R Z2210 u35 35),(R (R Z6356 u24 24) u88 88),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2828,(R (R Z7648 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z748 u16 16),Z3763,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6636,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2994,(R Z7805 u104 104),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3105,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,Z4810,Z1042,Z1042⟩,⟨Z1835,Z5353,Z1835,Z1835⟩,⟨(R u113 Z2556 113),(R Z7009 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3320,Z247,Z247⟩,⟨Z1321,(R (R Z4943 u12 12) u76 76),Z1321,Z1321⟩,⟨(R Z2051 u39 39),Z5966,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2743,Z7498,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z434 65),Z3587,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1422,(R (R Z5019 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2238,Z6440,Z2238,Z2238⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7672 u24 24) u64 64) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z894,Z3820,Z894,Z894⟩,⟨(R u29 Z1564 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),(R Z6710 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3026,(R Z7851 u64 64),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3201,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1121 u24 24),Z4872,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1894 u33 33) u39 39),Z5389,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),Z7093,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3355,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1348,(R (R Z4964 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2150,Z6036,Z2150,Z2150⟩,⟨Z2770,Z7528,Z2770,Z2770⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3635,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1454,(R (R Z5045 u12 12) u76 76),Z1454,Z1454⟩,⟨Z2269,(R (R Z6478 u24 24) u88 88),Z2269,Z2269⟩,⟨(R u113 Z2933 113),(R Z7696 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z933 u81 81),Z3873,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1606,(R (R Z5156 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6807,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3046⟩⟩,⟨⟨⟨Z148,Z3260,Z148,Z148⟩,⟨Z1161,(R (R (R (R Z4907 u12 12) u14 14) u76 76) u78 78),Z1161,Z1161⟩,⟨Z1943,Z5614,Z1943,Z1943⟩,⟨Z2659,(R Z7157 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z328,Z3425,Z328,Z328⟩,⟨Z1376,(R (R Z4981 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2178,(R (R Z6186 u24 24) u88 88),Z2178,Z2178⟩,⟨Z2786,(R Z7587 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R Z559 u76 76),Z3716,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5069 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z6544,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2975,(R Z7741 u104 104),Z2975,Z2975⟩⟩,⟨⟨(R Z983 u81 81),(R (R Z4735 u12 12) u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1736 u33 33),(R (R Z5184 u14 14) u78 78),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2482 u104 104),Z6833,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3093,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1024,(R (R Z4765 u14 14) u78 78),Z1024,Z1024⟩,⟨(R u99 Z1800 99),Z5321,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2528 49),(R Z6909 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3308,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u29 Z1260 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5786,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2681,(R (R Z7341 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z360,Z3533,Z360,Z360⟩,⟨Z1407,(R (R Z5005 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2218,Z6378,Z2218,Z2218⟩,⟨(R u103 Z2832 103),(R (R (R Z7660 u24 24) u88 88) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z758 80),Z3769,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1527 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2326 109),(R Z6649 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2998,(R (R Z7811 u64 64) u104 104),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 (R u93 Z3147 93) 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4839,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1846 99),Z5364,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2575,Z7017,Z2575,Z2575⟩⟩,⟨⟨(R Z269 u14 14),Z3326,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1327,(R (R Z4949 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2083,(R (R Z5984 u24 24) u88 88),Z2083,Z2083⟩,⟨Z2749,(R (R Z7502 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z447 65),Z3595,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1431,(R (R Z5025 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2245,(R (R Z6451 u24 24) u88 88),Z2245,Z2245⟩,⟨Z2877,(R (R Z7676 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z907 u17 17),Z3829,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1568 29),(R (R Z5138 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z6741,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3208,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,Z4886,Z1138,Z1138⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5409,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2616 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3375,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1353,(R (R Z4968 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2157,Z6060,Z2157,Z2157⟩,⟨Z2774,(R Z7551 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z531,Z3665,Z531,Z531⟩,⟨(R Z1464 u76 76),(R (R Z5051 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2274,(R (R Z6486 u24 24) u88 88),Z2274,Z2274⟩,⟨Z2946,(R Z7710 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z943,Z3877,Z943,Z943⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5163 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2446,(R (R Z6818 u24 24) u88 88),Z2446,Z2446⟩,Z3050⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3292,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1170 u24 24),(R (R (R (R Z4911 u12 12) u14 14) u76 76) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1950,Z5624,Z1950,Z1950⟩,⟨Z2664,(R (R Z7232 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z332,Z3462,Z332,Z332⟩,⟨Z1382,(R (R Z4987 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2182,Z6224,Z2182,Z2182⟩,⟨Z2802,Z7612,Z2802,Z2802⟩⟩,⟨⟨(R Z563 u76 76),Z3726,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5073 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z6564,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2982,(R (R Z7747 u64 64) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4739 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1751,Z5193,Z1751,Z1751⟩,⟨(R u49 Z2495 49),Z6842,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3097,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,Z4781,Z1031,Z1031⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5330,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2532 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3312,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1292 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,Z5800,Z2043,Z2043⟩,⟨(R u113 Z2714 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z3564,Z380,Z380⟩,⟨Z1411,(R (R Z5009 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u99 Z2223 99),(R Z6398 u64 64),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2841,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z813 80),Z3794,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1533 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z6656,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3004,Z7821,Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3179 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1091 u81 81),Z4856,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u99 Z1853 99),Z5375,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2586 49),Z7054,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z276,Z3331,Z276,Z276⟩,⟨Z1336,(R (R Z4954 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u109 Z2115 109),(R Z6000 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2754,(R (R Z7507 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z469,Z3615,Z469,Z469⟩,⟨Z1440,(R (R Z5036 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2253,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2253,Z2253⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z922,Z3848,Z922,Z922⟩,⟨(R u93 Z1582 93),(R (R Z5145 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),(R Z6778 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3035⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3233 u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z4898,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1925,Z5531,Z1925,Z1925⟩,⟨Z2646,(R (R Z7113 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨Z308,Z3385,Z308,Z308⟩,⟨Z1357,(R (R Z4973 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2166,Z6096,Z2166,Z2166⟩,⟨Z2778,(R (R Z7567 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z537 u12 12),Z3677,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1470 29),(R (R Z5055 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2282,Z6496,Z2282,Z2282⟩,⟨Z2962,Z7716,Z2962,Z2962⟩⟩,⟨⟨(R Z962 u17 17),Z3881,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u80 Z1648 80),(R (R Z5175 u14 14) u78 78),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6823 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3055⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3296,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1190,(R (R (R (R Z4916 u12 12) u14 14) u76 76) u78 78),Z1190,Z1190⟩,⟨Z1968,Z5670,Z1968,Z1968⟩,⟨Z2668,Z7307,Z2668,Z2668⟩⟩,⟨⟨(R u103 Z336 103),Z3489,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1388,(R (R Z4991 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2186,(R Z6262 u104 104),Z2186,Z2186⟩,⟨Z2817,(R (R (R Z7635 u24 24) u88 88) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3735,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5082 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),(R Z6604 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2986,Z7757,Z2986,Z2986⟩⟩,⟨⟨Z993,(R (R Z4744 u12 12) u76 76),Z993,Z993⟩,⟨Z1756,Z5207,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z6857 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3086,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1004,(R (R Z4749 u12 12) u76 76),Z1004,Z1004⟩,⟨(R Z1761 u97 97),Z5237,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6868 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z180,Z3301,Z180,Z180⟩,⟨(R Z1196 u88 88),(R (R Z4921 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1974 u104 104),Z5757,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2674,Z7317,Z2674,Z2674⟩⟩,⟨⟨(R u103 Z344 103),Z3498,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1396,(R (R Z4997 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2196,(R Z6290 u64 64),Z2196,Z2196⟩,⟨Z2822,(R (R (R Z7642 u24 24) u64 64) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z742,Z3760,Z742,Z742⟩,⟨Z1500,(R (R Z5089 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2319 109),(R Z6624 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,(R Z7800 u104 104),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3102,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1039,Z4798,Z1039,Z1039⟩,⟨Z1832,Z5340,Z1832,Z1832⟩,⟨(R u113 Z2553 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3317,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,(R (R Z4940 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2048,(R (R Z5907 u24 24) u88 88),Z2048,Z2048⟩,⟨Z2734,Z7491,Z2734,Z2734⟩⟩,⟨⟨Z406,Z3582,Z406,Z406⟩,⟨Z1417,(R (R Z5015 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u99 Z2232 99),Z6424,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7669 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3811,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1555 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6692,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3012,Z7840,Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z88,Z3196,Z88,Z88⟩,⟨(R Z1118 u24 24),Z4864,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1864,Z5381,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z7085,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,Z3351,Z289,Z289⟩,⟨Z1344,(R (R Z4960 u12 12) u76 76),Z1344,Z1344⟩,⟨(R Z2133 u97 97),Z6022,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2764,Z7516,Z2764,Z2764⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3620,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1448,(R (R Z5042 u12 12) u76 76),Z1448,Z1448⟩,⟨(R Z2266 u12 12),(R (R Z6472 u24 24) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u113 Z2921 113),(R Z7689 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z929,Z3863,Z929,Z929⟩,⟨(R u93 Z1593 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6800,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3043⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3244,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1147 u88 88),(R (R (R (R Z4904 u12 12) u14 14) u76 76) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,Z5608,Z1936,Z1936⟩,⟨Z2652,(R Z7145 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R Z323 u39 39),Z3417,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1369,(R (R Z4978 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2175,(R Z6140 u104 104),Z2175,Z2175⟩,⟨Z2783,(R (R Z7576 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z556,Z3696,Z556,Z556⟩,⟨(R u93 Z1484 93),(R (R Z5061 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u76 76),Z6528,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2970,Z7730,Z2970,Z2970⟩⟩,⟨⟨Z971,Z3886,Z971,Z971⟩,⟨(R Z1733 u33 33),(R (R Z5181 u14 14) u78 78),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u80 Z2474 80),Z6829,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3090,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R (R Z4756 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5311,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2525 49),(R Z6883 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3305,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1200,(R (R Z4926 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5777,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2678,(R (R Z7333 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z353,Z3506,Z353,Z353⟩,⟨Z1403,(R (R Z5001 u12 12) u76 76),Z1403,Z1403⟩,⟨(R Z2211 u35 35),Z6360,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u103 Z2829 103),(R (R Z7649 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z755 80),Z3764,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6640,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2995,(R Z7806 u104 104),Z2995,Z2995⟩⟩⟩,⟨⟨⟨Z61,(R u45 (R u29 Z3115 29) 45),Z61,Z61⟩,⟨(R u29 Z1044 29),Z4811,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,Z5360,Z1836,Z1836⟩,⟨(R u113 Z2557 113),(R Z7011 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z251,Z3323,Z251,Z251⟩,⟨Z1322,(R (R Z4945 u12 12) u76 76),Z1322,Z1322⟩,⟨(R Z2052 u39 39),Z5974,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2745,Z7499,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z440 65),Z3589,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,(R (R Z5020 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2242,Z6444,Z2242,Z2242⟩,⟨Z2867,(R (R Z7673 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z900,Z3823,Z900,Z900⟩,⟨(R u29 Z1565 29),(R (R Z5135 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3028,(R Z7852 u64 64),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3205,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1127,Z4873,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5397,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z7095 u24 24) u88 88),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z296,Z3357,Z296,Z296⟩,⟨Z1349,(R (R Z4965 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2151,Z6052,Z2151,Z2151⟩,⟨Z2771,Z7529,Z2771,Z2771⟩⟩,⟨⟨Z512,Z3637,Z512,Z512⟩,⟨Z1457,(R (R Z5046 u12 12) u76 76),Z1457,Z1457⟩,⟨Z2270,(R (R Z6480 u24 24) u88 88),Z2270,Z2270⟩,⟨(R u113 Z2934 113),(R Z7705 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z934 u81 81),Z3874,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5158 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6811,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3047⟩⟩,⟨⟨⟨Z154,Z3261,Z154,Z154⟩,⟨Z1164,(R (R (R (R Z4908 u12 12) u14 14) u76 76) u78 78),Z1164,Z1164⟩,⟨Z1945,Z5615,Z1945,Z1945⟩,⟨Z2660,(R (R Z7203 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z329,Z3427,Z329,Z329⟩,⟨Z1378,(R (R Z4982 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2179,(R (R Z6188 u24 24) u88 88),Z2179,Z2179⟩,⟨Z2787,(R Z7596 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z560 u76 76),Z3718,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5070 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6546,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2976,(R Z7742 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z4736 u12 12) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1737 u33 33),(R (R Z5187 u14 14) u78 78),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2490 49),(R Z6838 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3094,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z4766 u14 14) u78 78),Z1025,Z1025⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5326,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2529 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3309,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 Z1281 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5787,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u49 Z2682 49),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,Z3536,Z366,Z366⟩,⟨Z1408,(R (R Z5006 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2219,Z6388,Z2219,Z2219⟩,⟨(R u103 Z2833 103),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z776,Z3773,Z776,Z776⟩,⟨(R u93 Z1528 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2328 109),(R Z6650 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2999,(R (R Z7816 u64 64) u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 (R u93 Z3150 93) 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4846,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1847 99),Z5371,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2576 49),(R Z7021 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z270,Z3327,Z270,Z270⟩,⟨Z1329,(R (R Z4950 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z5990,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2750,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z452 65),Z3596,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1437 u12 12),(R (R Z5026 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2247,(R (R Z6452 u24 24) u88 88),Z2247,Z2247⟩,⟨(R Z2887 u104 104),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z908 u17 17),Z3830,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1569 29),(R (R Z5141 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),(R (R Z6752 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3032⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3209,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z4888,Z1139,Z1139⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5433,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z300,Z3380,Z300,Z300⟩,⟨Z1354,(R (R Z4969 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2159,(R Z6072 u104 104),Z2159,Z2159⟩,⟨Z2775,Z7553,Z2775,Z2775⟩⟩,⟨⟨(R Z533 u12 12),Z3670,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1465 u76 76),(R (R Z5052 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2276,(R (R Z6488 u24 24) u88 88),Z2276,Z2276⟩,⟨Z2953,(R (R Z7711 u64 64) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R Z958 u17 17),Z3878,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5164 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z6819 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3051⟩⟩,⟨⟨⟨Z164,Z3293,Z164,Z164⟩,⟨(R Z1172 u24 24),(R (R (R (R Z4912 u12 12) u14 14) u76 76) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1956,Z5653,Z1956,Z1956⟩,⟨Z2665,(R (R Z7235 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u103 Z333 103),Z3463,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1383,(R (R Z4988 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2183,(R Z6230 u64 64),Z2183,Z2183⟩,⟨(R Z2810 u39 39),(R Z7617 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z564,Z3729,Z564,Z564⟩,⟨(R u93 Z1492 93),(R (R Z5074 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),(R Z6566 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2983,Z7748,Z2983,Z2983⟩⟩,⟨⟨Z989,(R (R Z4740 u12 12) u76 76),Z989,Z989⟩,⟨Z1752,Z5196,Z1752,Z1752⟩,⟨(R u49 Z2496 49),Z6846,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3098,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1035,Z4787,Z1035,Z1035⟩,⟨Z1818,Z5335,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3313,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1293 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,Z5809,Z2044,Z2044⟩,⟨(R u113 Z2719 113),(R Z7382 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3572,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1412,(R (R Z5010 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u99 Z2224 99),(R (R Z6402 u24 24) u88 88),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2843,(R (R (R Z7665 u24 24) u88 88) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z823 80),Z3795,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1535 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2334 45),Z6666,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3005,(R Z7822 u64 64),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3180 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z4858,Z1095,Z1095⟩,⟨(R u99 Z1854 99),Z5376,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2588 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z3333,Z277,Z277⟩,⟨Z1337,(R (R Z4955 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u109 Z2116 109),Z6002,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2755,(R (R Z7508 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R Z483 u12 12),Z3616,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1441,(R (R Z5038 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2254,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2254,Z2254⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7682 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z923,Z3850,Z923,Z923⟩,⟨(R u93 Z1583 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z6793,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3234 u64 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z4899,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1927,Z5542,Z1927,Z1927⟩,⟨Z2647,(R (R Z7115 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z314,Z3388,Z314,Z314⟩,⟨Z1358,(R (R Z4974 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2170,Z6106,Z2170,Z2170⟩,⟨Z2779,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z550,Z3690,Z550,Z550⟩,⟨(R u29 Z1473 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2285,(R Z6504 u104 104),Z2285,Z2285⟩,⟨Z2965,(R Z7717 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z967,Z3882,Z967,Z967⟩,⟨(R u80 Z1651 80),(R (R Z5176 u14 14) u78 78),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6824 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3056⟩⟩,⟨⟨⟨Z173,Z3297,Z173,Z173⟩,⟨Z1191,(R (R (R (R Z4917 u12 12) u14 14) u76 76) u78 78),Z1191,Z1191⟩,⟨Z1969,Z5671,Z1969,Z1969⟩,⟨Z2669,(R (R Z7308 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z340,Z3491,Z340,Z340⟩,⟨Z1390,(R (R Z4992 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2187,(R Z6264 u104 104),Z2187,Z2187⟩,⟨Z2818,(R (R Z7636 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3739,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5084 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R Z6606 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,(R Z7758 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z997,(R (R Z4745 u12 12) u76 76),Z997,Z997⟩,⟨Z1757,Z5223,Z1757,Z1757⟩,⟨(R u113 Z2508 113),(R Z6861 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40121 ok40121)
