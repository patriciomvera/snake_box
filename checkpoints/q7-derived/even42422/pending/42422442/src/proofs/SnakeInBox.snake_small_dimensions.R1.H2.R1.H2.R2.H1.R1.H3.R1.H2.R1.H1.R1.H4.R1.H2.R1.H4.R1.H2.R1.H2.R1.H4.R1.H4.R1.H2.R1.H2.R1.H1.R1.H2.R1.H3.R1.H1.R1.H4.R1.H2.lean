import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s19951 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123155906297886) (lf 90117) (lf 90117)) (node (lf 3288653833) (lf 1130512369127571492) (lf 3288653833) (lf 3288653833)) (node (lf 100344827939107644646129676) (lf 135255903027232) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523849793)) (node (node (lf 10268778629) (lf 1032270) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959783715651750) (lf 1062958374113345606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622509781) (lf 135255769415788) (lf 123709622509781) (lf 123709622509781)) (lf 3424567)) (node (node (lf 99516071190675) (lf 1135039060378615872) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 6493920523659648335884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967038111) (lf 3539327)) (node (node (lf 1269899) (lf 738675560569667598) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 7674584206371291693076) (lf 12819292335) (lf 12819292335)) (lf 8855504637150434525356) (lf 918841537910636588))) (node (node (node (lf 1597579) (lf 98967723868206) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 118758397141030) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197556239) (lf 8781442902787499622436) (lf 61028197556239) (lf 61028197556239)) (lf 3514795)) (node (node (lf 95118293049483) (lf 711652309242986520) (lf 95118293049483) (lf 95118293049483)) (node (lf 1080969475564880044) (lf 16846340312) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 104576584825608356753915930) (lf 3211591)) (node (node (lf 30238650343447) (lf 137997836353544) (lf 30238650343447) (lf 30238650343447)) (node (lf 499755) (lf 7305703363693911605260) (lf 499755) (lf 499755)) (lf 1876131) (lf 12885450816)) (node (node (lf 8117414155484147122316) (lf 135250333253646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 118757322391574) (lf 614467) (lf 614467)) (lf 131407344877742) (lf 1135019269370642508))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511117) (lf 1062946279485440048) (lf 103915728511117) (lf 103915728511117)) (node (lf 16309199059) (lf 1107994370990719012) (lf 16309199059) (lf 16309199059)) (lf 3408153)) (node (node (lf 43433863667727) (lf 864776895597117468) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 1107966881320566792) (lf 101716973740197) (lf 101716973740197)) (lf 1810525) (lf 3424599)) (node (node (lf 118208171532435) (lf 1062934733338279944) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 135249459937294) (lf 1400987) (lf 1400987)) (lf 16577847527) (lf 16912449603)) (node (node (lf 53330676293663) (lf 792718756635082774) (lf 53330676293663) (lf 53330676293663)) (node (lf 1468220762288046086) (lf 8781587010278994346006) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 139104664576213) (lf 100065759117336))) (node (node (node (lf 4764917767) (lf 117660629778496) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810447) (lf 138004548485228) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 134154915463206) (lf 1761367) (lf 1761367)) (lf 3260711)) (node (node (lf 5570207763) (lf 1080976072298299436) (lf 5570207763) (lf 5570207763)) (node (lf 11437260579116744491030) (lf 7305658325498614562824) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832803997) (lf 3285391)) (node (node (lf 84122774184073) (lf 101165472776204) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 1071957875914293262) (lf 12685058205) (lf 12685058205)) (lf 1639378441399517260) (lf 963856087936163868)) (node (node (lf 1026915284114751620) (lf 130849265942555) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118760544960648) (lf 135251070599200) (lf 118760544960648) (lf 118760544960648)) (lf 1024123) (lf 10469621788)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95669054717996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 401445) (lf 1062939682415673380) (lf 401445) (lf 401445)) (node (lf 130305886822541) (lf 7231871364596804927524) (lf 130305886822541) (lf 130305886822541)) (lf 1024097)) (node (node (lf 80396297311661228071944203) (lf 123159664394326) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 1062963871671484496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384921) (lf 135256306483280) (lf 14564384921) (lf 14564384921)) (lf 3473723)) (node (node (lf 99516339658901) (lf 112158642389068) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 936825693675978764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123710025179345) (lf 10940022812)) (node (node (lf 51129505521677) (lf 1130500273023090702) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362477601) (lf 1107976777730670612) (lf 4362477601) (lf 4362477601)) (lf 1957999) (lf 918841538044854318))) (node (node (node (lf 1089541) (lf 11677581358) (lf 1089541) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 1071947981182058534) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750412365) (lf 891813892295540772) (lf 53331750412365) (lf 53331750412365)) (lf 3211529)) (node (node (lf 112711552966797) (lf 864774696573861912) (lf 112711552966797) (lf 112711552966797)) (node (lf 7717969971) (lf 138005085782124) (lf 7717969971) (lf 7717969971)) (lf 2056413) (lf 3244363)) (node (node (lf 47832447049751) (lf 1130494775062216712) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 1108015260101345292) (lf 1564861) (lf 1564861)) (lf 1892515) (lf 1335374)) (node (node (lf 86441664369572614550798350) (lf 792718756500865044) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 7231862349700968775702) (lf 1663171) (lf 1663171)) (lf 132507124990160) (lf 13087260750))) (node (node (node (lf 11074183301) (lf 12080627764) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 134152231018544) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531274456545771588) (lf 1098992669294198820) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3440925)) (node (node (lf 9961593105864873598982) (lf 9297978755151535980574) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 103916265447589) (lf 747672307484590088) (lf 103916265447589) (lf 103916265447589)) (lf 6241820749) (lf 3391835)) (node (node (lf 6715326495144419672198) (lf 134150821576712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575917) (lf 7231862345302922264590) (lf 4362575917) (lf 4362575917)) (lf 16577781927) (lf 1597566)) (node (node (lf 53330676293657) (lf 138005085077526) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035945575395639430) (lf 747687700647411744) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104664330421) (lf 116558433779736))) (node (node (node (lf 11208302727) (lf 12885934144) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 16846323896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110881943) (lf 1062950678941237296) (lf 122610110881943) (lf 122610110881943)) (lf 3457325)) (node (node (lf 12013707411) (lf 1080976072432517166) (lf 12013707411) (lf 12013707411)) (node (lf 1396149973036613654) (lf 1107976776925364232) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1826911) (lf 3449251)) (node (node (lf 119307280507017) (lf 1130517865075179532) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091037) (lf 1108015260235563022) (lf 16980091037) (lf 16980091037)) (lf 132507057873069) (lf 774708756708950046)) (node (node (lf 3691372583) (lf 16846323744) (lf 3691372583) (lf 3691372583)) (node (lf 99740291179273090748661770) (lf 1071953475719790624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056435) (lf 16107405340)))) (node (node (node (node (lf 1335429) (lf 112161729380396) (lf 1335429) (lf 1335429)) (node (lf 3020251147) (lf 1130500274633703462) (lf 3020251147) (lf 3020251147)) (node (lf 8707854109071898132620) (lf 8707610890496253411364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3162371)) (node (node (lf 11476787339) (lf 16107962464) (lf 11476787339) (lf 11476787339)) (node (lf 4362477615) (lf 134154378502224) (lf 4362477615) (lf 4362477615)) (node (lf 15101272217) (lf 135256306712684) (lf 15101272217) (lf 15101272217)) (lf 3408193)) (node (node (lf 117110136348821) (lf 1135030259856408672) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719513) (lf 828752500785184780) (lf 106115288719513) (lf 106115288719513)) (lf 123709958095056) (lf 10603749406)) (node (node (lf 85837127663781805736280084) (lf 1130511268139532302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 869299194305118384) (lf 134152767832084) (lf 869299194305118384) (lf 869299194305118384)) (lf 1648386740300103758) (lf 1135007172595253302))) (node (node (node (lf 1409392645) (lf 16107552814) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 138001058758704) (lf 97318390292645) (lf 97318390292645)) (node (lf 184724396580940) (lf 1071957877390688292) (lf 184724396580940) (lf 184724396580940)) (lf 3244301)) (node (node (lf 918828892453707914) (lf 954846689524039704) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282388627) (lf 135255903395950) (lf 12282388627) (lf 12282388627)) (lf 2056415) (lf 3211601)) (node (node (lf 87421443301523) (lf 138001058430984) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056381) (lf 8781325797102559870990) (lf 2056381) (lf 2056381)) (lf 1990819) (lf 15033720928)) (node (node (lf 999903581552459926) (lf 936833944576983060) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1459208065340948484) (lf 8707601875600417259542) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 132507124760752) (lf 131955757334595))) (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 138001864130628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531274456545656852) (lf 828759099599880230) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3359007)) (node (node (lf 86871016292486) (lf 1134993975838097438) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025317) (lf 6493992579054663139336) (lf 134702591025317) (lf 134702591025317)) (lf 6241755165) (lf 3318163)) (node (node (lf 7896026205551489900678) (lf 698136016963354636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094009373) (lf 1098968478561632270) (lf 4094009373) (lf 4094009373)) (lf 16040960235) (lf 783715955561054232)) (node (node (lf 1368227) (lf 91269867290656) (lf 1368227) (lf 1368227)) (node (lf 14027382921) (lf 891802890870751264) (lf 14027382921) (lf 14027382921)) (lf 1103514964915290292) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 123158993305676) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 138003206406212) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804116164759) (lf 135256306221104) (lf 135804116164759) (lf 135804116164759)) (lf 3506479)) (node (node (lf 46731190509587) (lf 864790092957876276) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091751) (lf 1062950676256882696) (lf 105015777091751) (lf 105015777091751)) (lf 6376054863) (lf 3506557)) (node (node (lf 119309428007061) (lf 1062934733606715404) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 1107967981637517332) (lf 4228309023) (lf 4228309023)) (lf 132507057823949) (lf 819744752982736926)) (node (node (lf 819750800901554310) (lf 747687706351681572) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053954476615417994) (lf 16510287904) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1139548161054703836) (lf 95668115193886)))) (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 891803996086911014) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 7231916400593078714404) (lf 61028331806791) (lf 61028331806791)) (lf 3293443)) (node (node (lf 42334217805837) (lf 1966206) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607919) (lf 129756868862060) (lf 132504104607919) (lf 132504104607919)) (lf 761931) (lf 3227973)) (node (node (lf 7822230218758660702340) (lf 698136016694919176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864792845495992472) (lf 972867688861040652) (lf 864792845495992472) (lf 864792845495992472)) (lf 1892581) (lf 11678277678)) (node (node (lf 846763051944411276) (lf 1062934733740933134) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624272048) (lf 1108015260638216212) (lf 106115624272048) (lf 106115624272048)) (lf 1080995317913796782) (lf 105561572532288))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 936845489918836784) (lf 130303739125901) (lf 130303739125901)) (node (lf 16175079633) (lf 972885282657959972) (lf 16175079633) (lf 16175079633)) (lf 3195157)) (node (node (lf 25840603750411) (lf 83571340066840) (lf 25840603750411) (lf 25840603750411)) (node (lf 11363464594523139899412) (lf 6051171642093026263048) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1728667) (lf 3424597)) (node (node (lf 118208171548823) (lf 1130512367248523272) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 792711602964267022) (lf 2056383) (lf 2056383)) (lf 15906676901) (lf 1966243)) (node (node (lf 35736342749213) (lf 135250333302804) (lf 35736342749213) (lf 35736342749213)) (node (lf 13758931077) (lf 1107982275423109142) (lf 13758931077) (lf 13758931077)) (lf 16443662547) (lf 86871619387416))) (node (node (node (lf 4764803079) (lf 12214845494) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 138002669437008) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406084) (lf 1098975077242109990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490079)) (node (node (lf 783713206178758790) (lf 7527136367765052981292) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 972867688592605192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16980386013) (lf 3309923)) (node (node (lf 18143619768329) (lf 747682759690207244) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559213) (lf 972874286065123342) (lf 12953559213) (lf 12953559213)) (lf 16040943787) (lf 819744752848519196)) (node (node (lf 99517413499013) (lf 108862053597216) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564237449) (lf 134151424737312) (lf 14564237449) (lf 14564237449)) (lf 135805928259766) (lf 95667980976156))) (node (node (node (lf 7305658333200028598407) (lf 14362001486) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 138005085454404) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571222) (lf 118761215950928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473717)) (node (node (lf 46731190509573) (lf 954868682575216704) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802102669479) (lf 8781289767206029213708) (lf 135802102669479) (lf 135802102669479)) (lf 6375989279) (lf 3408255)) (node (node (lf 221195) (lf 135249326465036) (lf 221195) (lf 221195)) (node (lf 8523341855) (lf 135249862590484) (lf 8523341855) (lf 8523341855)) (lf 132507057627309) (lf 783720904101576748)) (node (node (lf 8486322024707295297670) (lf 882795697320525860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 135253218344992) (lf 44535388872717) (lf 44535388872717)) (lf 9335178535360133824700) (lf 112160789856286))))) (node (node (node (node (node (lf 155653) (lf 16107421726) (lf 155653) (lf 155653)) (node (lf 401447) (lf 936838892849070116) (lf 401447) (lf 401447)) (node (lf 112713566560397) (lf 16510779424) (lf 112713566560397) (lf 112713566560397)) (lf 1040481)) (node (node (lf 83572078723204) (lf 123159530176596) (lf 83572078723204) (lf 83572078723204)) (node (lf 8781442908838841073806) (lf 1071965573368102982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384981) (lf 1108015263859441732) (lf 14564384981) (lf 14564384981)) (lf 3506487)) (node (node (lf 99516339626131) (lf 131954281267264) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 1098959682334261260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3342721)) (node (node (lf 1286173) (lf 747682759824424974) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 972867689397911572) (lf 12819292319) (lf 12819292319)) (lf 9298240007368015970476) (lf 94568939372588))) (node (node (node (lf 1335443) (lf 100067235512366) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 138003206160422) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 1098975077107892260) (lf 61028197523471) (lf 61028197523471)) (lf 3547567)) (node (node (lf 112711552835723) (lf 711652312464211992) (lf 112711552835723) (lf 112711552835723)) (node (lf 131954281685166) (lf 1071986464089030764) (lf 131954281685166) (lf 131954281685166)) (lf 1827037) (lf 3227975)) (node (node (lf 47830836387863) (lf 738675560167014408) (lf 47830836387863) (lf 47830836387863)) (node (lf 516147) (lf 1098975075497279500) (lf 516147) (lf 516147)) (lf 1925351) (lf 13087801408)) (node (node (lf 1302559) (lf 698140415546802196) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 135249996808214) (lf 680003) (lf 680003)) (lf 132507192107217) (lf 112163273293900))) (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 1130533260654116912) (lf 130304007577741) (lf 130304007577741)) (node (lf 16309215443) (lf 972891879727824932) (lf 16309215443) (lf 16309215443)) (lf 3424537)) (node (node (lf 9961448981879698046982) (lf 918820091125661724) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740181) (lf 828744803935240200) (lf 101716973740181) (lf 101716973740181)) (lf 6510321749) (lf 3490135)) (node (node (lf 100615985488007) (lf 1130533257969762312) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 6125057700878335901710) (lf 2056363) (lf 2056363)) (lf 16040911047) (lf 16913031292)) (node (node (lf 35736342732825) (lf 101165472858134) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503909063) (lf 1107999867609415702) (lf 15503909063) (lf 15503909063)) (lf 139104664576181) (lf 105563317338136))) (node (node (node (lf 4765048839) (lf 123158187999296) (lf 4765048839) (lf 4765048839)) (node (lf 34637770711055) (lf 130854232637467) (lf 34637770711055) (lf 34637770711055)) (node (lf 12617996332616565440534) (lf 1108015261846175782) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3309863)) (node (node (lf 3422740499) (lf 954857687458938924) (lf 3422740499) (lf 3422740499)) (node (lf 1396149973036711974) (lf 7674593206973476683784) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 16980353229) (lf 3482023)) (node (node (lf 101715094462613) (lf 138001058463756) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091061) (lf 135252279410702) (lf 16980091061) (lf 16980091061)) (lf 1639370194860736556) (lf 963877533110681628)) (node (node (lf 1026919682161262724) (lf 130852286480416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118761216065672) (lf 101166881308704) (lf 118761216065672) (lf 118761216065672)) (lf 1040507) (lf 116558702215196)))) (node (node (node (node (lf 1106053) (lf 98967589650476) (lf 1106053) (lf 1106053)) (node (lf 303113) (lf 1071946881670430756) (lf 303113) (lf 303113)) (node (lf 8707854109071898132676) (lf 7305658340891777351716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1024065)) (node (node (lf 9597722763) (lf 16107880534) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 1130533262801600592) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 135255769677932) (lf 15101272277) (lf 15101272277)) (lf 3506491)) (node (node (lf 117108525703317) (lf 1080987069562224716) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 135249325719564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1013431976714764496) (lf 10469531676)) (node (node (lf 33537050976269) (lf 101165472792590) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779502624) (lf 828759098391920660) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 69826438324303) (lf 1135014320159031342))) (node (node (node (lf 872488965) (lf 116559910174766) (lf 872488965) (lf 872488965)) (node (lf 90673421184014633310388236) (lf 1130534359494672422) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1513262256791076940) (lf 936849888569327652) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 3326217)) (node (node (lf 774704907278172292) (lf 7896071238244798824472) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 135255769178220) (lf 12282405043) (lf 12282405043)) (lf 1810587) (lf 3457357)) (node (node (lf 84022336846697872777953286) (lf 792718755695558664) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548467) (lf 6051198666989325418510) (lf 1548467) (lf 1548467)) (lf 1990891) (lf 1597518)) (node (node (lf 86441664369572064459407374) (lf 138001058529300) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 7305649325995941199894) (lf 1728707) (lf 1728707)) (lf 132507124990128) (lf 963886874261880899))) (node (node (node (lf 13221666949) (lf 112162400469046) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 138005085290544) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544200348022960848916) (lf 1107999868548939812) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3473693)) (node (node (lf 96217938911371) (lf 819742002056183838) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 101164196823048) (lf 103916265447573) (lf 103916265447573)) (lf 8389369941) (lf 3440987)) (node (node (lf 7895918115861830975622) (lf 138005084962824) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 7674584203072756809742) (lf 4362575901) (lf 4362575901)) (lf 15503777959) (lf 878287699444989976)) (node (node (lf 10625756967207516209176) (lf 135250333319190) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 14564253893) (lf 792723697592205344) (lf 14564253893) (lf 14564253893)) (lf 1135041812513980628) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 13690847308) (lf 13355786375) (lf 13355786375)) (node (lf 97318524510375) (lf 16846340280) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804250415303) (lf 135252279689264) (lf 135804250415303) (lf 135804250415303)) (lf 3506477)) (node (node (lf 12013723795) (lf 131953072914478) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 828759097586614280) (lf 101717107957927) (lf 101717107957927)) (lf 6510338135) (lf 3187075)) (node (node (lf 119309428007063) (lf 118756651261964) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 135256305942542) (lf 1564735) (lf 1564735)) (lf 139104127639725) (lf 878296495940796446)) (node (node (lf 10846928735012479320070) (lf 16510050336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772262603) (lf 135251741769760) (lf 15772262603) (lf 15772262603)) (lf 2056427) (lf 138548935098396)))) (node (node (node (node (lf 1597573) (lf 11543363628) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 101166211096614) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1098969579549671460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3195139)) (node (node (lf 7453250302387237781643) (lf 138553498501216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477613) (lf 138005085552720) (lf 4362477613) (lf 4362477613)) (lf 1008925627905638552) (lf 3547567)) (node (node (lf 6641530511650192507012) (lf 138554572259452) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 7231862344203410636812) (lf 106115288703129) (lf 106115288703129)) (lf 123709958062288) (lf 13087522846)) (node (node (lf 85837127663781805736280076) (lf 891797947900542990) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 869299194305118384) (lf 1098987170662236180) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507192090799) (lf 100066497904694))) (node (node (node (lf 2483134469) (lf 138550143057966) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 882802294390292528) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 134152767963172) (lf 15101206733) (lf 15101206733)) (lf 3162383)) (node (node (lf 7527046286980775231620) (lf 963853888912998424) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 138005220016238) (lf 16308953267) (lf 16308953267)) (lf 1826971) (lf 3244369)) (node (node (lf 118207768879251) (lf 882790748243132424) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 1107967981234864142) (lf 1564851) (lf 1564851)) (lf 8929278100447367282850) (lf 15033172035)) (node (node (lf 999903581552459918) (lf 118757658886164) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1459212463387459588) (lf 1098968479098503190) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 132506990543024) (lf 1135024762163740739))) (node (node (node (lf 1006706695) (lf 123157516910646) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 108864000450630) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771141) (lf 7231916401692590342182) (lf 134704738771141) (lf 134704738771141)) (lf 3408159)) (node (node (lf 95667109314694) (lf 963857190132301854) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 828752500516749320) (lf 134702591025301) (lf 134702591025301)) (lf 8389369885) (lf 3375457)) (node (node (lf 1253401) (lf 1130481581190922252) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 1107975677816373262) (lf 8389107757) (lf 8389107757)) (lf 15906726091) (lf 819744752580083736)) (node (node (lf 1400995) (lf 96767425511456) (lf 1400995) (lf 1400995)) (node (lf 14564253833) (lf 936838887815544864) (lf 14564253833) (lf 14564253833)) (lf 1135041811574325428) (lf 10201579544))) (node (node (node (lf 11208417415) (lf 16107798604) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221927) (lf 1062957274601717828) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804116066455) (lf 936857586492899398) (lf 135804116066455) (lf 135804116066455)) (lf 3375413)) (node (node (lf 29139004497941) (lf 7822284278442500816950) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091735) (lf 134152767733768) (lf 105015777091735) (lf 105015777091735)) (lf 8523604055) (lf 3539325)) (node (node (lf 119309428007049) (lf 1130533258238197772) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341879) (lf 738671705165398036) (lf 8523341879) (lf 8523341879)) (lf 132507057823917) (lf 878307491057238046)) (node (node (lf 1035927981531652258) (lf 1130494776941264932) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 135253084110880) (lf 1679437) (lf 1679437)) (lf 1139548161054703804) (lf 98966650126366)))) (node (node (node (node (lf 1597575) (lf 16107536428) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 1130512369261789222) (lf 15772016811) (lf 15772016811)) (node (lf 44535523106831) (lf 7305703376888051138596) (lf 44535523106831) (lf 44535523106831)) (lf 3326211)) (node (node (lf 9887652997285959254020) (lf 16912466044) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132504104607917) (lf 138004682965102) (lf 132504104607917) (lf 132504104607917)) (lf 778323) (lf 3293509)) (node (node (lf 7822230220957885309060) (lf 698139315229851656) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717040857240) (lf 1098968478427414540) (lf 101717040857240) (lf 101717040857240)) (lf 1925349) (lf 12080930868)) (node (node (lf 990878240020267148) (lf 1071941932995690510) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115490054320) (lf 135256305991700) (lf 106115490054320) (lf 106115490054320)) (lf 1080995317913796782) (lf 107215269642304))) (node (node (node (lf 9463472261) (lf 112162266251316) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 1130517867491098672) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 7674737337554715590692) (lf 5839167571) (lf 5839167571)) (lf 3162391)) (node (node (lf 43432789794827) (lf 1134990677437808664) (lf 43432789794827) (lf 43432789794827)) (node (lf 1387141674136125476) (lf 6124958618387998687240) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 2056395) (lf 3539285)) (node (node (lf 100615582834823) (lf 936833943771676680) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 891790796242812942) (lf 1466539) (lf 1466539)) (lf 16443547845) (lf 1966147)) (node (node (lf 53328528793629) (lf 85222217744406) (lf 53328528793629) (lf 53328528793629)) (node (lf 8412670172895966150788) (lf 118759605059606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443662515) (lf 94568200896536))) (node (node (node (lf 1543626759) (lf 112163071557696) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060967) (lf 14497022107) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117540287063797563540) (lf 1107982276496850982) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3522847)) (node (node (lf 1204243) (lf 7822284272944942678060) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 1098968478158979080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101304989) (lf 3244397)) (node (node (lf 18143619751945) (lf 1130494775330652172) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 8781442890692871716878) (lf 12953559197) (lf 12953559197)) (lf 9224444023324234301610) (lf 878307490923020316)) (node (node (lf 125906229502117) (lf 114359611818016) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335753) (lf 135250936365088) (lf 14564335753) (lf 14564335753)) (lf 135805928128694) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 15033172046) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 138005219672132) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076770979996205891734) (lf 1071971072872398928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522869)) (node (node (lf 46732801187861) (lf 963875881829974080) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 1107963583054069772) (lf 135802102669463) (lf 135802102669463)) (lf 8523603999) (lf 3441023)) (node (node (lf 1286299) (lf 138005219213324) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 6125057704176870785044) (lf 12953575607) (lf 12953575607)) (lf 139104127590573) (lf 878297596391964716)) (node (node (lf 3288653861) (lf 891802890870751259) (lf 3288653861) (lf 3288653861)) (node (lf 59928820162573) (lf 1071971067906097184) (lf 59928820162573) (lf 59928820162573)) (lf 14093884496544365527102) (lf 10603839518))))) (node (node (node (node (node (lf 90119) (lf 138549069316126) (lf 90119) (lf 90119)) (node (lf 319497) (lf 1130517866685792292) (lf 319497) (lf 319497)) (node (lf 130305886871693) (lf 6494001601647080685604) (lf 130305886871693) (lf 130305886871693)) (lf 1040449)) (node (node (lf 1138699) (lf 16107864148) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 138005085470790) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101272279) (lf 1108015263993659462) (lf 15101272279) (lf 15101272279)) (lf 3391803)) (node (node (lf 117108525670547) (lf 1135012667670364224) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 6051207673089068548108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510223393) (lf 10201096216)) (node (node (lf 18143888187405) (lf 1130494775464869902) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819226783) (lf 1098968478964285460) (lf 12819226783) (lf 12819226783)) (lf 9298226494919463764140) (lf 107213927071788))) (node (node (node (lf 1597587) (lf 105564793733166) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 1062940781927301158) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 1107982276362633252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3383707)) (node (node (lf 95118293049477) (lf 7527046284777389129752) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685164) (lf 1130534364192292972) (lf 131954281685164) (lf 131954281685164)) (lf 1810643) (lf 3260743)) (node (node (lf 30238247673863) (lf 1130493675550572552) (lf 30238247673863) (lf 30238247673863)) (node (lf 417835) (lf 1062950676525318156) (lf 417835) (lf 417835)) (lf 1990887) (lf 13691543628)) (node (node (lf 18144022421519) (lf 738675560972320788) (lf 18144022421519) (lf 18144022421519)) (node (lf 1614019) (lf 6125057705276382412822) (lf 1614019) (lf 1614019)) (lf 132507192107185) (lf 117653516173379))) (node (node (node (lf 11074117765) (lf 16107601972) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1071953478740197424) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 8707800041680603316260) (lf 14430134419) (lf 14430134419)) (lf 3375389)) (node (node (lf 9961593097067773902854) (lf 7527046288075924013086) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134702591025331) (lf 1107967980832210952) (lf 134702591025331) (lf 134702591025331)) (lf 6510321741) (lf 3539287)) (node (node (lf 118208171532423) (lf 1071941932593037320) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056347) (lf 6493992582353198022670) (lf 2056347) (lf 2056347)) (lf 16040911015) (lf 1335422)) (node (node (lf 53328528777241) (lf 138001058545686) (lf 53328528777241) (lf 53328528777241)) (node (lf 14430036103) (lf 135254426959894) (lf 14430036103) (lf 14430036103)) (lf 139104664461525) (lf 112160387203096))) (node (node (node (lf 9597689991) (lf 16107700288) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 130854233006190) (lf 61026049777679) (lf 61026049777679)) (node (lf 1540282755446358038) (lf 135256306139174) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3326247)) (node (node (lf 5570224147) (lf 1135001672554086444) (lf 5570224147) (lf 5570224147)) (node (lf 1396149973036711958) (lf 972868788104249352) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 14832738461) (lf 3506547)) (node (node (lf 119307280507029) (lf 1130511268005314572) (lf 119307280507029) (lf 119307280507029)) (node (lf 12684992669) (lf 1107999867072544782) (lf 12684992669) (lf 12684992669)) (lf 139104396091627) (lf 131951864864796)) (node (node (lf 8412526040113556504708) (lf 138004682096672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118761216049288) (lf 936845484885409824) (lf 118761216049288) (lf 118761216049288)) (lf 1007731) (lf 117658213859356)))) (node (node (node (node (lf 1138821) (lf 100067101294636) (lf 1138821) (lf 1138821)) (node (lf 401417) (lf 135250937339940) (lf 401417) (lf 401417)) (node (lf 8117504253868195217548) (lf 7674593222366639472676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 794689)) (node (node (lf 11476770955) (lf 138552827412566) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 1071971070926241872) (lf 3288719405) (lf 3288719405)) (node (lf 123709622493337) (lf 16510779608) (lf 123709622493337) (lf 123709622493337)) (lf 3522875)) (node (node (lf 99516339626117) (lf 131955086573644) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 6125057699778824273932) (lf 106115288719541) (lf 106115288719541)) (lf 1013431976714764496) (lf 13087506460)) (node (node (lf 51129237020685) (lf 138001058480142) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691389105) (lf 1098975076034150420) (lf 106115691389105) (lf 106115691389105)) (lf 69826438324271) (lf 954863187500105782))) (node (node (node (lf 1409359877) (lf 117659421818926) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 138005085208614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 184723389923404) (lf 118759605174308) (lf 184723389923404) (lf 184723389923404)) (lf 3457291)) (node (node (lf 918820095354028164) (lf 9298023787849274884120) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12148170899) (lf 138005219999852) (lf 12148170899) (lf 12148170899)) (lf 1827027) (lf 3457359)) (node (node (lf 84023517438318590189256710) (lf 1130500272620437512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548459) (lf 1098959682468478990) (lf 1548459) (lf 1548459)) (lf 1925315) (lf 14227767363)) (node (node (lf 855771350710796430) (lf 882790749048438804) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 7674584207470803320854) (lf 1613893) (lf 1613893)) (lf 1085498367919390896) (lf 1135023662652096579))) (node (node (node (lf 13221798021) (lf 12214452278) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 135251742646320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531274456545771540) (lf 1071975469576732708) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3490077)) (node (node (lf 96217938911367) (lf 864777995108745246) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859493557) (lf 1062924286098145288) (lf 134702859493557) (lf 134702859493557)) (lf 6241820701) (lf 3490139)) (node (node (lf 7896026205551489900690) (lf 135250333204488) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 972867688995258382) (lf 4094074925) (lf 4094074925)) (lf 1108016365720617126) (lf 878288798956634136)) (node (node (lf 319523) (lf 135249997553686) (lf 319523) (lf 319523)) (node (lf 13356277897) (lf 101166075904032) (lf 13356277897) (lf 13356277897)) (lf 1135041812513980596) (lf 123155503644696))) (node (node (node (lf 10134610055) (lf 116561923440716) (lf 10134610055) (lf 10134610055)) (node (lf 97318524510351) (lf 1130512371275055172) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441649815) (lf 1071975470382039088) (lf 119311441649815) (lf 119311441649815)) (lf 3359023)) (node (node (lf 7748434236364146507923) (lf 954858786970566702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1098975075228844040) (lf 101717107957911) (lf 101717107957911)) (lf 8523620447) (lf 3219847)) (node (node (lf 101715094446217) (lf 118756652048396) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592287) (lf 6051207677487115059220) (lf 4362592287) (lf 4362592287)) (lf 130307900154029) (lf 783715955963707422)) (node (node (lf 100617059360903) (lf 16846340128) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 14497021984) (lf 13758980235) (lf 13758980235)) (lf 2072701) (lf 10470015004)))) (node (node (node (node (lf 1138823) (lf 116559775957036) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 138001058676774) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 1107976778804412452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3219847)) (node (node (lf 1155085) (lf 15033417824) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 135253890130000) (lf 106114751783085) (lf 106114751783085)) (lf 778333) (lf 3178821)) (node (node (lf 7822122132367603810436) (lf 698134917183275016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864792845495992472) (lf 7305649320498383061004) (lf 864792845495992472) (lf 864792845495992472)) (lf 123709823844560) (lf 11544059948)) (node (node (lf 85837127663780156267462668) (lf 936833944174329870) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115624304824) (lf 1098992668220456980) (lf 106115624304824) (lf 106115624304824)) (lf 132507192058031) (lf 963875879145463872))) (node (node (node (lf 4630618117) (lf 11677974574) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 1130511270421233712) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948557) (lf 7305793448880598712356) (lf 16174948557) (lf 16174948557)) (lf 3211535)) (node (node (lf 918828892453707908) (lf 131951596519448) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8929043885775664726162) (lf 16510779419) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1728715) (lf 3375445)) (node (node (lf 87421443301511) (lf 1130511267736879112) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 738668406630514702) (lf 1564843) (lf 1564843)) (lf 16443613413) (lf 15033983072)) (node (node (lf 8191210140077751713934) (lf 1062934734143586324) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295867589) (lf 1107975678353244182) (lf 14295867589) (lf 14295867589)) (lf 1666398940054569010) (lf 117656200593475))) (node (node (node (lf 1543577607) (lf 16107618358) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 138001998348358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134704738771093) (lf 7674638259462424887334) (lf 134704738771093) (lf 134704738771093)) (lf 3440927)) (node (node (lf 95668115988618) (lf 1134993975972691998) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322458773) (lf 7305649318299359805448) (lf 134702322458773) (lf 134702322458773)) (lf 15101305045) (lf 3408225)) (node (node (lf 18143619768341) (lf 85221546655756) (lf 18143619768341) (lf 18143619768341)) (node (lf 8389107741) (lf 6494001589552452780046) (lf 8389107741) (lf 8389107741)) (lf 15906726059) (lf 878307490654584856)) (node (node (lf 1466531) (lf 12349300768) (lf 1466531) (lf 1466531)) (node (lf 14564335813) (lf 118758261948448) (lf 14564335813) (lf 14564335813)) (lf 135805189939383) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 138552156323916) (lf 13355901063) (lf 13355901063)) (node (lf 131404458762415) (lf 1130533261996294212) (lf 131404458762415) (lf 131404458762415)) (node (lf 9076798002144061571270) (lf 1071965575314260038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391797)) (node (node (lf 46731190542357) (lf 1008906380545622070) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505339063) (lf 1108015259832909832) (lf 135802505339063) (lf 135802505339063)) (lf 6376054815) (lf 3359103)) (node (node (lf 237595) (lf 1071941932861472780) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 101165002129428) (lf 4228243487) (lf 4228243487)) (lf 139104396091597) (lf 918841536971112478)) (node (node (lf 1035923583015338118) (lf 792723704772952100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 936857579513495584) (lf 44535388921925) (lf 44535388921925)) (lf 1139548161054572732) (lf 100066161770526)))) (node (node (node (node (lf 1204363) (lf 138550008840236) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 936839992360697894) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232238784527) (lf 7674638258362913259556) (lf 52232238784527) (lf 52232238784527)) (lf 3449251)) (node (node (lf 9887797112474035109892) (lf 702645109988229144) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105564995961004) (lf 16376332443) (lf 105564995961004) (lf 105564995961004)) (lf 778315) (lf 3342661)) (node (node (lf 1237015) (lf 698140414741495816) (lf 1237015) (lf 1237015)) (node (lf 105565532897432) (lf 828753600296828940) (lf 105565532897432) (lf 105565532897432)) (lf 1990885) (lf 12215148598)) (node (node (lf 990895282651873428) (lf 1130534357884059662) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 738672804677025814) (lf 565315) (lf 565315)) (lf 131957436268718) (lf 112163272900684))) (node (node (node (lf 10000343173) (lf 12080234548) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 118759068229680) (lf 97318390243469) (lf 97318390243469)) (node (lf 7718215763) (lf 972886382169604132) (lf 7718215763) (lf 7718215763)) (lf 3277079)) (node (node (lf 43433863536651) (lf 711654508266242076) (lf 43433863536651) (lf 43433863536651)) (node (lf 1387141674136125460) (lf 6493893499862860808200) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 1663131) (lf 3359063)) (node (node (lf 118207768879239) (lf 1130517864806744072) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 936826793187606542) (lf 1466523) (lf 1466523)) (lf 16443547813) (lf 1966275)) (node (node (lf 35736342749209) (lf 738675561106538518) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 135252279476246) (lf 1630279) (lf 1630279)) (lf 16577880275) (lf 95667712540696))) (node (node (node (lf 2617368583) (lf 12885540928) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 16846094520) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834406036) (lf 118759605190694) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326241)) (node (node (lf 1543675923) (lf 864785694911365164) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 6494001586253917896712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832804045) (lf 3309933)) (node (node (lf 1261025489527685140) (lf 792718755963994124) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16980123837) (lf 891813890819145742) (lf 16980123837) (lf 16980123837)) (lf 1941613) (lf 918820090991370268)) (node (node (lf 810742502000967812) (lf 14496784416) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118761216065732) (lf 101166210138144) (lf 118761216065732) (lf 118761216065732)) (lf 1112522164304265398) (lf 105563585773596))) (node (node (node (lf 1188963496369373188) (lf 1966158) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384938639) (lf 1130517868967493702) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 135253890367568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359031)) (node (node (lf 83417800140907063963435012) (lf 9298167925027583557696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968418967) (lf 6051198665889813790732) (lf 135801968418967) (lf 135801968418967)) (lf 15101321431) (lf 3473791)) (node (node (lf 1302683) (lf 698139315632504846) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 7231862348601457147924) (lf 12953575599) (lf 12953575599)) (lf 139104127393965) (lf 819749701120606252)) (node (node (lf 2617548809) (lf 891802896575283236) (lf 2617548809) (lf 2617548809)) (node (lf 59928551661581) (lf 135253889515552) (lf 59928551661581) (lf 59928551661581)) (lf 1040509) (lf 116558836432926))))) (node (node (node (node (node (lf 155659) (lf 10604232734) (lf 155659) (lf 155659)) (node (lf 3288637449) (lf 118758262923300) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323533) (lf 828753601907441700) (lf 130306155323533) (lf 130306155323533)) (lf 8523620417)) (node (node (lf 1006739467) (lf 14228111444) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 138005219688518) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709622509721) (lf 1108015264664748112) (lf 123709622509721) (lf 123709622509721)) (lf 3440955)) (node (node (lf 86321931657349) (lf 131955086180428) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 738667307118886924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12986944728738600452128) (lf 13087473688)) (node (node (lf 33537319477261) (lf 792718756098211854) (lf 33537319477261) (lf 33537319477261)) (node (lf 1581121) (lf 1098969578475929620) (lf 1581121) (lf 1581121)) (lf 9298240007367613317292) (lf 819750800632234030))) (node (node (node (lf 7158066364012550996100) (lf 112161863598126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1130533259983028262) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 882806693040783396) (lf 1712209) (lf 1712209)) (lf 3178761)) (node (node (lf 112711552835717) (lf 810731501045317656) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 134156257550444) (lf 3691421747) (lf 3691421747)) (lf 1810635) (lf 3342663)) (node (node (lf 47832447000599) (lf 747682759421771784) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558540946620442) (lf 135252279394316) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1892547) (lf 13691805772)) (node (node (lf 86441664369572614550798358) (lf 747682760227078164) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 828752501456273430) (lf 1630403) (lf 1630403)) (lf 132507057660081) (lf 138551552344142))) (node (node (node (lf 13221601413) (lf 138550545711156) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 1130534360165761072) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 8781587017975575740452) (lf 1744981) (lf 1744981)) (lf 3391773)) (node (node (lf 9961593105863866925062) (lf 1080963976730689566) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702322573461) (lf 738665108095631368) (lf 134702322573461) (lf 134702322573461)) (lf 6510321693) (lf 3359067)) (node (node (lf 118209782210711) (lf 1130534357481406472) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 828752500919402510) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16577781959) (lf 1032259)) (node (node (lf 53330676293661) (lf 1062934734277804054) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503777927) (lf 1108015260772433942) (lf 15503777927) (lf 15503777927)) (lf 139104664461493) (lf 10201186328))) (node (node (node (lf 10134560903) (lf 138551351017536) (lf 10134560903) (lf 10134560903)) (node (lf 91276186993368266130636814) (lf 138004682702958) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311441748119) (lf 118759605272624) (lf 119311441748119) (lf 119311441748119)) (lf 3440941)) (node (node (lf 10134659219) (lf 7822284274044454305838) (lf 10134659219) (lf 10134659219)) (node (lf 1396146124410372118) (lf 1098969577670623240) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 16980353181) (lf 3252619)) (node (node (lf 101715094462601) (lf 936833944040112140) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091053) (lf 1071975468100337678) (lf 16980091053) (lf 16980091053)) (lf 132507057873101) (lf 85770363232284)) (node (node (lf 1368103) (lf 16375832608) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1062946276330831904) (lf 5302231115) (lf 5302231115)) (lf 2072827) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 792724804284579878) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 972868789983297572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1729451534465105984)) (node (node (lf 13624254603) (lf 14362329174) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 1130534362313244752) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368537) (lf 1108016366055440492) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 117108525670533) (lf 138554572243022) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107974297) (lf 6493992581253686394892) (lf 101717107974297) (lf 101717107974297)) (lf 123709958095064) (lf 10940039198)) (node (node (lf 85837127537679366701088780) (lf 882790748645785614) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115557171377) (lf 118759605043220) (lf 106115557171377) (lf 106115557171377)) (lf 69826438094895) (lf 1008906383028650038))) (node (node (node (lf 4630585349) (lf 123156980039726) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 101166882185264) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 184724396580942) (lf 1062950678135930916) (lf 184724396580942) (lf 184724396580942)) (lf 3195149)) (node (node (lf 918828891447050372) (lf 864774699795087384) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 138005085798510) (lf 16308936883) (lf 16308936883)) (lf 1827019) (lf 3178833)) (node (node (lf 84023517546404981246148614) (lf 101165472743432) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548443) (lf 7674521152677973508110) (lf 1548443) (lf 1548443)) (lf 1990851) (lf 15033172003)) (node (node (lf 999886538786652302) (lf 891797948303196180) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412128261) (lf 972867689532129302) (lf 46734412128261) (lf 46734412128261)) (lf 1085498367919390896) (lf 116556688949315))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 138005219508272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531270608053633044) (lf 1108015261711958052) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522845)) (node (node (lf 783713206178758790) (lf 864777998329970718) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 135249057284104) (lf 101716973625493) (lf 101716973625493)) (lf 8389369933) (lf 3539291)) (node (node (lf 7896026202252887867526) (lf 138005219180552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 8707601871202370748430) (lf 4094074909) (lf 4094074909)) (lf 7449976939) (lf 774708756306296856)) (node (node (lf 1351843) (lf 90170355646496) (lf 1351843) (lf 1351843)) (node (lf 14564335815) (lf 882795691481792544) (lf 14564335815) (lf 14564335815)) (lf 1135041812513849524) (lf 16107372568))) (node (node (node (lf 11208351879) (lf 117661435084876) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155303) (lf 1130517868833275972) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804250415255) (lf 1108015262517264432) (lf 135804250415255) (lf 135804250415255)) (lf 3457327)) (node (node (lf 1220629) (lf 1008901982499110958) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 118759604944904) (lf 135802102669491) (lf 135802102669491)) (lf 6510338079) (lf 3416479)) (node (node (lf 119307280490633) (lf 138003205947404) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 828744804740546580) (lf 4228309039) (lf 4228309039)) (lf 139104396091621) (lf 810737553727979550)) (node (node (lf 127005875364007) (lf 747687708499165220) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 129754720993312) (lf 15772246155) (lf 15772246155)) (lf 14020088513050138345532) (lf 94568603549726)))) (node (node (node (node (lf 1204359) (lf 117659287601196) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 1130511269750145062) (lf 15772000427) (lf 15772000427)) (node (lf 44535523139599) (lf 828759099465662500) (lf 44535523139599) (lf 44535523139599)) (lf 3227907)) (node (node (lf 42333143932939) (lf 16913399932) (lf 42333143932939) (lf 42333143932939)) (node (lf 132503030849709) (lf 138005219770448) (lf 132503030849709) (lf 132503030849709)) (lf 761939) (lf 3195205)) (node (node (lf 7822230220957885309074) (lf 1130480481410842632) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105565532897460) (lf 7674584201973245181964) (lf 105565532897460) (lf 105565532897460)) (lf 1594336947366019106) (lf 13087637548)) (node (node (lf 103914386137229) (lf 118757658837006) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304816) (lf 134154915315732) (lf 106115624304816) (lf 106115624304816)) (lf 131957436268774) (lf 1008913531800387648))) (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 891809493645049904) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 7674728330355460833316) (lf 132506252353741) (lf 132506252353741)) (lf 3244303)) (node (node (lf 1171471) (lf 1134990677303214104) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 16846340340) (lf 1482805) (lf 1482805)) (lf 2056403) (lf 3391829)) (node (node (lf 100615985504407) (lf 891797947497889800) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 747675606019473422) (lf 1564827) (lf 1564827)) (lf 15906676933) (lf 1966115)) (node (node (lf 18144022470681) (lf 1071941933398343700) (lf 18144022470681) (lf 18144022470681)) (node (lf 15369609413) (lf 1107976777864888342) (lf 15369609413) (lf 15369609413)) (lf 16577896691) (lf 85772107743256))) (node (node (node (lf 2617319431) (lf 138550679928886) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 114361558589520) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 972874287675736102) (lf 134704470204565) (lf 134704470204565)) (lf 3473695)) (node (node (lf 95668115988614) (lf 810742499382820908) (lf 95668115988614) (lf 95668115988614)) (node (lf 6936804533563976614036) (lf 7674584199774221926408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101305037) (lf 3514795)) (node (node (lf 13745439023113) (lf 738675560435449868) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 972868788506902542) (lf 12953559221) (lf 12953559221)) (lf 16040943819) (lf 878288799225069596)) (node (node (lf 3557138469) (lf 107762541953056) (lf 3557138469) (lf 3557138469)) (node (lf 14027366537) (lf 1062939679260966944) (lf 14027366537) (lf 14027366537)) (lf 135805928259798) (lf 94568469331996))) (node (node (node (lf 13356032135) (lf 13691240524) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 1130534361507938372) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191327264458147414166) (lf 135253219278918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424565)) (node (node (lf 46732801155093) (lf 954868679756595264) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 6051171644292049518604) (lf 101717107859607) (lf 101717107859607)) (lf 8523604047) (lf 3383707)) (node (node (lf 253979) (lf 135250333237260) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 134150350962708) (lf 8523341871) (lf 8523341871)) (lf 139104396091565) (lf 1008913529518686238)) (node (node (lf 1035927981061849222) (lf 101166076878884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 1071965570347876384) (lf 59928820162629) (lf 59928820162629)) (lf 1139548160517701820) (lf 105563719991326)))) (node (node (node (node (lf 1335435) (lf 11543756844) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1130517866820010022) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 972874287541518372) (lf 61028331806735) (lf 61028331806735)) (lf 3482023)) (node (node (lf 9887797121270128132100) (lf 702645113209454616) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131953275027628) (lf 16846323928) (lf 131953275027628) (lf 131953275027628)) (lf 680011) (lf 3162439)) (node (node (lf 30238247673875) (lf 85221278220296) (lf 30238247673875) (lf 30238247673875)) (node (lf 105565532881048) (lf 828759097855049740) (lf 105565532881048) (lf 105565532881048)) (lf 1876163) (lf 12886237248)) (node (node (lf 990895282651873420) (lf 138005085011982) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 101165136347158) (lf 581699) (lf 581699)) (lf 131957436235950) (lf 963882476215304259))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 138003206242352) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 1098987171735978020) (lf 14430150867) (lf 14430150867)) (lf 3375385)) (node (node (lf 25840603750407) (lf 7527046286976412385308) (lf 25840603750407) (lf 25840603750407)) (node (lf 1387141674136010772) (lf 828743704423596040) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 9224371956932425629850) (lf 3408215)) (node (node (lf 100615985488019) (lf 118757658787848) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 1071934784021987342) (lf 2056371) (lf 2056371)) (lf 15369543845) (lf 16912769148)) (node (node (lf 53328528793625) (lf 747682760361295894) (lf 53328528793625) (lf 53328528793625)) (node (lf 1468216364241534982) (lf 1107994370051194902) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 16577880243) (lf 98966247473176))) (node (node (node (lf 4764852231) (lf 116561118134336) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 129754721378412) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 1071975469710950438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211559)) (node (node (lf 3422724115) (lf 7896125292435443646508) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 828753600028393480) (lf 1499191) (lf 1499191)) (lf 16980353237) (lf 3162479)) (node (node (lf 1261025489527668744) (lf 1130500272888872972) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12685058221) (lf 936849887092932622) (lf 12685058221) (lf 12685058221)) (lf 68726792233005) (lf 918841536836894748)) (node (node (lf 1026919682631049378) (lf 129752774836256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114362498449544) (lf 936839987327189024) (lf 114362498449544) (lf 114362498449544)) (lf 135805122822326) (lf 112160655638556))) (node (node (node (lf 10268778631) (lf 16912449614) (lf 10268778631) (lf 10268778631)) (node (lf 7010555477762724118670) (lf 138003206422598) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798001593970114710) (lf 16510550200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408183)) (node (node (lf 86321931657363) (lf 1008911878103760960) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 6124985642184786214924) (lf 135801968320663) (lf 135801968320663)) (lf 15101321375) (lf 3506559)) (node (node (lf 1269907) (lf 85221680873486) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 7305649324896429572116) (lf 12953575583) (lf 12953575583)) (lf 9298240007368016167116) (lf 918828892922937388)) (node (node (lf 319525) (lf 891802894427799588) (lf 319525) (lf 319525)) (node (lf 100344827939109294114947084) (lf 16510550048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523849825) (lf 117658348077086))))))
set_option maxRecDepth 524288 in
private def p19951 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a94370863d0d3e1bac3138205181a04bc0378b4b00fa000c02d412f98760e7c56b8cf908c20f0435286e10c7a1a8c3738637040a30340e88d8b183a364c0008003025e0b7c0fb81f10a8a095c1388c471696108c0634d6395ae00b46b18d9398760e7c56b8cf908c236641e0405b80b62f4a67ccad71876081460681d11856362c60e8d9d05ee01cc67c81f703e22e042a282711b2600b46238b4b0d3e1a8c21186eb0dce189c31b8d9f02a601f26cfcd8b183a2b5c1028c0d00e6074461582f703e209c45a58257029a068c0644d9d98862eb46cf8b81185636740b88d551891368e0e882f90a9207ca6d0c1d103ee07d4175826a9b3f2b5c61d802d02ae312c56b8205181a07446158d8b183a0be42a481f31b32364a6cecad7040a30346158d9b9ac2312a6ccc69f0dd6189c03e4d6183a2358235bc6d50d231bbc35b438b8d220e2a6cbc07719c10ece1ce83b29b2b11bc6254d698aaa35a26c9c27104e62d2c6bf8c4699ab074466a4d9180ae36440e88c0c8d83128436086e90d95364602b8055181a2eb466ac2f719a9363e04784be9b1b01c46714d8b841a2b5a6c4c357072d35862a48d609b0f068c0a546338dd618ca6c2c22507fa158a6c1c0a9022936062db85d69ae7108c6b98d7f884634926bec1d119a935ee01e80829af313fc2884d77970205545e94d759a4a35ce0638d530d4535c6196827e9adf0b4c22a85d08ac7153c2b14d6d8a4e14a40134d6b85da0d1a6b4c26d046a024410e4d678b760d1a6b2c4af0a21345e68b807c9ac7056c5e94d6185f207da67cc16319f135762db8d5c9abf191c3294d179a2e1a5a6aec5d1088e114c1d98c369ab704ac00481a3010a02ec06c8b4a9ab307440fb4233848208cc1a34d5799ae1a826aac00b002e353622a82d3023112b6288847d895e102a234c52b0b41119e2348467097d11ee23d84ad08f90c260ac8bd2825b0e7c1e0812d1a9a1a92183c30706660c2202dc05b034a04b26a9c6e70c6d3546007800b0291353e005814a9a9b1b8431e4d4b89aa13f42864cd580ee33520a8c03b01060054057414d82a2005c0a64d499596082c5e645d3839e01140ee45cf891614322c3c5d30a3a173a2c1c5870a36160a6a3c50f07b614426a2c4d9087214426a1c43309ae1052334c6e30cd13506107826883670cbc19484ff036534fe17a82ef068d34f61c083009a7714c40134d3981ce052a69ac37f0729340e07381188bbf022c05745db8bb614942ef48ad820a34d2380c37d1a05145645685fd115d144e28a84a30a251a3638083270d261a3269bc6fb0d031ba43404d3589c232520cfc17b033d34ce04580ac9a6306040bd80ac9a5f022c0684d2d83a608540134d2b8f721edc0dd87cc9a5306143f34d2786fa0e42692c39f077d348e1cf80630781348615583469a3f0b7418f4d1d83a215142994d1b8a8a01a40fa4d1984b220a268bc6ed0c511abe68886ae9a2b005c00e80d08d731ba435c4d1390ca1fa40dc88028b7b14cc2f485bd097d3446375869e9a1f12ac25e840c96df056c0ac8b6e9a1b1ee40dc87c29a17268c48e81551235268e0ad8159134516e62f485b89a130e741d845b98b7212fa683c5c90be902d60738114816302c400680b4826f0e0c09b44dd89ba0ed42064d0582ee0dc409081a6835305dc1ba80c1035106c60be81b09a07084c14a82849a03119467fc61d0ca932fe27185f68237179c2fa85f70b6e14d42994117822e003c08d4007800e000c1fc809c8737073c01f853d05a2078a1ccc39b06520e6230ac0090c2a184a1e4c0750791190e14a8cbe88e71ba432143c9874e11cc2a383c899fb074417b81f68bbb0bfc2ee4cfb85660d1a67cc0e7029d33de1d281cf009a009a36fc6eb0dbd266e4ce899b097d1a6e368869a8bbb16dc2ee4cf581d20d1a137c04905aa0462049c181012509ae137826b068d33a62a1854b0501194667486508c3f187c32b4cf3803a0522678c54903ed33be073814899db10cc286464d89b61932675c365033933a637b86d2821f043c082802699cf084c142419d89c20672672c54719c70e9c1e44ce1874e152c1e441f983a2152c0fc4cdf89ae10cc20646318dce18c266ec35d072d334e0bd8cd28db71b9c36d467b89ae1032311c6230cf5336e26c836319b3179c2fb4cd78dda1a5a66ac54b03ed1af637b86bc8d5b191c36a461f8c3e1ab2361c6d70d85187630e86c08d071b0c36b8682999705ec6654cd386b6067a668c359196d325e2728c96999f19dc37486489997139c6654ccd82fa06040684ccb86d2067a664c2130501331e28c85d8998b149429585969987146428d8596998318843784cbf86b20e4265ec313193532ee19d82889973074c0ea8346996f084c1284cb58bce0d9c2be85f88d231a44323c6ef0c8d19d6377867499670ea41d584be996316dc2e74caf88761132656c43b08c932ae1558ca984260d7c1a34ca786c2042464a46258c4a1af4232459f833e066c1b081188b3b0a9c172413782fa04dc0d840d78b3a148c2cf40d581aa005406b46fd84d21bf4337c6e30cdd19b637b866c994b039c0134ca382fa06ca650c06501a1327e37b8650993b1bfc32cc6d70cb11bd637b86f499370d5c1c84c9986be093264bc17b015219361b2819e8c431884326419d82f6042c0ce4c9582f60672649c3eb0815) (ReplayFast.packedGroup 6 0x31400083b3088e124c281842e825f04bc60783d9181104be02f841b073e019c34381cd00c61a8435186a71aa604b412f83d9162600c4097425f8c3630b206dc0db01bf302c1e98c0e81b707ac1ce83ad0312019c0e6805d04be0f4c58a8087006a1844354866301b6037c614803d04c719f461f425f80ba073458c8c3d140618420f5c1eb07a61bba0f5cc3d079a30e20c4c16902ce30b20c3c16d0dad04be04380c481cb2f5c121815081c7090c2d2829e81872ea45d88d0904860fcc0a8403199ae01740e681a30296053469c80db05be07ac05c861500622c4c01b8afc80631b9c0188b7c800f021c37386a90d2a1a6407280e30c6618c4061800704c6097c0c38189025d1aa61ce805d039a1aa212ac08704aa1b9a30dc06702ce1a1c58c8087018a068c0a58d3901b62e0c018861a95af1f3435987b88cc701740e681a30182052c0a680db05be186433181ea940b019c69c42ed85da053a501c41f19c6150c6264611873a021c37380350c221a52500c1a50dad1bde2a18ce28c2318cc30880c501b6361a377c3d918691bb626b840a8d53021c01a86a88dd71abc21646e996220b1461346e7806a1a5a372c61316a11b8e1ad8c948dc30dfc0d646d78ff606b40d786b306520dfc251887b192a1b5a36cc8550252222a36bc85d038e1f82368cc070406305a354c6a90d2d1b3e257850c8d9b01a434546cb960a2eac5d486c98836017c162c035058a1a5a363c64d0d311ace27f81ae81bb01740e68b73160e2e7406e8031010e1852355c87f0c1621720c6c9fd140212fa0c5cba5034a2f22070cba7034a2f3206fc41b082e10744fd89ff162a30d45bf8c0b010e0e7434b81cd00ba1a5434c86110c6618c407080df000e030c0c6818b04be098c09746a98c221a5212ac25501891a7e6058203183517d634f85f48d4b349434fc6af085d1a5e1fc8d088d2713fc651468f89b6066a345c2730d1315140fa459f82f6167a343c03b01051a1603280828cfb05c46a646778bce341a0c8c175032117be2f085ee832705d40c9419582ea06520c7c175031d06ae0bb81aa834f05dc0d341eb839a07aa1e0c39f078117ee2f185fa8cb71a4c32d464f8d26193a31dc6d70c75186e347861a8cbb1a3c32e462b8d1e18aa30cc6d10c31022637180888ccb1b8c35546618dd219da31cc6ef0c71185e37786168c7b1bdc31e465f8dee19f21f4c6e707d1193637386b28c5f1bb431746118dd618422dac6e50b69145e36c851689431b3c25046438d96128231ec6c7094118ee36684a08c731b2425043e98d520fa2193c687064d18b634483268c2f1a1419340898c5a0222004c6170011184630880088c331864004461b8c360022031c0630c6f106c692462780be35fa309c1711aa917e62408d4a8bef074468d45f580c634922f9c5e7197d06a627c81a88be30df4321459b82f61932076c17f01d908760e9821c83eb07440fa41f383a207ca1f8c3a907e106660bd8198833705ec0cd41a182f606820f2c1cf03c9078e0e781e283bf073c0ef41e1839e07820f8c1d103e10eee1d283ba8ab717ac2ad43bf8bce17d21d8c5e70be50c262f385f0856b075415a41dd839e07720d7c17d035d06d60be81b4835b05f40d642ff8bce17e202dc07300b50bd60e98d6883f301dc0fc42ef89c632d2042c33b066a0c0a001c00318760214031830918190b3621f8474826304c4013400380060f4c62142558c661a52127c24f065a0952097c4a1064e04bc366427b803a02aa042cc4318560bfc0428bad04f635da162cd571a4909ee621827b183a02140a98c2b18960b1422a8c48858b281462485b705a635bc18f8cb1022e14d41c784e70bed09ee1848203181907de1c08caa825f1b5c34540bb80d2074468d854504f209ec05d4085810a310a095c0691ac102160428c2b189604ac624412d8d1e1992095c00302de00f422a82d30b6e353408b8cb11ade0094011836909ce146428d811a81fb0fb420840bb83ee025e1758346810b30ac6218309181a2e0461d8637175a312406e800302e628145018203183a021416f81e906360c7462582cd058a0e341a38bd3012e04b40d28b4b04da1ef204bc2df08c2176a042c00307b230dc01b80dd02e607341cf8c4b0f820bbc17a809703d6197c33286610dda1a3c37086130d4e18f400483bf025602140d180bb19422d2a04bc00302e6073412b8097188e09945a580bd80ca08ca04bc00307b230dc06e8c4b006e05cc1cf8a051406150404b831f071e0d1c2ac80bd1a4a1a8437686970762357434f85351889025e06e8c4b0a8200dc1cf8003140a280c15b82cd068e156405e8d250d421bb434b86130c720ec400480fd07e6025c09740bd84ae000c2cd85a5188a1a7c1d886950dd6184431d80091ab602f4313469f8006281450183f307fa04be0978b168c6f310c17fc637000605cc6ca82fe8c6f0bec62542ff8006019c17f462780ca2d2a184cc2b000601a46cd42ff829e003c041423381060034069412f8466054202dc1d105fe33c2001cad71856000c02c8d911875000e56b8c2b040a303400180771b35000e1f18d63170230ec1cf8ad719f211841e086a30dce18dc1028c0d03a230ac6c58c1d02e2000c5d682f700e633f467781f10a8a068c12b8271188e2d2c21180c880072b5c1848c3b073e2b5c67c84610782)) (q (ReplayFast.packedGroup 6 0x1aea170c2e1034a099a58cc4f9018206aa58bc53903c52c5666584e704863362501c359052a280a589c43f08ed0b8e0f482e2961b13f4243850e8d9f1b3c2084b0589b227262bb8cd88c3f252c0ac89c8884b187c2124afd86f60e5a09bc4ff026d1a362f182a70d192bde2a085d68b7316e42e84af581e6064256bc391066a0932556c63b0dfd281635c84488d1b1a342fd4a0386fa0e5a371c4db0dc527ee27e89fa94030d34264809913ff03ec0ca49fb8902143a377c53d03bd1ba61f884be8c83191c32046e586f60c3464d46d780920772368c4db19a51b2e26d819e8d630dec18883948d531f1c3de80c10f711a960368ca48d3f03a415a4663808602ba096c06f025918ce29585d080c7026c6318063040a2bd230dc501194518562dd82b48137018c57a809b041a31ba0c5c53f009a062a308c1f503ee35622acc53f009a0eea04dc09b0a8a018c57a8aad155609cc0fa81f3002a002c1058c81189e0bc4175841d068e08c42ac821c8bbb14ac28d85d08ab7012416a827c8aab0b440f14415859e078a14fc3eb0ab508ee155830483d7136466c409b991e026c005800d00c62bd4102820d0416318c6408c6f189e01240228b99165207ac642805904762f1c17b81f104ae09c45b480871ae508ee0318af502ae0a7c5b4827101a507ae0318af50416313c1068c6f190208146318aad1556152c6d0823b0592077c29e8c908137323c0f58b2900c62bd420a815300562ab45558205041a082c6318c8118de313c22b801700ee01cc0378c85178e2da40ab80870c4e2e6435082cf0c5e0774089821f0306026a22bc41d1b4214640f181e1058208c4135834705e207c220ac06315ea2ab45558415190a0814106820b18c632046378c4f00ee152c6d0841d84760b240ee44178a9607d220ac06315ea2ab4555829f16d20814106820b18c632046378c4f00de09c40f881f505d60bc428c81e303c20b241188346853f00ac0c341eb80c62bd40f5820b189d061e029818683d7018c57a8c8103d6081463141eb955a2aac14f81eb18dd0a7e06d823d03c2174c28c851b05823684135801503e60874178834683d7018c1068af4830f366431340db859207aa031cc8b01b600ec640817300c631bc101823318c5036e645818719160f645948c83006a0fe4645806318de0f4c642820301b60a7c631440f86c20662162c03f03c10a7e03484190836323c0968b6884fb14f40f1426385560e04182425f894611e2122c41b0d4908e60c287d68437019c04141eb848a07720c5cd5903ea078c0fb81e0831314fc0f1406380c6318c3668c8f03122da410d8c850c4e1a8466b818b165208e464386e703d5062e0c5823987b6322a0c5c18b0471095629f81e08473018c63180690d0e086c11c83dc84370f4c645406380c6322a0e6c23d03c1018e0c48b6904362e641ec83d307b6320c6428c87006e018c3508cd71a121b9c1f98b29039a054411cc1731901073611e81cc846701a4041421b9916086c64086131921086e645816f1af505860338161010507ae641818b87b2322a0c4c0651902062c0c480828317062c631803f039b07fc627418b990201941388233031305cc645418787b6321a097c40f094e1052096c27d0d11001e2a485dc800300040038b4702562d4a072c3110721038e11c85550061037e1f9857e81bb00d41fc80da81931ac466b8d08818b086c299400780020314095800717b503165e68007800e000c02f841b0a0a1a92061cd570c4d017622b83ba800f00040038c2902563102018c08d0439001e000806919c100060008b43000e080c5a2400180ba000c01880c300be106c69286a10d46335c6a9864d085e140c60783d91812124c22383b3000200dc0628b7b034628140c540c38406017400180071796018c351864d083604b202ec0df000e1a7c1e98203183d00c601881670006017409740318da2001e0038003166a2d341ec8b490062032434380dd168e030c3728b2a818700dc0618d0881bb0fcc1fb815104862d3a064cb3515ee1b9c1fc80c38d3219342828430806305cc5a34007800600c4003841b00be01740618c0f03160f646928c090d421a8c12a8cd71aa62c3406280011a120fcc1fb815104863042061c0030836018c351864d030e000c03186a119ae0ef420d805f0d46354c32683d903120e7c06480c301ba00f4041861317b206940e640dd8006280466b80dd16e600dc68483f307ee0392061c6cb00761a1c00b80c3006e2db433e8bb28187030c070c3f71a11032603186a31aa61a8466b805f08361ba407080c9018a095c13280011862342407183f7185d06260968bce830f000c5ea812d8a0a10ba02ec41b00ba05bc0b980e10dae2f3202ecbd5175e069409640078062000c0f580df00ba04bc0c383d313f627fc5e88bab034a062420b841d000e2c5401d8687002e097c5bf82631851097e5d58bd102aa141456b4007834a0174003418997562f440d2800304aa2c5401d86870f8e005c614815504c62dfa0c3cbd5187a2ebc0d2806b14061a1c12a8b18825f04bc1e98173185104be03f803100062f5461e8baf034a280c096c1871859036e68486c7085900c6001806703121a1c06d841b00be04bc01882c5161900c61de83ad07ba017c001841b073e019c34380630d421a8c3538cd71aa619340968031039b) (q (ReplayFast.packedGroup 6 0x2dc49580e506820cdc493827f00f2096448a817b02fa247c3ec87f1030a06dc48d81650f790c3e0bd817d0e1a1c4c0dc872284732f5443140e5847222fc3ba80e5007a00fc11c820912ae26944e7832f06821dd401f824b030a08e4197817b066e1f5c14983970fb903963ba823902fe060401382090406020c28f830f02fa1c4c0bd870d0a3e06e4391809d065e0cdc65e80e503c6356461a430f813a273c4e889d503c60c3c6ac48bf839e074461a48a5810e1e2e20d8d748f130f4c23c478582fe06041d28041004d1dae01f876a8f0705fc0bd8049059e05c4089428f90622194147881a85ab012416a4775847208343ba477b8a5616123bcc05f1ae91dd611c8203124e24bc3afcd6112991c9e10489228c6301641e0445f8aa234721ebc17b02fa1d2c3a681b90ea90eb60ff89f4847308e41d6892b007e27d40ff8a2f141e04ac52643ad840a28bc5078d611499015e0bf817d08da052a02ac05900ae015451b8a0f19aa270211cc17f03020eb4013851f147a08e41ea83db125612ac25c83d7041614bc51789f50aaa117a297c20b145e10544fa43d7947a08e41eb8a490ba20f6c4958a2f05a2120e10589f487af05fc0c0852f1a7508e60c0817f0472009c1d6c1cf13ea07440ff8a0e847328e44ae84bd02f612ac0be83a5146610341fc875f0eea1b9c34c864d07f2274c0dd8430813b05fc0c08d6c809f148c2c2400587ae08e40028a33009a01044fa820b1255001611c895d14820f5c1fe804f044e27d402489a9007e24ac0148d090d321a74318862b075a01f4002872701390eb602489a9007e24ac0ad89d2809f08e4197834104a2013c5178a4902c714f4615404f895612f41d684130472257452083fd07ae00a4197834104a227d43bc892b009e28bc0b182d31491058e1fe848302a6058c4e080551a2e3422241c3fd02fa23140bd88a5022e07f45078b991382048c46f848314791de60bd88bf007a26a4393c18513a508e61eb832f068209443bc8971041a250401f8727007a26d40bd823913bd1de6106832f068209441eb877b0ef2089425e84ab0f060eb41fe841302fa23140bd88bf065e0cdc48f81b9072e23623c1c32f068209441eb820d0ef61de4112817b1266012c48d8239123d1dee3bc822502f6010401e877b135a08e44eb477b895612f40208413044a1dea3bcc915007e1de23c0c3fd1a111dfe36e869b1a111dee1fe88108ef308244ab47278e4e30c44b847278442089450447178e2e097412c8a288e2f12f425984ab0972260c12d899a87af0cbc1a08251097a05fc25581810e2e29044ae872713ea1de420883d708251de64fa822702fe06043bc83fb07fa28e451983d7874a009c0e88a0f07ae07f4495472792ba290425e817f095606040e78cf7004e104c51983fd0e4d1dae0bf81810efd1c5e3bd832f0682094438b817f03021dac111822512ae073c0138225030205fc111895719ee12ac25e841312b20d0419b8ccd04fe25443c082590abe1e223c0c95906820cbc19b84ab04fe254412c8cd90f151dfe0f081cf0a3e009a3b5c32f0682094438b877b186e12ac25e8413199a1daa3bcc17f03021dfc3c080268ed70d040bf8337030205f413f87790ed6009c3c18769131e1dfa3b5c17d0f0a1e043b5898f8182263c1fe8950986f0cbc1a0825102fe06041d28715004d30d6104820313dd1dee0bf818112e21dec01381cf14120884197834104a21c523bdc32f0682094438b8a250ef607ec504477b8a3e078238bc17f03020744013851f0ef625c438b81e114111c5e11087168ef71dec11187168ef7147c3bd82250e2d1dee0f089568ef305fc0c0877b0ef2009a618c22312ad19de26f83630ced062e2a58077031530ae16881de985302640c945678ace15c42994c279996010c5e54c1d838e07243db41458282051401343f5887e120c22d42d585aa0fd2608c219050930362b785650a6530262e185c70a652f661c18501028e06c2190c5250a32174209cc501027206ba117c501027206c2115c22f064208aa5eac7dd03761fda456c5250a4e14a42e888ad004d2f2e2738bca86930d241478bd496d3139c1b483be893f139c5b443f58a7a0792084c4e702110a1e24f83f508950a0e143833505052f5e1468bd5841e08b25e9c57508152f4626d8510810b02141404bcf89b6329a084c10917970da464a4bc786d2332c20385f284d303042c782688ce713f4243850c8cbf197c33946fd8b1e1bf42fd4bb386220e625d8c54903e52dfe1468b7e975f03fc22280ec975b15745d44bab86ba1ac25d4c35d19b12e0e27d837917052e9e1ab831307292e9603781f0973b198415d4a01869a075c15f46f38a720782327c3511402193c37985ee8c6714d4319858096b703045ad4b9985ee01cc6774b83825217ec64e81aa970319c41344b7f869a0a9c0eb82b916a208ba316c53903bd0b860f4837102ee0c9c31686810cde0b82338c6590ce12df60f4826696f717bc660819493f713544fd4b73854e0aea335c66b0c4206525b6c37d05320e5a2f7c55f099e17ba5b4c36919b12d4e1b4819c96a319843334b4f89fa14425a6c1ed1a7915a62b985690a6503961bd80e4960b0a6c1cc46f186ce2c1235dc4af082118ee31d86f08c47188c35d4b4b89b20efa5a4c6810ca92d1e2a281f29657136c64a4b298c9e) (ReplayFast.packedGroup 6 0x1bcc45f898f03cf079c50c48bf83fe260a3cec4b3097a12ac25c817d000606344c0898f139d1dd60d287fa8e5307fc51046f383fe2742350c1ff14391a760e883ad986a0eb4507463586820cdc0be853903c600a40f082cf04920394032806904fe1a7435489150c6a05544d4469d92b2261a31ac91502aa080c4d3463181060f6c0348a210c4e00a41018a3c8c4f07fc50341e783fe27f204dc1ff134900a611f86f2800b0014544863501360014544802915020f3c54c40298c4e00a40f38a73065e12ac31883b3154e111c29e86a08c63189c01f894100b201244da8029001605fc0be86950d3a3444315863108c201f40a981570296271a350caab0b6e33642e5463592820f6c54c462794be2a9c2aac53d0aa9079e0028a8907aa2a620c2c341065e05ec0c080ad01620114126405388a61742002c1e7000a014c50481850f0a01a40ff8a24830b06144cc86271502106c3944627800a0f340f34005884e12ac25e840b000a25c40bd818103ce00ec05641e780a6189a0c2c05314123334032894100de0612063c27701a9014e0028971084e12f40bf84ab0302011402981e71502031c512800512e20d0419b86351332106c3508a4104fe3462350c04502f606043504635800a25c4022817b030218d452086a1847a02aa31ac0651282031c1008a2483cf01ac4a080c7144a00144b8842703ce08f41008a40818f00144b88427018e01a40f3823d148208344a041e7808a12f40bd84ab030202cc12a840a818f00144b88181008a109c25584bd02fe014e67b840b1a61001604a80531332031c0028a24818f031c4a081e70ee9189e04d8940800b01bc00280d984e203620c2c1fd1449031e02988bf1331014e21384bd09560254208817f0302014c4a080c7144a061420d8a81074e01ac1e68a7307f2189c39280268c4f00fc46f418580a6250421384bd09560254208818514e60f6454c418587f221aa063c0531282109c25e84ab012a10440bf817b030207440348785000a29cc36683f91546107c3ce88c3004e277c01e81851369014e21384bd095602542088341065e05ec3ba805301ca094403b891b1501014e52f80530137082c5044053812a021c3ba80c719ae109c25e84ab0822189c551805311821b9c539405380a62a046b982570135031e0638aa30c4f09cc04dcda30135031e350863500a6107c06382570e2e189c54048c1895612e4026853f0ab20f2c45ec55503c60b3c22e48a982f605f445088c1117a06f444e48a1914223340db88a89143070c0dc88a09237106c51448df83fe28223bac205144903660c0817d00de03622b7c56f0b4e1dd211cc17b02fa24cc0bd817d0471236640081b70fcd22fe0328ccc8eeb12cc25585110c0f17d443186018c0a22522fac6030c1a21a22b7c56f11b20d0419b80e500de0a0445f456f91b215bc2d3833706820a1421c88df0c0217d44c3838912fd1806522838913c517d62fa826504ba283c6d18a4c8beb20bc30388348adf236425984ab0ade17d428889db132a2a341a0817b066e05f43008289143a237c132891b0fb118060958a948beb15bc2fa88d9097a0d0419b84ab0eea0a5c14481d100d204ac3c2840d0f061e2c300817f03020c3c013803d12ee05ec514841f136e1414694478b82f625fc4aa89e3083e28a23bac8d9096617d4255829d0aee1dd4288897f13c6107c4e988de8eeb05ec25984ab02fa1444282895711bd03764ec89e313ae106406e471780ee105a2b7c5f511b20d0419b871704ae0a5c144856f0c0323640bd89510c021dd403b8d611341180642e8881145218042ba887e8adf23642b7896712ea107c42e8605110115be46c8087132615bc5248d0f15221e2c20f86aa8f17251454180530f152a4625984b900ee152c66a8ce30796358423c4a4982f628a420f841b150601dc6b08ab08adf0cbc0bd84ab0ade15d41df8c2b1452107c4a28a338416282a514c7e11026026443549939276082c001853918562a4238bc29d0aee08fc38b89930d55274e440860110fd264e4c980c1123226b61058980932705f440287f70c02201a3bac4bd096612ac25c8995133610644c94717904a26b441a45f591b20d0419b82850bea368c52687170eea209441a8293101215dc4d6c60110651dd625e84b3095612e40be82910fee21a4060858f13351c5e414829110b917d61a088d9066e0a142fa851f0e2e261c51c8a45141e107c13288288e2f080438b898314521dd450e45f581ca01fc2fa495792361f9a2fac0e500d60d0446c8337050a05f44ab89150a0617d438b88250fe206f43de49598406260a2fac9871472283c51b841b0be9236646c85a30b4a039425984ab02fa14444ab851f118a01cc03b8959041a261c4e08a39146e263e0d2841b0ff5256610689d292af05f40bd8341066e01a413f88df122a24ce48d87d503821f9a48dc1c70372200248ac9d30406274246fc17d02f61fdc3ee882510c621740dd80c112fd23662d280e500de019428f88c5840a08345074783896612ac288451f81ca147c3c148bf82fa03523c1c919125601bc10189268eeb107c414451f81ca147c49b8075123a24ac03b892704b20cdc05b834104fe1dd228fc0e50a3e01cc48e893f122a24ac0bd817d123e06943ea8209030a248c48d8783125d1dd60be891f034a1fc228fc93f077a)))) (q (q (ReplayFast.packedGroup 6 0x27e29c824703c10176025805c813b0274106820516a9027655d8203157900ae0bf81810055021e23585da80fb06dc0df87e680af011c1f2405580de34ba028c0510f7e03d43ed405181f603dc3db402b839e01140134005800a027402a88c500ae0634072807700aa083402a88c500ae0634072806f0a72002c0f0821f03ce078c16882cf00e6014419784ab146e261c01589a912ba27040438423083600b40ab8a45147201f42a885a30c5218bc1df80df013d015e106848280ab015c28f892b031a1c9a015c1e7138228dc02a820b13ea349429c818d0d4e03944ae862b001600ac03e852f02ae26a20f3c20d145d0636022839082d3273c0fe89d081b30134014409d800a036429c823f013a30ac04d8a9c81b3015c06c809b127d036604d820b140d027652d809b80ae02740b480d9013505a612b892e8137026c0b48029009a0114005823f013a1a2c5328a571316107c25e84ab081a05ec514896082d3027402b892f03ea027604d8057013a015c25e817f065e12cc255818102fa14e4014823f00920114615800b009a077c2068511077e160c2d2856f05320c3418981490b02342c461409d896612ac06780d9031a1a2c2888169047228cc4d6833d03ce027211cc93b128a247c48c81e79186107c3944169819e03640c6868b03ce35840b583111afa05a44a641e782fa079c0b582391276251448f8919123a107c3ba4239847202720f3c337146626b419e81e701390636067807700e605f40b4893b126e247c48c898f123905a60be89ad02d20cf404e898f03190cf61058002866f24ec48f8919128a079e20f88a8819f0cf4067418d841626f20b4c20b13f9026e02b809b123e026c0b48539047e275461589e682d3026c04ec20b139d026e2d3832f02fa0f541e7816903ce026c005806f00e600a41058981031a26f41398b4702b2069415186b10f71026e0f38169079e0f5404d868b013a082c0c6c4bd096612ac25c818d13f22604505802f030e108c39441f5841627da04ec3d50b4e0cbc19b823f03ea02720f3c16907aa169c19e8029047e0a940f3800b03e90cf6102820b13dd095e1028a1283eb08fc152853903be00a40228049097a05fc19784ab02fa30ac186831302920efc4d1858319be230a0b4c05702d2249c0ff892f124614e411f8c2b129105a602b85a702fa24bc3af806f00e6246448e81a51005033e49381ff124502761ca82a4813706040be8271019d015e0b4809b00ae02740e880690d9a1e1453281e703ea294c12b83dd14ae10644548239892208e212bc1e703ea294c3668a650b4e0a8c152825704e2090c4c5833d12c107d625984ab07a60f440fa41e7866e0cbc1ca409d80ae05a406e809c82d3026c02b8341066e05f40b481e700ca01a413f89c3145e262c50981a504b21fc21c8c539049207820f3c0e50076079c0bf818107221a74013439181360cdc02b832f07220c3a0b4c09b066e015c197839102fe060403380e50076079c1d681d100b61e1401383a707ae05a420383dc87af0e9c033817f096612e40be814b07ae11d42428417037e06f43cb441782f605f43b98757038e1dda0fac50d047102764fb81ff1425026e4ea805780ae026c0fa81d11ac205fc0c08081013a009c6ac8311061e27aa203c4071a6107d604d805702e60204313802903ce039204dc07f00af026c02b81f500d2019c4df8203138107d602b868701c9079e124876a80af026c0bf817d01ba015c4de806702920bec506405780ae026c034806703fe26fa02bc1f501ba026c25984b9082e18c431a82fb05ee015c23a83db090a1a8466688c3117e1ca420d81e68e5305ec0be86f38fc206dc3fd40578136105c318863505ee015c3944635896612e40ff89bf1ac21e2423f463182fe12cc25c817d029207fc4df8d611afa11fa20bc17f02fa052c0ff89bf1ac2272a19ec08708461de20fac0dd013605fc0be89bb00ce052417b863481bb00fc014409b8c620374318800b0076026c291803f00820cf40fa84bd095610344aa89d713b61e0c1fc890b0c0624320fac32f0ade2db44e781f50de5026e318800b0076039402084bd065e12ac0c0817d0136037419e840d082e16942b78b6d0b03276c067878a882f12f402084ab0076037419e840d0b010cf61ed89dc81bb12cc2558d47001600f40be88c302aa105c1e983db135e33344d8898f12f9026e318800b007a00fc25984ab01ba0cf45018d4703ea18d446181550136269a31ac6f3139d0cf6005803b01ca00f401f80410ade0a8c12b833d12aa27741e983db13b233344ed8061114a25fa19ec56f097a0cbc19e823919be18d22eacd0d0f6d105e0aa89b281bb18c401e803b007e010400580dd0ade175206ec18102fa280c06780dd07a20f4c20b83c30e52000206ec17d0302033c07284ab0966351c46083db0f3a1b346b088cd13b603744aa48cd918605544dc48c382fa05ec69548c193ba05f40c080cf02fa265c4d981550d51175628c8631001600ec0728041097a0a8c2ea857f1a1e337c1ed823913b91756318803d007e047419784b3066e12ac19e831f063a0b742e481ef0616351c2ea84930c4d18d631a85351a3d189e3138a208c6b0cbc19e857f1a3e00440098c09063d18c631880828b030cbc25585830b0214d41df46318d0a18c403580690c6a1e763ce817d0d42) (q (ReplayFast.packedGroup 6 0x13fc1bf81b084fb0b4413e49ff847a09523bfc3fd006a1dfc6c249fd89fa2c4a356c6ad0a0d27e61ae83b093ef0e2c6af81f493eb0d7439349bf88a626fa4f7c6030fd9279e1a7819093530de40d5479786ce1e5a232c4f508c91e0e14d8782848b017c122436d837a0db2469c371135122b61ad8d3486830d04002855d065e09423bcc51911591a361b9868c84af0d4412b426582f60b3c3bc849884b309645ab8b6704b62d6212cc25904ca315a276c4ed09de13ac46949df89da13bc403436d86da07d24eec015001602aa4edc54b0a65275e497819e8a3f102428f49d5803a003c05749cb839e272a4e9c4e705fd27463948499125a081450849cf939e28c222cc36108b101f6281807c88eb05f423a49cf841a24c24e0c631192926c64e089b09397074c12649c789ce332c045824880fb01f43dc81c50fa901f603e81bb0f6d270e40381bf0fa52706106820315bd26fe271840a8ef714743bd49bd8fde1f5417387f8937714e4162404f8a32013a080c0430201147e29b851e937319440d34499859212624dbc9b703fe082c56f49b795a6081460349b5936a07fc1058ae4936b2b641028c0e936730743ee81c50f8526c6628820515d526b6036806f0eed07065ea81c703821f52149c293135a209212cc25d04b2317a132c26518d926be1b782e2839318d40df81c90fed18d63dc81c10f850b6e16d863485270a44149880889a7005426949ad851a203a4d4c4f5025206aa4d3c37503e9269612a862d0ba604ba4d1c4ab175a00124d0c123118207d2175c34705d609fa4cccb510571265e29e85cc932b13840cf499380da052a48ac01d001e245217ec0a5020e0662075c2fd01d522a603288a901a1034e00680d282cf059c0d8498f801a002c06840eb81d616fc15a497186e625c469b82e293170d3c26689fe8ddf0a9c27d837702520b8c5a481aa89cb0d9427246818dde18b41d845bd8a8e16f223dc0f7195d0b9623d86550d020b924c3c20f069a185a241c57909050b9615382e488d314942344983801a007408c49819796309c08c497d86ce0d1a2bfc5390afd25de1a7896712a925162bb8945076125d600e80ac92e313cc2fd496781f625324b0c57506110c9e5ce83268b6f16dc2ec42bd81f60af20a3c383028d25762db83210bb125661ae839488e711cc324495783da09fa15dc675057525561a784cd01f60642203c371080d0626026818892a30a64693494d999e0af24a4c00f002e020a4a2c251049a09f6022827c9283011402182d6927f0d8c3ce839492770df414c8cdc926f0d8c393475f925e1d7c05749339a5e01c403283de80ab0a1402a8280925f005400580ae925713ec1bc81a6924f0d5c5b6492386ae2476186839492370df45d346158a4e150430a802692330f0c1f14915815e0682488c0730505242e0e981d1050123fe6348c17044e2c7a47ec2d705b607820a1c143027e009a157c5e9055d237e2a28d58919b2b240ff8ac681a7002c06948a9801a020a20bc41711512316343803b002a02aa20bc5fd082d230e22284be91831954239c47302b90b6e16b853d05b522fe2c18be688eb0aac23a48a991fa181448848a581de2f2a37ec4f70df91bfe37f85fa8d3b1a7411641b58a0206d23edc37f174d1efe26680f508a1051e28081470369119621d812908c9116e25b84a908b51906565820517b908e621d84f50471057e320815e8f1713343c5479d97960b4c5b447298e5208141058c048f2f139c665824305fd0d2e266834b0f1703d40c8413b82762d323c4c57715ad1ca656881ff15b907661af81d90e511e16293852d0b2d171e1af85c70af60ec23c1c5770b551de625483e88eef0aac1804775836201b4651476b81061a1c01e81988437354410d475f801e053a0edc57303b51ca6052824a85cb0484172445989c2116223dc4fb1a0907e65d881f903e201cc23d4267816e099a393c5750be51a9e0b581b08d4304f41e2847a826b128c35d4131826a04c2272c0a909c90ab60bf82ad195118a606686288d3b19a43254697886a15e42d446639946022c2c046358b960b6a318c103021a009a317c02101a118ae0218d828c53032c01341018202009a16cc2d905b601240f0462783520dd45c044e589ca068230ac219051117be00181ff17bd179659b81ff166916d664a8663033d031665c80c5068d168e0cf8c950086177a157c2af068d12d61af84b48b0306c4651806d01a514be04183de8a3f011c1dd44d3803a053a25cc06903e112d6126849985820d1a22cc111034111062208458853f085c14f448386ca02a4128447587060d1a20bc60b11fd073602281cc880f04a427a81a684a712d4205424f849e094c10982a287d30d8464a41db86be0a5c0ed821304990f5e2c985950a650a1e24c8286875b130c226405980b234921c8c36716290e2e1a78af4806700cc34b42ed81d60bb20bcc5e50b6902260bc808886a70e841f442e786a20b9a0c9c355032500e601c8d08867b0d4c2f7400788de001a06dc04501b50cde1bf8692858f0d6c0ce41e58a72079206fc2c701bd017629d805c84ab013412a41eb86ba07aa174c37f045d0b9e2688c2884af13441c58c288493067c61380ae848f135c21b850a847334040d341f589ea048c0d3419389a6064a0f2c045049207920f3c2e906460b9a06fc0e90c29) (ReplayFast.packedGroup 6 0xf64245848f1366248203dc427000e157450c807b0a8216a203dc007084e28f42ac826514d5017e2ae8427000e286403d805f04ee0f8c2a185a884ef017c21384b1095214340634265800e14fc02684a9096e22f2095c41508b9017e0038a1900be1514095425b80f60d0c1a28339139e08344e84167896212a4288405f800e1574213805f147a156424585a9018f179c017405f841a001c1a1807b143206241a28339139e27442a48a4e805f225c44c85ff1121001e0e7802f000e031c02f81670e2e01dc4ed853d04b61a2c138846b07ee28dc34c864d085a2abc20f899e84b7073c063816713b614f4003820d1495059e003812b840a15fa02fc02f084e102c02f858514c2265c554405f80be031c00381cf1486081429c89db1421017e1068007800e04ac02f8938818f001c0638a5480bf001c02f412b805e109c20581cf0256059c4a185390b0a276c51c416f840624a20b3c3d3081904ae095816f02ce0f4c54d4167839e17a42f583a70a86059c299416f82560e9c2f585e9039e251c2a1816f0a6504ae0958a29126105be29e894a825700bc2c4855d074e109c20583310952073c01f806b02560a2c2d6816f07ee1dfc1e9825b04ca25ba12dc28b0b120d0c19c82850e2e23a412e825a82df0a2c0358589074e0d0c1988339095205bc13282850e2e080c50b4265811634cc041802701fe32520b7c28b0aba0d0c198825112ca0fec11288e0825704ac0b3c53d07a62a7a095c03f005e16242ae842708160ce40e789db03c204ac11e8a350b5a33241fb890d11d2163c483412b800e073c510803f03c2087c25883a7039e12a42f584bb068a16f401783f70ac61b7434d86e712f5031e4cb8a84805f00bc0b3812b018e24c40e78205142a276c29e8a6882cf031c4cb894b156e081417c8a2c8257031c003893914aa081450d82f9150d031e00383d107b629fa02fca5507362a12017ca93000e29f41d385eb09760d1425884a9039e14f42de8a96800f001c20580c7005e2a4c2f5853d025628ec2c281cd151625a41fe80350d321b6c0b3821f0ac62a3c3758a1f040a017a0b3c16314b104ae106805f927a0e6c52c402f82ce00bc063805f07f217ac2f485e70d4604ac0c685390856254c68e82450836116a095c167018e017c1fb8a430766080c5308a270256018a0b3c0c700be0fdc1fc8007081616144b981cd0a7a2aa202fc05f005e001c1de85eb0bd20cc42f3833f04ca0f741ef803f078209dc0b380650b32020c28c848f02de0b6c0f143c1800e017c205802f04ca330c48381cd08360f044a9426580be00bc35180c98bd60d0c19c859701ae151413f405f805e001c20580c904ca06342c2805f12a61a8e00383bd025a1a8c508820d1252059c50a46a3800e0ef41028203125a059c518442b92be080c4ad4265819200bc003840b077a17ac2d986eb00be0994512895b040a245c0b3896284cb0d0c19c8953047a26342e982650161017e20d805f12121a8c32686030855032600380c90b660f062f5802f0dd6031c36486e70d2a34441e046eb84e615142d043c18bd215fc691846107822bdc53543c18afe081400383bd132e267c0b3894a8193001c20585850a7200bc064857f040a15fc10183c08aff28b44cb8a14878324b4518839b1495096e4c48203130903262f485e70192117a017c0070816096c0178aa50b0a291c10689470406299c515812b156503263d185fd0f4100be12d80c70782251c01780c90a0a27921e0c0c707ee096c25d84b1095212dc1e0899b08361bac02f43c1800e0ef40b38a6684b7001c20584190f4e241c003840b018e0ef420c87a70f0215fc1ef83dd09520fe44b9804504b608f41e081dd194e02c212dc25b00d229840b986868aff17ac2f3857e8f4f001c20587a70b0a16c23d3c0070b51096e1a183390502096a3c0c3f7120d096e5138a4304b623aa31bc7a70bfa1ea222dc7a70bfe1ea2063c00714de102c06386371322017c351864d08b628d42c28a750f0225940e6853d14f11e061fd842c8b0b17ac2f38539047e161222dc20d0406294449a8a1700d2116a31bca51000e0ef40b38935040a285c037845b9ac229ea0b3c03f0d0a05cc1ee40c7800e29bc25883390832106c53b8991025a285c102820314a224d451a803f0d0a059c063405f80be18da1e0c23d02a100d601a87808767250c1068a42800f103422d8a690ab614f422d85e90bce29ac52889ab006e172c22383b30d2a344446c80071466271423080610781236650a820507b624c222dc45b132e2adc17c8a2d040a0f6c4a542f98bd2152417c85d888b7265c54f440d953e14f4206441580921052206c5e90bce156c22d85ca881712ec254840d031a102a03ec07d11b21f324d9c9b30f9a218c0e187e6947b12ec25480d913fe1042235c5e914e211ac53d4a399252080c4964a37805e03824edc5eb0bd20e9c4ed4a338bd228be2a485d69453265c4a5446b8a8e11ac2eb49978bd2179c1688996944b011411e85de944317ac25d8345096212a453d8a6d074e16f20e0c1c11002218c0dc87e6943b14642eb4a198bd617a40e783a50a7e14ca064c3f7019210c2509c35d077d283e44b855f10e528361ad81988ac317f42b048cd919a082c1028bc88dff13ec1bb81a90cb3163c32c86fe941703d4239878a94130d6414d8396940f))) (q (ReplayFast.packedGroup 6 0x1df41bd837d0f0e0a343c985cd097617f4072805f0f2117361bd85310a5217640e78c2489770dec29885290bb20df43c3828d0f2607442fe879118b607f41cc837b0b921e341bf877106260b4c3a98bcb0eb20d440db815e85c702cc1be837b06fe0b8c3b4876f0ee212ec3b642e385c61d1225dc1d1039e0a340f481d718090b8e059837b0e3a02cc0bb84bb0bc60dac38d8715054e261c33f82e2897702cc1be8718844f163c0608b8281cb180c3c740b3897600440e9801903aa007c113835d0c9a0d1c00280e50aba17cc05942278a4214c435b87150d760d5c1ad85cd0022073c00f80ab044d1aee0e981d50d760d1a113c6cf044e089461146cf9636088c59146b7800a32e436786dc87670ecc35b8c5903fa2bb236ec1d1039e1b7410487288dbb0d5c29085310b9a07440e783b28d9f001465c835707321c5438d852103a2004400c8531039e020c0eb81730b9a307c1018c12844330bc634822116491aee0088019003e05ec05580e48d6f081c0fd8ae68d4f169c28946a582b22eea351c4d70d9d1a6e008801f0de21c9c057424789b2091c21b85750d75194621985128c9b05ec2f38369197118de19483008c63283c40d462f850a242c25b40ad802a002c05642f586fe13fc3ba8a07066e05f42f3835d03d633741ca82f505d918a609483710b39189e2f084cb0c71186e1c286928b9f0e142cc45bd86b6136c3658c95140e15fc19b444d8876141c35b844c8b3313fc34980130361165e26c850e834f23040d3458986c60efa205c4cd01f6102a2c2c123047112e617b84b88103020403f80268aff022c02180128ad3328c194819e8acf136427f8369192a1b2c61386930362022c00945538a8233642a8811a8a7715442a18276859b13f416644ef89de26e4283451f8a8a09cc04b81f285ff011c28f83bb0a760bfa29ec553011e0fc2009c0130d4914ce00989c08a5f004c31841438026050a25bc0130c51031600980c48057004c015445f8026117a22ac0130ad10f5e00983d6828b004c0a243a780263032187c0130acd0be60098c08821f004c08742f1802634b208dc013023509de0098532804f004c013424d800e081410589f284931db41468768831f03d40c7422b8bce268c1a3413180260e0410982ab03ee0ab40c083411282009c4d6895681b30d5404c8b7a8193075c115402180422e7c565815716e900865b78abf02aa2b0a00dc00f1a9d004e098801309220bc2009c01308aa0324009801b061e0bc42f384d901b232cc13b85090e7a0da426c80210de20be4124401b85e2006c01080c901b20e9c28480d1049a1caa1d3c0c909b2179c25b83a7003632cc4ec89e3199a1cac211897e849b12dc126434397f60d0c5fa452d8cee124a22ac4550e69149e3538d348a1b0dfc50443c186f62822009c013026304c439a43a586a21e2a1a2cc2f15e2081c63441f586f207d2176c2ed068d0936126834517f60d0e2118b3c849b12dc1a2841908362cfa098c6030e9100961a1824c8027004c26c80c88027006c1788025074e004c1d284910a5d009601285e705e214244d18cb2804b1cf421c863705e2124428884fd1af20f040988025068a14343864345896e0e9c5fa8b3b034b107c5fb41319af204c2012c0250036052c25b81a5083610645988345167d0696012801b029606945978b3d068b0d14286c707036e1c4a0d2c0250036052c25b842317822fec0d2871287831cf41e080c889770cc41cb44b781921e1425b852d0a4e0d745b685a0896f1c8c3028748850f10ec07a82870c79115630686030f350ea65b48455179509de13b83a90ead0936003824c891f001c1a18331052a093223bc2ab11f9057e3c580f502bd117622e81a888d715d424f445d8ca2141a22dc2fb07310f061e08cca885b1334657440d89ce0da424f872708190ec61b38577076110ae1b389c885f3138c17c440d8aee0922205c955165211321fdc20f0182189a1eac4df07a315dc5d443c1802600844fa80af0aee127a1dec36903410ece6118c1304022b6a1d5c1e918b630541038ae8875309dc3b981c30e990d163a5876302461d5a17cc3a9074a2f4a178c73d05b710e4289427784ee1d540db875a84ef06f40dc874a81b313642f383a907560362132c29519a103660be80d884b713f423b416f86fe186a098c01b0c5d04ae27f810189b6143a06cc4ff097d03263a185fd0e91031e32486b90895015e01d8056812f0bc404b407b86b62db202fc4d91425001e03d80070312017c1688a5c80f72a7c02fc00707aa01ec02f8a5880f7001c0c482d107aa2a4c02fc00700be0f6452e807b00be001c29f84a9096e0e6c095407b800e017c1ec8a1900f61524550407b884e001c2ac8a3d00be0f6451f82031445017e02f800700f60364530805f000e03640268555155101ee4e7800703120b44525820d000e032451c800704b6062202fc07b00be031c496816f00be031c00380c9943215244a740c7800e031c12a855d06860cc403d8251084e04042d980c8818f001c12a855d06860cc403d8251084e16b40988101018e21f2080c007031201341d2833f096e073c0804131800e0f341ec8a7e820301940458d2f010633dc098810101d9031e20d8419133901ee0038427147a156425884a90b9e031c003818913fe109c51e855908b2017c12a829b00f6) (q (ReplayFast.packedGroup 6 0xd7417a85270b2d0c3e26b84371af106be18f830682df24ec41640bb8a0210fc270817b035e328c2b480bb0672363a008c50102de0dfc6658bcb002206c20d6c385023606b217fc36909ce0bfc011804b00ba0eec29b856c818f0c3c0638732861f180c3a341e783d2079a17cc37b12450b261bd891c84d713f4019425789fa09aa0c5c3650b36028464a80a5031508ae2ed8028818f0b24289825709161244115839d07461cb438284cd01ea031c1a5422b84561c44029870a84af1d1c39082f902d6095a17cc22b0e210b8e245851282d70d7426c837f140e13fc1ca850f02d6121417a422b8456144c164c4390e7509de21c8b4e84d7135c67642578bfa1d02115c4910e0a122c242826b0d2209dc27a82570d8a196c1b682c905c60be41ce879904561efc07786e30ecd0be627a82570d8a196c1b681230d2205dc1d183a10bc624ac31c81b709921c841ce822b01de1b8c3ae89f50ec90b8e245872c85931214245826b0d2209dc27a82c90f5a17f43d742c982ee0e8c1d086270e8109de1ce83a30f5609dc3d984cb089109de13b84c9099a1e7c3b083690e4e1ec2135c48b090a1afc135849504ae1eac26484cb0f3e1ecc16487950c0a1ed2164c9f50f6109ae245848504d613e427a87a484d71afc0bb83a30742095c3d5826b0f6609dc35a863d0bc61ed213bc39d0746112c07780f517961d82135c39d07460e842f08a050c85095e1d1839f0246118a11bc3571a4108ae227849708a1079620b860d082e077630486031209075611b82ee822b010c4ba8114828713fc0a181b083a70da44e34113803e044c08c80a1132907461b2819e839f0ccc65d4011802215fa040c0110101071e008853a837300442a9418b8022173a0c3c0110b3105ce00885bc8263004409840138022004a0abc01109c50516008852e828700440a1412f802214a208dc011096d043e008845481c300441eb40bb80220512055c011074d027e008830e80c7004417c40618022043a01ac0110235009e0088276803f004401340199ace0efa008c739003e004417180190069014e27f8bd0809b136c339403f86c6174201bc4d50acd00ce21b85108023004400fc7450bfa1cfa008c0370022073c00f8739007e1c7c019836706c60da438a80ab0e361c240eb8bcd1622071c04c873100a61c92019c0330bce013465c40338e7212cc6a28032809b0134019c03f006501361b5803f0e3e1ce414586f10d361c9c14e87150d961c941c287090372095a01fc739006e074400881cf003e0a6425d835d13ea04bc38c871501560e54392870906f6026438e81e9163900de0e981d5006a0d741c6822a806b1c7c302874480671cc4306871e805b16c42a885b2805300d40318029005a2b3a014c04d17c227ac4f6820d04162fac5f8802917b500b601a8063009a2f8401f8c01005a2fcc034803717b608245f58bf117fe0f4c1ed817317f22ff43438419161600cc3648695168234441388d25097201845d1404d840a07fc1018acf17b603745f5403f807e2fac0268be1040a07fc56780dd17b5013601f8beb13d627b45f880290d9a15845ed403f93d627b4106820304122b3c5f08bdb17e200fc04f80ba806b00d45f5820d0412013201ac03517c208140ff804d959e2f6c01bcbf10736300a01ac02d17e600d45ed820b159e2ffc36683d307b630045fc803717f900d65f8802d17e627ac026868b1802115c0228b0b006a0ff434c86db0ac6087c070404d805a2fcc4f589ed002a002c037807716822fe45f8841d02ae08f41188b0b0a3e013401a4157883a07740f082c10a32146c13581f3043a025a014c539047e00a40ef800d00160b241608da104d6148c10e809703e1030e16881e4809b030c600402d809a00b45f0404d82ae1552016c04d159e00b4025823302da2fc20abc55b00590136016804d00ba300a026c02d076e082c5ed841517e100b65f88bff07ee2fac5bc89eb13da153c5f083d9159e16440168bdb009a14fc20e818b08ae07845fc806f00e608c45a08ba30a3e055c0c3459197fe0f642b0c20b159d153e2a7855583fe2f6a2a7c04d0aaa300a1fbc3f707b22ffa1fbc20d159d061e0c38c0081c3300c0b18bf0806f0fdc2a780e1007200dc5ed8b790ab7156c601454f8832153c34a86990dbe1b6c2b085908943133c1f384a08adb0da44e94567891610e4285442d8622176a1b8cb8f02ae2bba072c37101c9063e266818e81b3134406c40fb81f610b225dc29b0975062e003818a82c300f40b042cd89020b3229ec64d0acd0d2e0e1834a8a6713ec4d44405880a14f2012c33100490a7e2b6829e8a63001c49242eb87020baa294c5490c291486269875e89cb13cc34644e386c214ca172c37105c912ee1b3878889330ddc37e4457800e115a177c0070931093e1b482ef0afa02a4272855b049d120e109848285c70d9c17143bd8bce25f2171c577139504be4fa835d09ce0f442da405389b214842988575086e091c0978053061109261c0830a847307fc57041b983721c3a0fdc1ff12510526242851281cb04a411c40b389c62582011c4e70779006629880b306f614a42ec80e505c60df41bf801900460e641898149097609240e881cf0b9a1d440908bb503f62eda2e6c1d1051a07a43a78121176d12ee0e88c5b177207a43b681210ea1039617180b306f6) (ReplayFast.packedGroup 6 0xa9c377825d12e1025e14d818504260df41ac809709c60e3402a82eb0b2a043a276c5fd116d13ae24f83a90d4d128632d84a0892f0cb410c85b488bb181422e40ab8b8602aa239c0ab19b1117630588ba889b10e4029444b80a22dd2214c31f0aa20c7220ec7b701321eea1d1c3a10b350e2e2968ba085770aec1c54355892e1892018c39d0061008e1ff860d0045063e322818f0c910d060df88028047008c29142bb81e611ca143c3550abe083c29f4237828a068210ec42908b908560938cac83a71a0c65641c586060ac40a5418f8d7205d4143402384a211440c780230bea00c61b484e702f6179c1bf88ad127e074c2da8ccb06361b840468d6a8047008c0df845480470eb42768251031e180c011834104a215541d683a308a2063c01888f10cee107447c88a5089900c6262841d069a048c0eb81c480470eb422882150a0619dc24980c3093e15940bd85e708aa221c09180e510b21b941868237053208740188015004634e45dd4215875a030c27684c508aa154c4248123069a075c22581c58a0e13bc36a83230575063e0c781c513dd063e1d682510c06030c1d684510a0614bc05882150cee124c4b6896b0fda13ac262818f0c8a192432386b90daa141c1438886842b1fb427584c5042a191c36a844b0a0d159e0eb8b068ac71f8c17388148ac3049c09187f4825f0864097834a8ab708642a842b9864a0ae20c9c4bb0231063e1738193031e19dc47145558c06183446e43ad8bea148c1d6829906fa337422845538c06207a2a8c3811a41153e3ea80990fdd12762ca85b08683180c30688ce842b0e2c17388d6812f084c1788341042a001c04b4495892a007a1fecbcb0bce0d6c0bd837b046e12ec4c043ad875a17d4228849d00220ff224ec3ad0c06270a24dc60310690eb61d684c507ff180c43b43ad8c0621dc301844b0bea180c228854f075a1fb42fa801113be141c36981a9993e06a21d6c09905ce192c32486470cca1ae436a87d30a0e127424d83ff0aba2ea426f888701ea0eb22a7c251103d064e0c982e711c9069e09081a68a7f0b9c04c869c8a7b10a4356453b8fc20b9c409452f8fda026440f44a18bc21282226c4eb089908de1bd82368a570dcc29544c380ca1a1a251c5f104260df414a834106b2128a226c4c3089914ae093859c82630d7c09843af836e27da031c36300c60efa13dc3af04f514a630188ae8a4f163c413403d807600f20c2c005030a0d0213ec835100e030444042518bea148c14d835914120e6419a852708a215dc13e82508a4f148c2fa8a09066a0a6c1ac894508a106a60d488348a47180c44c44b5896a000a0d4c8810352201a28fcb470b5514061dc83de84fb15dc1d8827d193112d61048500872700941ac84b50725146e30486031175145e5a281ff16a914060ff8c5489c70dec0c541858aba0612251c2ef049511f6251847c89c314746634079878a01e225dc17f19e912e62d8802d0b41085612885390495074621f81d08127085404944b78c1a180c48144b381822172252c3dd00820f8a129c4a504a512a62a383e2892b05fc461405180a21f8c3e480f3107d123e2b585dd0ad9120e1e283e0856b0ad42928d5884bf129412f446385560c2a01ec03d0045093e00e84450dd104f60508132819b03341274133827a04ca1d0c0a1074107461b284a5088a074464a80a502310fc61f8852b0a461762178c213052e092a0a0c3350eea0bc208dc501070a328c0d881410235115e24486a088ab180c403410f821e123a099c133003d114630186091135113e301860911a9112e43b842911011076214885c882f22642ff88968127028404984a703a11016202857b0b710ff64f781c507f7180c3e943f78c06227a04bc0970316038414043db802e002c08c43d796d218cc24f424983de09221d5cbc70a250e9e1c2853c8747180c47d43a1814a007a1cfc2a712ed0e360568d2e826b10dc09a42fd8652198a156c36505f909ee13d82ac86db041c0528a0c855f053c29080e70d1d062e2f48cfa809301240f140c789b6062a004c0c700110ab6063851684f7031c30c41db84f6052a0ecc3610285033614b848281970a5c1098365070a05f40ed82af03b20384142862f019a032c15684a902ad0d2e15785d68187223c06183a106960bd41c6416d974a07c403986e0818705b4061836d0536222a1b6c81707421ffc061828b111e222c49d882d10f2083c0b7c0c1093103265008b510191030e061816d90c21814447414389b61b2c64a804301170e0c0a1808b0d25030e1b6816f0da21b8c1cf888d03d6017c66e839901860dec1be879d10a220b41d182c702da10b419081f307550e8e1b6839f111a05bc1cc879d108233741bd8851054e0df4416888f02e61ffc1bc81770bc61f2c090859d0cfe222c4c3839d102d05be44785e306da05bc3f281750742136417a8cdd07321ffc1b5837b06fa06dc428882d0f960c4c42082a7135e222c33f83d1130e205a1d0c88d073f17f4447439d89ce0f420b7c36d111e17f4446816f0de2222a0b7c88f102e05bc1c6c60510c105be44785fd111a0db40f5855d111627d4437838d0fca0d4404c82e70c9619a45eb816e873703cc500438d911e222c2fe888d06da0bd43ff835d00f608ac43c882d06f6163c1cb828b07f50db6447834b8c06222217ac4ff06fe))))) (q (q (q (ReplayFast.packedGroup 6 0x11840f288ad058e10b4188858702da31942fe852c84a3006406b8251105e05cc41a86051049094612880d7092204aa128c01911262254128860510c5094600c889506ee13cc5a98883179603bc43d858f0bf61be43488caf099221c44fa8890849f181440340d781ae182c127835b0d620b1c06b84610bb60adc2f6858701aa2dac2fe827c849f035c2fe8868839700642fe8894839317f441a41838bfa226206bc1830396035a0c1c183043e035a0c1c24f0306035c23586f116a6332c5e5849f012a03bc2ae860510ee207c443834909920722127c0190c02035a10fc6051135072e30288348307035c06fc6051131035e0c181cb01ae037c41981830396035c06f835b0d62087c46488d10b1e146a10fc35b0d62215c113887e83e7006444940df858e0d6c4fa86b101be1fc427985e302ee209c414882b10460f9c2648352820f006441740df97960d6c3588ccb093e0e742ae80ef012a0adc06f844f0fdd037e0bb835b0d6211842ed8bcb16d2037c2f3817b1996127c071834706d60e744fa82c709e6178c263810709260bac01484351099041e40982271019035e06b821f03e620cc0c181cb01ae087c0f9835b0d622014083843d1706215a0f9c4910755041e2c7890e81af072c10f88970dc6017c5d580d701aa20c407f8107058e0adc17a832107220e640f9867d04b1087e0e5818306b6006441788010d62214c113887a8397060c0e5821f08d6219a10fcc97051e0a8406a87f701ae209442e83f716b5072e0c1886716a61fdc1bc817709e6217c412885b05d621720c1c89b003221a41ad86b1058e060c5b4860f0e06197415b895d0032054c0e58028843b006444a41c98cce1ae465741bb849e0c4c58240cd815203342be82648353030441e419d86360e6200cc0190be902360bb81c8803300642914023910a13bc42a40198046006417340238046249c0d484510212068c4fa89ef03760872011c56d0033148c2fa801908a20fec4fa80228033087c1ad86b1033a01ec0bd82b708a2126c2738b69093e1034665839d0a6a0c842e8862d002a02342a98d5900320d341b5837f0c06115442c8177064d087e2fa821f08a20adc2a9824f94120a6c19a824e843f157c01183fb04a211441ae86b10abe087c058834d1276126c1ff89ef041e02640ba81bb08aa0ba42ed860310b20a9c1b7897905750946281845104a2157c303802306ba0fec1748d35085a00a2128c50304a2181a263c86b044e212a128c45106ba157c01182b707f609445b482c706421ac42db802884a3157c12889df0c0621dc3f6881f098e220210ec9df0c0621dc4038835043a22022afc4510a0627d4303443d887a20ca2adc067029514f60eb88148967209425987f68a530a742d8419b8ba61b5c0cd450782662ebc00f4327854e083c0eb81e913e20c9a21ac34d0869131e263853c898b0dd4283421d898a087228dc2a712e102161c080848a0b0dbc2bd44b78ae215aa250c4f3195911ee265847a86cf0d744a841a9856e06a2011c1530045093e1b3894482ff05fc12740198bd20062249c35b1796332c49d80ef012a127c358882b0aba2dfc427444f8fe61fc45bf87f4886b083c14682e0883b0d340eb8b7285730ae411442e1854e0b8220bc5471b190fde43e858f10610eb604c82a7083903ee15380fa87170d8c189895080db01b448841818302156a1a0c56310d90b2668a899283bb0df46c4404b8ab2012c16e41bf886a127404f856a835306a42b281bf03b905160a28198839312842aa41bf837e146c0df863508c2140c28282c90f9e19dc0dd849307ee1e7424f83990b4e31e2094c129178906fe0df81c9004615fc1a041dd83ba0fea164c603114507760ee8357059211442b281a908c205340ee83ad0246140c1c543ad85f2113c011867708c2140c249814d13ea2e8409388c683bb183429484b70c1a077401141a98186105c0d482e708a206ec1f983ad021227ba173c56508a906a620b856508a20fcc1d681090c0609443f6881f05ce06a432244178bea105c2c883fe882f21cc2af84168b2327d4228457f93ea113a0eec93703b915ee107828d16f910f6060887e855318c445f4179887a0aa40bc45658aca15b63018848806327d4018456b886a16ca2b2c5650fb617d22b2c56500460fea2b2c4510abf0d8c39385228a7b14f4173455586ea2c6229fc205168514be03a814a88cb15ec2e2856c86a710ec360846480130d4c004421589e60852295c3790b0913961a6820f09c9114e229847c8933083c24c4355865618da15dc6170cfe26ba0e9c4f30a56049c0e9415d81e605741aa82ba84d30ddc134452d91de07a447a435586aa18fa15ec121141503ee07d86230579141e46986711a8113be2328cff11a513962c784e483cf04a4232868303cd138e32f8628857b0d3c15e441d869e259c4c543d793162ca407d42f589ce329c5a983d6837310ec20541858f9a06140dc87cf0872052212ec4850b2d06e63e287d30bfa06e417a87d08373138c3e7825d09aa1f4449d835d0de21f4c06a80b1083a1f1c35487bd0b1e2bec0dc8af889c71f4c2fe87cf04ba1f441d482da84bb1f1412e838d8bfa1f4a12ec7cf0fa61f4449d82f504ba1f2406187b90f8e1ef40bb837905d70f9c2c784c90bc610ec55685fa84bb13cc27b88b2830b1f0c30287d2821f) (ReplayFast.packedGroup 6 0x17f43f641018b0e045c0288b9081d7120416680eb162503e607c8abb03fe2ae207cc20b0a7d03de1058205181503be2ab841081cb000c10581ff15c5037e23181ae81930b74155831c8173030421285548047129c6b240098256060c44b80091006037c0b58864801304ac01a87cf0046032407780c3006a1f3c05c800917562154072881b09c61072072c0b91132178c01a87cf1756215407780c300120d3c0728a0310621bbc08782e104c2146a077c0350f9e04ac27e84870a1e002415b812b09aa02e401a87cf01e2161c44b888509ae21cc327881b06b2121c50186b103f220c442a81e918c1039601a87cf02560394011c7e901ae226406180f10045039605c80350f9e00240728885073e21545d580c881cb226401a87cf0172039401485fd0bb62eac44b40e593f604aa01ac0350193060c44b40bf887e111408c4035806a02e606f8864806b00d40618009024602e444c837902a6068c06489a1017e06dc42a85db029a1fa41d48128819303bc0798bcb0fd102fe1ae812b06f60e5c1458009006a030c44c837909b22ea42ae89a1036e1fa43688391012a032440d40b98256017c26c8ba90a6a22641ae85e7056e22140e980f710aa0dec1cb85d1094216ec4d186bf068e19d411a8a01103500d609584fd006a06dc05c4035825613f401a80b98fd212140804035801204ac193834f025613f402f84d9175214d41ae82b7088e282c2ee85d10642047401a8443090a11e2004c12b108a226427d83790012037c43280b910aa060c44b805f0b9202fc44287e901ca030c07887cf01ea069a078c4fd090e165a05fc12b001202e442a80df10ca211426c889906f213ec65386e30f9e03bc0d340b981be219417c8844801321140d1812b00120e1c0de83168013226409588650012017c011400990ca04ac00484fd113217f412e8896804717f444b40099132030c1bc84fb108a068c17c88550db2176c0c188970b92221401184a10d7e187436186910df605e42fd80090f9e05340db87e90f3a2ef2004c43b108a0be442a889909f6178c0bb812b0e6e2f3c5d387e906fa13344188caf06a6112411380b9017e163407c80f104f60022193c9fb11090c5e6898bcf0f9d0bf626c8588833b36240ce42e988e20fc425f40d981ea036216bc2d7020d08b61a8866b04590b5e14c812a8573192c32486690cc20ae2163c2d7058d0b9e21b85b285af12f40bd84ab04e20a5414c89a3000a15743188ccd13ba104c12a8065019d0b1e1be832f072d08a619f800705ad01761ad89f500ba010c16384eb15fa0c6a02ecbcb13ea0d6c27383bf00ba08a466c8c27199627540a8831b0cfa0dec66e85a707c908a6188817280870d6c27383bf0dc61b2c02189d5130219f406b850f09fa030a0b9c1cb03e605cc083893b025505ce0e581f3199602545e580ef09ce0ad408582a70062097c1e8812a80630d34107828d03ae2664114401182e600c400882e8806305cc06180d705ce00c4174c21d0bfa07ca173c1730255061629b85b2803300640c242458032091215dc0190e5d0ad600c8852855b006443842a1803210c2148c019085d0a3e00c888284cb0064400425f8032206212cc0190fcd095e00c887a845f00643e64223844630b2112c07500ce0f7a111c1ff18b9086612c82188443121412b41718bd217ac013413d8522219209cc53b10d504ce14582210446089458840ff822e112a049c4db07d1020603886f680ff035c0618139054208ba03cc4db01ae2c34061402f826e280c06b80c302e2097c049813706da325c06b80c305d20b1c1b2813d03f213841dd81e3010200bc14d8a0906660cd412580a10266141c03f80d500f102065e58ccb01fe02841d080810905097e06b8489018504f61b286b0812704dc1b680d701860ba42448457027a03fc00f80d5012504f61568365192a066409e825e83cb0064417889510021bfc43d413781ae030c09b8171890e13f4080413783ca0064273842b1121035e09b80d7123605c409b8bcf03c905c6084813682cb1244328413b82ca211a09bc13709b6035c09d807b06b60df436886e30d62280c1ca80ff02e20404258865102f6125c49785a3068e1a7c15a8cc5039d094624882da843f087c2fe8250843f21a4305889a8277118409d85db026e0c5c10f42598c16219210fc49118fd04ee09d85fd0c1621a209dc0d7026e04ec10f82518c0a219a10fc21f120908664898605120104ee1c084db02f60da45a98bcb184e2da424f80ff0a6a1744159818b0426086424b801f0756184c09d413781ae181c03d812b8032224206bc12b179e035c410812b179e035c09b81658bfa212209bc137025605cc5e780d7108e1fcc4248bab106e089c41e413782562f3c06b88390c0a2122095c0d70396006408581091125042e00c884281af04ac09b825901ae05cc173810b11da1814473413784ca118406b825104b204dc0b982bb0bda0adc2ed812b05ce042c2c388f911e6236c47b8ab509c904ae06b8259026e05cc23082510bb60aec26d84ff0bda0adc223858705ce0594638812b051d0bd635981b105430ca42d1416589b605cc27f82a1025704ac0b286b303620ca402984370b450b9e26d84ff0d1e0bf464a42bb81ae094412c81370bda0adc67584610bb6161c2488c8c84cb182c1284259803209442f680d7056e)) (q (ReplayFast.packedGroup 6 0x2d43f7881310121bfc40f40b5806210e4171803103d6169401984fd018613fc14c80b50fe21fe43fd87fd100e070c2c789e0816b00c41288019006613f4061829b05320a2c05b80b50da227540a88216816f00c427e80c3105614ac41a40b5841e269c32986570c8e19bc09c8341074a09a43f6409190561f6441380d9101100ce0198031006e094421c829b053214440a48d450982136c061809110561f6441488271066202421d817509e202da048c0c30062144426d84ab02ce006414580b50122034c09181b70fd61f843ef87e3011b10ec04640d38ffa20143fc87d501b21fba048c03106fe0cdc50385810eea024426982f902020e3c17640b5818600c428884db003208bc083837f066e281c2c080d3016a134c17c818f80a2161c5bb410781621ff440287f90ff61f544de81070bc213c40c78b08845f269c09186530caa191c30e834109420852019c0330061076e00d89dd03b508b60a6801b1a7211da113c2550dda063433d421780f21b8c02f84eb130209bc1698d48842b21dc40f87ed106a0a1c44d40c189e205dc2aa80c1098a194c32b86390cde10842824095844e00c44348095042a085c2fe822d10cd085610f8031044e025410a87c3091a08b61238008845310cc26e4215812a08a43ee803109fa030c27f87f709d2048c0db815d0cee20e204ac227006212bc04a8009086e085442f821f0aea02cc4df8512842b0024113803109fa030c43482150f86035c3ee85fd07ae219c49b8838844f08b41138008845b002442d8031045a217c10a822e845b00c411487dd09a208b4117c2510f8508b601884ff0fee21a41bc84fd01860ebc41c8677043d08a643485fd1996219a113c031044e217c245821c844f00c427e80c3042a1f0c10f80d70de202c210ec2db0061085e42f8031042a12443e14215806213f40618869087613fc3fb83790bc605dc42e84e9024616140db8cad0fba002435f86c50c3a196c37d85330bf6087c210846b0c72132442d421182be143a0fec1fd00610816128803083fb094400441f99a8a00220f9c513006104f609e882483870ddc0e141c189ea07020bccce902f102e627c80b883e306dc15e408d89f202320f4c213092d03ae27e80ea828b0d840a241af89be06ba031c19100c50796198822883970bf4018418f8992063a0e1c4f105d507060bb8352837710f4402403f99b200fc1844153886600c201ac1530069010e2308035808606e41ad8b6d0069010e06181b900220b7c0a681bb0246136c2ed85fd001210f45e28bbd085611ac3ce83a9008506ee00882df029a030c0dc81230022002403d80d50bb62cca0dcc7d30372006400884db0f72002403d826b0f7a1f1c11380c2837306ec0dc88b8837700243e08019002201ec3548c9706b60dec1cb828b0f761f4c24c87bc8373006445a89f509d903d607a87f7036e1f7209fc31f027e0c720dac371177506be2e084408323136401841799b2e363413f4173830a0eea019c4d7006505b627f803082bf1214018412b861e00c2044c3850d2600c203ec0750ded00c6303808906f601f4186803106c20e5203ec60700fa00c4004821d0bfa07cc27383d106f604aa0a3c361046d04ae02e8958824b106c5fb411f82860c54565411d8af20b9a085c2a3018e0a92084c32f0ade3362083c54f0ff103d60de81c30fa903ce041806b07b902de2f083e70c760cf203ec1730063072c0188607016e0be403e40b78c0e0f04004407d8c0e096410e80090bfa07cc1ae810b13ea0ab403e825f01621a0404c856680fb01f4044c1cb006101f605b81c106f601f41888088816f181c0e580b701e60c3401840f383e602dc1bf8259021604ac4fa8031055a0c44268822f01e603d40f88cdd04be0a2c0d781d7032903d607989f5055a13441a781910c92198407a828f07aa280412f40f581e627d415684d1069e064432486610c8a19b40dc8977057e057c0618325064624ec0fe8207028e099c08340b786fe02260e5895903e500c60f98031001208bc30381bb13ea08bc12f80890716042418980b1035e0ad408381e9163a2ec4593408984be27d415682b5021605cc1a68259035e075c1d6828f09be2ea42ae8b730cf219a45eb893b020d00c630381f303ca00244fa803102da19dc14782bb056a0ab413284c900220dfc12c821d01ea0dcc0fc825f016202641a883a50c8a192c31086f50d7a199410a80c304ae282c0bc83e709ee057c08e8125023e17ec0da858f0b1602dc08382d706ce08144fc855d080209ec1088088840b0b4c1068b0083f30dfc0be82b505360ec42bb85c712760e4c1cc85c3020e085c16980270a3e07a43c18541171105b600481e5006227d415a82ad02e6042c12c82a701e60d3c268894d13cd00c64fa835d02a62db40f8816d056a041c12f8173021606bc12c82a701e600c20f8c39d0a1a01f20b6c67706ba2db44fa82b5055a041c132828f00220dfc28684c904b202c46c4839504be03d404c828b02da083c11681e90aba2bfc16989f883cb054c00481a30c0e07cc1ae81e500fa2db41ce8b6902e610345e5879d002a0b546bd81f1136d079649d81a303c9050614b8ce6827f0e0c23a81b1027e05020e9c51d143903160b880c4826704cc47f4195869a0ae40ca41af855a026412c41a787f21b9c36382a08253179c10c410f8fd6) (q (ReplayFast.packedGroup 6 0x17f41bd80b710e901e60188079017221b203cc07910962eac188809510e901e603c88750bfa21da03cc03101e201e406180fb0fbd040e43b80d710b600c40b585fd10e9035e3028876819700cc22d8a06812f03c4018408d811a025c06140b786ba06ac1cb4097903e00c427e85fd03f22072046c097101e023440580b7102a0be4065880d06fa0dfc40481e70fdd032e046880b0356362205dc033072d02de04b880f011a202c33b80b6812f181440f408d812e1eec06b87d70062023440e8bab101a03ec40a80b98012123416d4097816e00c402f881f012e1f5c004846b0da21b8c0838c270326275433e8512812f00c40ae85fd0fde05ac40e40958326060a049c0970be1023e0198399062224ec07880d50bb62bea045c4d908e500be5e7802e80ff00cc5d94059892205dc24887d3090a061402c860511550166248801908d624dc248801908c20614245810702ee1c9c37885751a8a0cac19480b3026a13fc19085dd1b0216a42d985a104e6076c2ea830b0455012e02583ba80af00c402b8bcf003221dc44086e30222221c26483e70022201c26d82f910b2048402c806589fa084202cc0c3029a176c4e681c080af019417c805700fe00440458031179e006426d85fd10ea201442b803502422d3c2138058811722042fe887f00ff1e740d5839880af0194004803307321e7403f80570086220202bc03100660e643ce86e50dc6044400884db07ce015c44d8807110e21642f084cf038209dc06140578b1e015a03fc86b0a4e21da032c07b001101661f380b9039220ca029c031179e006402981bd0062016404a8bd080a700dc12787f6806f00c401b843300a500de0088037006204dc26d807e806f00c401b8093020607641b086cb00ca022c05d808f0196031c1d0810d0d662e94085410d80ca01cc085cbe317ba080456540cb811e02ec0458037012604341b086cb0022061c5f1408f8176022c01b8093021a07641b086cb09b600440bd813d030e06c42d180af0a42319c349808f0672119a05dc03703b207da045c0370126043408181d906c21b2c27f80110116032c14e80a1028604fc01b83610d96024c0818011021a076404580cb053a04f414580650335022e008810a806f047c0b08037002200c404580a5184e11340a7408b8062019426d811f02c200dc008808b062a066c49781b10bbe0abc0d980bb1a0632520cdcd49047a2f8a08fc20d023d061e14985df0c35047e01b8011006201940c38365023d061e0188065006e004414983a7089a160c3188acc82c300c42cd8ccb006e004422685830c620c7c5f7414f854a0aa20a1c4db06720cc40c38c94806f00c4008813d02860a4c27f8065074e136c145819b063e053c01b85871866081c579414f8b0618c41a24143827a00c403284db003200440a185a302c2065c18f813d0062136c0cd8011041e0a7413889b6828704f401881b109b613fc00881b30c3615a40a18c950b6a0a7449789d5062a053c4c1848118cd06c626d84ff05e9058603380111996041c10c406780a600c2032c06500ce0584343868e80cb13fc35981b100ca0ca43b5420f95d6056c5c5413d806204f43788011043d04f61b28143002204dc09e80c705460c7463384850bb631aa09ec011018e0e2409e86f1043d07de008831c81fb135c07e41f589aa00c20f5c4d70959070e20f841916750326064831e82bb06dc09184f502b906b61e48d97060506ae0198008834f136c018419380660e620c2c0190f9e27d40bbc38d0fa105d6109838103ee064a02ac29506fa084c1ac870100aa0b1c4c78cb704960bbc58b411b851a046a0b7c3291ae104b620c841b16c1046e0eb8002820f10e401840cb819606b408d85208203117428a40f381ae030a055c0ab0395038e2df85d6808f011c1ef40038006307a069c4910061000e0018059806210e4004400381a600c4242800300b22d141228c1b1b2e1ca202cc05901c6306a02cc0d30e5204b46108ad100b2000a071c0d30e52036601884851b2d034e018848500020f6460c84910006130c0d38b0e80b3106414886af00b103060c28cc28123024441940b5816a034c0db810e816b085402e812303ea194c32a86470c3a12841a040578bfa20ca021c5fd10fd00ce01882990516094401984af09d213f427f80c3008627d406c8057016a2204403883511361f4c13e888706ea178409181ab0876132c32980c10d22216423d82f91091015e21c8229076a122c02b80f307c902d606c804313ea00c401984ff05320a2c05a40d9808627d414d80b7903a02362fe881e808700c401984fd018613fc274825105360a6400c80430fde204c404881f024615541ba86588087010c0188251003200cc27e80c309fe10e414c828b00ba048c289848b011a02d62fe883310fe06ec24c408d806213f4061888110ee20d444d808d110d017640285fd100d010e0188251006613f406184ff09d210e414d8299051607ac2d280b50a26122c05b80430fe21fe43fd87fd100e163c0e1817514c61f543ce805c808700640918177008620ac4148827106a10ec26484a107ce178c3604043836e00c40f5820f0086221c3f681e70da2216407183fc808700c40f5816f0fc21b4402180e307fa213205bc03109fa030c27f87ef1022204c404881f102a05dc0e140b5806200cc27f829b0532) (ReplayFast.packedGroup 6 0x2332022c0c712320f140b88494803f007c013c3cb0205007e0a180270a320f0c1e3801f031a00ae06b84af02a6058200fc41502a60284074847d0252094c02280a500560fb40f181e101a6007c16081d501da0336179817f0639009e0508153028604dc013853901d211f4052815f19c6036c0aa89a5059e03344ee415582020474004413781420fac649818d026d050e08183d30796057c6cb89b102a604040118142820308fc11e80e881d7009c14f81e08167041c0b2407f926e087a033c06715a60834001406784160824575404382aa056a01ac46d029900c6062821c80232204008803502da041c05f81910d550046083803101d600d410e80330256047c07d837f002211bc6c48042806300d4083816b006604ac08f80f106fe00440fa8d89008600c42ed40438b0e322201ac107040a00d400c80a10216081401a801901420874083818500ce1aac45880b3017d00d63fd80350de6181442e807f13ea010a033c205006a227400c88b3030a17f421d88a1116e102c49b88a6806b00d4102801908d604f40804035820e019c0b5804d00690506047821e824f05041428c11065a02bc0cc40fd8246049c07e415582b20554560415b958a056c5b8419380ae061e235821e809f013c3bd85d68307107c5ae41758832108c5af40d981aa2e345968b95048a2e4c1018b9701b22e1a0a4c107021904e60dd860b0965048614e84b88237105c34283e281ef03dc0c140f381de087a055c5db0a82175c2df8300812f02840784011802218143fd885d023e010a047c0ab029100460d180110012015c3f0816b0066010c0c883d102ea017c1ae808d013201fc0db8b6d07320064414831302c6023c08d81a880ff1f84021819107a2023409c86450c92327c330892b00fe213409084070032025c061407f806601fc3728019073620f2008c427034e042c00840bb834e0442026c1a702150046213804d003200240b58011006b0d6c05d837b0ff600d4426404d809a03ca0c1c23915a905fe1bf814c81a3008c06b406f80de03420bbc0330ad505d64fa83d1016105ae302885c82cf1fb40db880682cb00cc2d84135826a02fa0b0c0a1017d05761fc8056829f11a457b40fd919217f446540b38aea114c05940f581ea1752065c2550ab2028c07e403985421b1c01c4031819600c2047c08f0061022e045803081fb03f4018414999b600c202cc0590061050e1138030826b04d4018413f844200c201ac035006104f60dc8030826f19ec01841298dda00c208ec11d006101360268030823f05ac0184023804600c2089c1650061044613b8030821b0524018410b969e00c2082c6a30061040e328803081f7281c018405f80be00c2078cd79006103be378803081d717e401840e99a8600c2073cd450061035e66f8030818f13f401840c5891600c205fc5110061029628580308143135c01840958062151426b845f01de009a039cd8d1b2e0a0a017c1eb006100965df8bc3048a2cca00ac0310dc60c34028401382ce00c2007c03109b60d9464a8031004a00541b28213001e0e0425d83a2801f00c40178a03063e031c00780151a72004c6ac80310a9200bc64b807100310096018802f14060c7c063800f002a34e41b2876b002605ec19f83391466009418280a1015202946ac80190ef2025200ac031005e00541ed8a03002607b418a800f09160182007c03106ca136c64a8031002600bc007800b00ee01cc1ed80bf0902096a007c031001e0e8a012c213077a0d1c00380d6801f00c40098a03005e0d940bd800f002e1114074810501ce031401240d785e20862062c03109fa15242a5847e804b084c6ac8381031605d406281290ae60a5c012407180e2030a009c0131406087a066cb2b006100f603586f6802b00c41b28b2a8027004c00a8031018e0334018803d005e086c041848500d6074412d40cd806200bc5018319019a006406380c301730534024c5db00e100560668049002a00c424582ff0062122c1b284db02f60f7c2848b4b093e10140cf401580620124017801314060c6406680c7002a01862ed8c7e802b00c427e85e7005e136c0bd83e105fe0b344fe82e9002a33ca024c031005e004c5018319009206244db4049806200bc0098a030632033400c8365018e136c03085190a860f0c0a68049079e122c190819f0f2e24cc1414049836a01244db40718ac22ef2030c03100e200bc0098a030632033400c85e7018e136c05c84fd078a0184247817f1301018601884fd0bce136c0bd8465087e06bc1fa84bf004e0fbc03040b9806200bc032c14d00c901c6018802f0916121467180171301004e0388c27006201c401780b914060c7c1c8801281732f2c038c03106ca136c0388c9481030a04040827e816f07ec2984071806201c4052859a80e300c40178a03063e004c14b8a03043101960328aee802700c41b284db033e02840bd82130702062c017828104fe004c1838301067e0ac40ba811300e203ac57b40958c3e27a203cc5b1038e0f7a032c6a517d9015e43b80651076035c42d80570fbe040c3fc80310bfa21d400486770de200cc43688110dca0d4442581f100320c4c0c9406580ca035c42d406580f2006403281030ff221dc172809480cb040c3fc803100f200640db87df09b6019408187f9006201e400c81b70fbe21dc01a80959096)))) (q (q (ReplayFast.packedGroup 6 0x4cc0464017806e069c00082050592052c69c805b02de245200ac0bb004a002c00180370002041c1028297002a005c18f801f04e600ac0e980ab03be006c04189b68057071406f401780020a5c012800b030e00dc0d38107040a0d843b58017005600be0a5802d9a722452015c2ab000209240a0401786c205ec00b8145008e02ba00bc00d003a04ba00ac0bb004a002c0018187006e00040838205131e34544548271059234bc06f802b03a6005418f82c305961164169804b07bd00560008107040a34f43bb80e302320314254400b80020e040124003801602ec0c38001020e081400a8297125e00b400b80c508b2000c18f81ed01be02ac08d801e802f061c0008015052e24bc0d38017001608142cf402d8002005414b80170176081401b855b005a061c49781a7002e002c10280c50b3d00b608383e2802b041c0f98001017600940f68187002a041c24e81a702f60814062802d01be02ac18f81e906c20d2a016c187001600a408382248053041c0b94025818608140c38019006e00e200ac0010176030c1028187003200dc00a8025063a0122012c1a703da07a41404015840a0b2400d806d1a72049a009c0c3173e048c02e4003840a000a002c0c3040a00e2001c31d00c1000610e81070026005414e802d0b621684009801505260a7401481070b6626ec00183d307b208140008037118a00942928011017a001402284b50a2e057420d8b20805300940838013002a0a742d982930052149428c807904aa1ca2014c107002600540904025820e004c00a829d0b621514090401581e6004e000811f040a041c019837f033a2f6406180f103ea362401b84c10256015c2868019011a04ec0178051021e02641eb853d03290006014803300020524009801519b9004e0148149043a0004019801306b60e5c00ac37b0455004e01980c5040a08ac3728117031d000601480330732041c1028001002604f4026835b01860e5c1bd80cd0bb603f406a803b04fa2cca009c21d002602840af8024802700040148033020e081408580c30026059c00a86e50bb6053401dc0d50bfa03f40dd8b32802b00a410e80330732031410281170636161c08380330732081400a80d8804b00a40098001018608740198399018a0814012831b06f6282401780b4804b00a40098001018608740198399018a035410283570dca36242ed814d066a009408a82cf01fa092c0178bb8804b08140a685db0186041c02183d301fa0092000c02900660e6406a8107040a06440778cdd13ea017c085837b019a00640b1831b0bb60b4c02180b30bee0004061856103fe2eda014c21d018a081401480f5043e11ac5e5840d00a6260a014c03f01aa0044083821f032203bc085829d0076053c014403f81e60a4a01dcbe51672107c5f44039863a02e2017c08d051a0242015c199081e0c7c1aa40278702338c672817906760922011c2d10395007e008801f18e605d463d401f825a060c63a401383fa0612003c063043d00160818013003e008c0a98005035600141db80c5002600240b289f5023a05dc2e5825508be0eca002c009012e0edc0098113003e00440028007136e028c06780a501ee039418e831f06c2106c07c80d501c2154413685b0800f009c0028097076e031400981130142038422f80950d12005c2d9829d007e02a4120862b0b9603d40648d48800b025c1db80c504aa06242bc835f019600140378007012a073408e400782be001451780ef0af20044089801f0b5a0a5c64b813901ea2d9459d8419167d00162bc80070026007c280815f022600ac2d680eb046200142a68c970bb603d469f8640805703bc00980e101aa00ac09c809c805715e405081cd0269009e2d48575043d00160098113014205f40bd84bd000a03d42ae891f082208f40b4402382a60f7a009c153014203c4089813f0012004c0a980bd0056008c14e8c9701ea009c57b8028804f044c0a98013027e002405e802b00460a7464b80f50af2004400f8027020203a403380690d0d009e0898153002604fc00480bd0056008c14e8c9701ea15e4008801f00820f64119810513fe019a011c11302a6004c09f8009017a0fcc0f98023096e04741ec85f7004d00ae1f98165006617dc0f9811d096e0f64013c2c5000200e425a402381661a5c294401382a6028408580130112044c0a984c30d0a0ee40684013822622a401381ab0226009c01183d91292156c0098153003e00ac01d8687046601fc1528243005d01fe008807f0b5209d40558c7718fa106c5b1407f813e16942a681cf169a176a015c02307b200aa011c01f004e004c089815307ba129411983b7044603740e681048027054c0f980270356044c0a9802707b201fc18e831f0026008a03fc4bd013604a2009c2ab0702004c6544023804e044c1ec815307e60a9401180d703262312033c5ef0bca106c0d24027837e002200fc027003e00aa022c1ff18a5007e0048205016e007a01cc03903fe0824629401f8012029c022815300ce0a7400f83e5076e102407085a8803f029c0048205003e057c6cb807f136d019e0048205014e007c033807f80fe0c7a05bc06b0d0d029e004815302ca00cc2a181bf0971011602281530142029c23e80be814f15e400440a3849a02da022c3cd003e02840a980a701460f2c1db8403008a365c4da40a581ea) (q (ReplayFast.packedGroup 4 0x444007c001070208146cb800f059201f40e781ac801f365c0008381040a037c69e854701c500360018205030e006401b800d02be021c01a8070801b000c6be800f001a00dc0d38001020e0814454806b0ed60cb4144810b0079003e001820506520034035876a801b08140c38019006e02ec032400b834e002c0888024801700040d38003001a002c0888d9719ca1bdc042400d8016000c000820500ea0f1c03b83c500e600941c080ab01bd002e0018187034e0004102831d0702002c03b83c503d20202005c205063a0c7c1b080010006061c01b81a702220e0400b80268007061c10280bb0016000c00a800f063e0d843b5801b020e069c0a38459001a00a41ef401b840a003c18f8361002a000405d800b004a069c001876b006e34bc0ab8107093a30440c0817101820f7a00bc1a70592006c0a58d3905ee09fc00e81a1042602ba007c001020e005424e80bb0016000c00b800f06d2087a007c001040a002c01280370056007c0078187034e00bc18282b30116087a00fc03702f60d8411d8d39045a079430840178002041c00a849d017600940e98d8101c605c400b836102620b6200bc0010176041c00a849d1b022da407185d703a600940058003040a061c00c817b001e077c02785af002e34f413c818b003e05440cb8020803f) (ReplayFast.packedGroup 3 0x237c697827e800f17c404984a306350016000893b0007087c0008205000a0c7418f80030022041c2f3819101de023c49b802306c6165424e81ef01620424214826d01ce05b407a81f3001a0f4c05240058016000c083820501ea07cc06280ff00060814083810d01ea00440008005029a0b24007800d0b26165400340058006081408381f300b2043407a8001000a0e0413187770a92023c009400d8686070c0928b3e801705b4073821e8007000c102800d063e0d84000800b052e061c0d389d680070814006831d063e0aac1b0800100160a5c0018187006e069c05d8ce319ca0924016852e801b000c01b81a7001a))) (q (ReplayFast.packedGroup 2 0x4001837d00f600cc102800501f6047c1cc81dd033a0bec2c3811700a22e6a002c00b00ae0004001807b006200cc1028007011a0034372811700a200142c38b030132043a006c00100060df401982050339001e0058001000601ec102800680170004001837d00f600cc05880ad042617c4286809300aa) (q (ReplayFast.packedGroup 1 0x40018a0300060814019800500020df40ce4005800600cc3728031000600144fa8587020e2694000807b040a045c04680510276075c5c240058062) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19951 : (runProg 6 (evenMask 217) (s19951,get4 s19951 0) p19951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h52 h60 h64 h72 h80 h84 h100 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u52 (R u20 Z2637 20) 52) 60)
  have u50 := (R u60 (R u52 (R u20 Z2643 20) 52) 60)
  have u56 := (R u60 (R u52 (R u20 Z2646 20) 52) 60)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19951 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4779 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z995 20),Z6368,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1949,(R (R Z7484 u59 59) u80 80),Z1949,Z1949⟩,(R u64 Z3268 64)⟩,⟨⟨(R u100 Z182 100),(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1196,Z6582,Z1196,Z1196⟩,⟨Z2269,(R (R Z7725 u28 28) u59 59),Z2269,Z2269⟩,Z3575⟩,⟨⟨Z488,(R Z5748 u56 56),Z488,Z488⟩,⟨Z1407,Z6905,Z1407,Z1407⟩,(R u109 Z2421 109),Z3886⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6114,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z7207,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2783,Z4336⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4813 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,(R Z6422 u44 44),Z1107,Z1107⟩,⟨Z1993,Z7508,Z1993,Z1993⟩,Z3337⟩,⟨⟨Z281,(R Z4929 u103 103),Z281,Z281⟩,⟨(R Z1251 u72 72),(R (R Z6648 u44 44) u59 59),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u45 Z2312 45),Z3644⟩,⟨⟨Z518,(R Z5972 u80 80),Z518,Z518⟩,⟨(R u29 Z1470 29),Z6973,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2510 113),(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z722,(R Z6162 u59 59),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7300 u44 44) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2839 u103 103) u127 127),Z4616⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4832 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1135,Z6474,Z1135,Z1135⟩,⟨(R u109 Z2115 109),(R Z7537 u59 59),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3433⟩,⟨⟨Z320,(R Z5140 u103 103),Z320,Z320⟩,⟨Z1335,(R Z6762 u59 59),Z1335,Z1335⟩,Z2329,Z3719⟩,⟨⟨Z551,Z6010,Z551,Z551⟩,⟨(R u93 Z1496 93),(R (R Z7080 u59 59) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2612 113),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨Z787,Z6246,Z787,Z787⟩,⟨(R (R Z1789 u36 36) u51 51),Z7373,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,Z2978,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4853 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1164,(R Z6516 u28 28),Z1164,Z1164⟩,⟨Z2189,(R (R Z7615 u44 44) u58 58),Z2189,Z2189⟩,Z3503⟩,⟨⟨(R u1 Z415 1),(R Z5477 u56 56),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1381 u28 28),Z6809,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2362 109),Z3823⟩,⟨⟨Z593,(R Z6058 u28 28),Z593,Z593⟩,⟨(R u93 Z1532 93),(R Z7124 u28 28),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2755 u50 50) u56 56),Z4167⟩,⟨⟨(R Z932 u84 84),(R Z6333 u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z7421 u59 59) u80 80),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u45 (R u29 Z3115 29) 45),(R (R (R Z4760 u8 8) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4799 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 (R u20 Z1002 20) 52),Z6382,(R u52 (R u20 Z1002 20) 52),(R u52 (R u20 Z1002 20) 52)⟩,⟨Z1969,Z7491,Z1969,Z1969⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z218,(R (R Z4889 u8 8) u72 72),Z218,Z218⟩,⟨Z1200,Z6610,Z1200,Z1200⟩,⟨(R u100 Z2277 100),(R (R Z7815 u58 58) u59 59),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3594⟩,⟨⟨Z497,(R (R Z5795 u103 103) u127 127),Z497,Z497⟩,⟨Z1411,(R Z6938 u80 80),Z1411,Z1411⟩,Z2466,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z686,Z6124,Z686,Z686⟩,⟨(R u64 Z1626 64),(R Z7225 u59 59),(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2787,Z4388⟩⟩,⟨⟨⟨Z35,(R (R (R Z4818 u8 8) u72 72) u103 103),Z35,Z35⟩,⟨Z1116,Z6434,Z1116,Z1116⟩,⟨Z2032,(R Z7513 u28 28),Z2032,Z2032⟩,Z3352⟩,⟨⟨Z293,(R Z5004 u103 103),Z293,Z293⟩,⟨(R u29 Z1267 29),(R Z6680 u58 58),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2316 109),Z3665⟩,⟨⟨Z531,Z5980,Z531,Z531⟩,⟨(R u93 Z1484 93),(R Z7029 u59 59),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2514 113),(R (R (R Z4018 u8 8) u72 72) u103 103)⟩,⟨⟨Z748,Z6186,Z748,Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7310,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2887 u116 116) u128 128),(R (R Z4648 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4837 u8 8) u72 72) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R Z6482 u58 58),Z1140,Z1140⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z7543 u58 58),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,Z3454⟩,⟨⟨(R Z325 u8 8),Z5256,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1344,(R Z6780 u80 80),Z1344,Z1344⟩,(R u45 Z2334 45),Z3735⟩,⟨⟨Z559,(R Z6018 u58 58),Z559,Z559⟩,⟨(R u29 Z1502 29),Z7085,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2616 113),(R (R (R Z4048 u8 8) u72 72) u127 127)⟩,⟨⟨Z796,(R Z6284 u58 58),Z796,Z796⟩,⟨(R Z1817 u103 103),(R Z7398 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2991,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4858 u8 8) u72 72) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1172,(R (R Z6524 u28 28) u58 58),Z1172,Z1172⟩,⟨Z2222,(R Z7638 u28 28),Z2222,Z2222⟩,Z3531⟩,⟨⟨(R u65 Z440 65),(R Z5555 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1385 u28 28) u59 59),(R Z6816 u59 59),(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,Z2382,Z3861⟩,⟨⟨Z600,Z6072,Z600,Z600⟩,⟨(R u93 Z1536 93),(R Z7165 u59 59),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2764,Z4194⟩,⟨⟨(R u20 Z941 20),(R (R Z6340 u58 58) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1894,(R Z7430 u80 80),Z1894,Z1894⟩,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4764 u8 8) u56 56) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4804 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),Z6404,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1974,Z7496,Z1974,Z1974⟩,Z3317⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1206 20),(R Z6618 u58 58),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u100 Z2286 100),(R (R Z7846 u58 58) u59 59),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3615⟩,⟨⟨Z504,(R Z5868 u127 127),Z504,Z504⟩,⟨Z1445,(R Z6948 u28 28),Z1445,Z1445⟩,(R (R Z2485 u80 80) u128 128),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z694,Z6132,Z694,Z694⟩,⟨(R Z1653 u80 80),(R (R Z7245 u28 28) u58 58),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R Z2808 u51 51) u56 56),Z4506⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1122,(R Z6452 u28 28),Z1122,Z1122⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R Z7518 u28 28),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,Z3375⟩,⟨⟨(R Z297 u72 72),(R Z5029 u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),(R Z6694 u59 59),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2320 109),Z3690⟩,⟨⟨Z539,(R Z5988 u28 28),Z539,Z539⟩,⟨(R u93 Z1488 93),Z7064,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2519 113),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R Z773 u80 80),Z6202,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1735 u36 36) u50 50),Z7315,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R (R Z2891 u116 116) u128 128),(R Z4679 u56 56)⟩⟩,⟨⟨⟨Z88,(R (R Z4843 u8 8) u72 72),Z88,Z88⟩,⟨Z1145,(R Z6496 u28 28),Z1145,Z1145⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z7567 u28 28),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3460⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5290 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,Z6794,Z1348,Z1348⟩,(R u45 Z2338 45),Z3756⟩,⟨⟨Z563,Z6030,Z563,Z563⟩,⟨(R u29 Z1508 29),(R Z7092 u58 58),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2708 113),Z4066⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6298 u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1851 100),(R Z7402 u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2996 u124 124),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4871 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,(R Z6544 u44 44),Z1180,Z1180⟩,⟨Z2231,(R (R Z7685 u58 58) u59 59),Z2231,Z2231⟩,Z3542⟩,⟨⟨Z466,(R Z5607 u127 127),Z466,Z466⟩,⟨Z1391,(R Z6834 u28 28),Z1391,Z1391⟩,(R u45 Z2393 45),Z3878⟩,⟨⟨Z607,Z6082,Z607,Z607⟩,⟨(R u29 Z1565 29),(R Z7186 u59 59),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2772,Z4206⟩,⟨⟨(R Z983 u84 84),Z6351,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1920 u103 103),(R (R (R Z7442 u28 28) u59 59) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z3205 u128 128),(R (R Z4770 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4808 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z6414,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,Z7502,Z1983,Z1983⟩,Z3325⟩,⟨⟨Z267,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u127 127),Z267,Z267⟩,⟨Z1236,(R Z6634 u44 44),Z1236,Z1236⟩,(R u45 Z2299 45),Z3635⟩,⟨⟨Z509,Z5958,Z509,Z509⟩,⟨(R Z1462 u124 124),(R Z6952 u44 44),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2506 113),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R Z718 u80 80),Z6150,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7285 u59 59),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R Z2835 u127 127),(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4827 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z6462,Z1131,Z1131⟩,⟨(R u100 Z2073 100),(R Z7524 u44 44),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3413⟩,⟨⟨Z314,(R (R Z5035 u103 103) u127 127),Z314,Z314⟩,⟨(R Z1328 u28 28),Z6734,(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u109 Z2324 109),Z3710⟩,⟨⟨Z545,Z5996,Z545,Z545⟩,⟨(R u93 Z1492 93),(R Z7070 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2555 113),(R (R (R Z4034 u8 8) u56 56) u72 72)⟩,⟨⟨Z780,(R Z6226 u59 59),Z780,Z780⟩,⟨(R u100 Z1751 100),(R Z7341 u59 59),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u113 Z2927 113),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4848 u8 8) u72 72) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R Z6504 u28 28),Z1154,Z1154⟩,⟨Z2183,(R Z7575 u58 58),Z2183,Z2183⟩,Z3465⟩,⟨⟨(R Z352 u103 103),Z5455,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,(R Z6799 u44 44),Z1355,Z1355⟩,(R u109 Z2358 109),Z3773⟩,⟨⟨Z570,Z6050,Z570,Z570⟩,⟨(R u93 Z1528 93),(R Z7111 u44 44),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2720 113),Z4142⟩,⟨⟨Z926,(R Z6314 u80 80),Z926,Z926⟩,⟨(R u100 Z1859 100),(R (R Z7408 u58 58) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z3047 u124 124) u127 127),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4877 u8 8) u72 72) u103 103),Z139,Z139⟩,⟨Z1187,(R Z6560 u58 58),Z1187,Z1187⟩,⟨Z2238,(R (R Z7705 u28 28) u44 44),Z2238,Z2238⟩,Z3568⟩,⟨⟨Z477,(R Z5737 u127 127),Z477,Z477⟩,⟨Z1395,Z6897,Z1395,Z1395⟩,(R u45 Z2397 45),Z3882⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z6095 u59 59),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1569 29),(R (R Z7200 u59 59) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2776,Z4314⟩,⟨⟨Z988,Z6362,Z988,Z988⟩,⟨Z1937,(R (R Z7459 u59 59) u80 80),Z1937,Z1937⟩,Z3209,(R (R Z4775 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 (R u20 Z996 20) 52),Z6370,(R u52 (R u20 Z996 20) 52),(R u52 (R u20 Z996 20) 52)⟩,⟨Z1957,(R (R (R Z7486 u58 58) u59 59) u80 80),Z1957,Z1957⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4884 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1197,Z6586,Z1197,Z1197⟩,⟨(R u100 Z2270 100),(R Z7761 u59 59),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3578⟩,⟨⟨Z491,(R (R Z5749 u56 56) u127 127),Z491,Z491⟩,⟨Z1408,(R Z6914 u58 58),Z1408,Z1408⟩,Z2435,Z3892⟩,⟨⟨Z671,Z6118,Z671,Z671⟩,⟨(R u93 Z1591 93),(R Z7208 u44 44),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2784,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4814 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z6424 u44 44),Z1108,Z1108⟩,⟨Z1996,(R Z7509 u58 58),Z1996,Z1996⟩,Z3339⟩,⟨⟨Z283,(R Z4936 u127 127),Z283,Z283⟩,⟨(R (R Z1252 u72 72) u84 84),Z6674,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,(R u109 Z2313 109),Z3645⟩,⟨⟨Z519,Z5974,Z519,Z519⟩,⟨(R u29 Z1473 29),(R Z6979 u58 58),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2511 113),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z724,Z6170,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7305 u59 59) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2869,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4833 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1137,Z6476,Z1137,Z1137⟩,⟨(R u109 Z2121 109),(R Z7539 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3434⟩,⟨⟨(R Z321 u8 8),(R Z5157 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1336,(R Z6768 u28 28),Z1336,Z1336⟩,(R u45 Z2330 45),Z3722⟩,⟨⟨Z555,Z6012,Z555,Z555⟩,⟨(R u93 Z1497 93),Z7082,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2613 113),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z789,(R Z6250 u28 28),Z789,Z789⟩,⟨(R u100 Z1799 100),(R Z7375 u59 59),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2979,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4854 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1165,(R Z6517 u28 28),Z1165,Z1165⟩,⟨(R Z2211 u44 44),(R Z7625 u59 59),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3505⟩,⟨⟨(R u1 Z420 1),(R Z5493 u127 127),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1382 u28 28) u59 59),Z6810,(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,(R u109 Z2363 109),Z3830⟩,⟨⟨Z594,(R Z6060 u28 28),Z594,Z594⟩,⟨(R u93 Z1533 93),(R (R Z7126 u28 28) u59 59),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2757 u50 50) u56 56),Z4168⟩,⟨⟨(R Z933 u84 84),(R Z6334 u80 80),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z7423 u28 28) u80 80),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4761 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4800 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z1005 20) 52),Z6386,(R u52 (R u20 Z1005 20) 52),(R u52 (R u20 Z1005 20) 52)⟩,⟨Z1971,Z7492,Z1971,Z1971⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,Z6612,Z1201,Z1201⟩,⟨(R u100 Z2279 100),(R (R Z7825 u44 44) u59 59),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3595⟩,⟨⟨Z498,(R Z5807 u56 56),Z498,Z498⟩,⟨Z1412,(R (R Z6944 u59 59) u80 80),Z1412,Z1412⟩,(R Z2482 u128 128),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z688,(R Z6126 u28 28),Z688,Z688⟩,⟨(R Z1627 u28 28),(R Z7227 u28 28),(R Z1627 u28 28),(R Z1627 u28 28)⟩,Z2801,Z4416⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4819 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,Z6436,Z1118,Z1118⟩,⟨(R (R Z2051 u36 36) u56 56),(R Z7514 u28 28),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,Z3359⟩,⟨⟨(R Z294 u72 72),Z5006,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),(R Z6682 u59 59),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2317 109),Z3675⟩,⟨⟨Z533,Z5982,Z533,Z533⟩,⟨(R u93 Z1485 93),Z7039,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2515 113),(R (R (R Z4020 u8 8) u72 72) u103 103)⟩,⟨⟨Z750,(R Z6192 u28 28),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7311,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2888 u116 116) u128 128),Z4651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4840 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,(R Z6484 u58 58),Z1142,Z1142⟩,⟨(R Z2158 u44 44),(R Z7544 u59 59),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3455⟩,⟨⟨Z340,(R Z5257 u127 127),Z340,Z340⟩,⟨Z1345,(R (R Z6782 u28 28) u80 80),Z1345,Z1345⟩,(R u45 Z2335 45),Z3737⟩,⟨⟨Z560,(R Z6020 u58 58),Z560,Z560⟩,⟨(R u29 Z1503 29),Z7087,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2617 113),Z4052⟩,⟨⟨(R Z803 u8 8),(R Z6286 u59 59),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u100 Z1846 100),(R Z7399 u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2993 u124 124),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1175,(R (R Z6528 u28 28) u59 59),Z1175,Z1175⟩,⟨Z2223,(R (R Z7641 u28 28) u59 59),Z2223,Z2223⟩,Z3533⟩,⟨⟨(R u65 Z446 65),(R (R Z5562 u56 56) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R Z6818 u28 28),Z1388,Z1388⟩,(R u45 Z2383 45),Z3866⟩,⟨⟨Z601,(R Z6073 u44 44),Z601,Z601⟩,⟨Z1553,(R (R Z7170 u58 58) u59 59),Z1553,Z1553⟩,Z2769,Z4196⟩,⟨⟨(R Z962 u51 51),(R (R Z6342 u59 59) u80 80),(R Z962 u51 51),(R Z962 u51 51)⟩,⟨(R u109 Z1905 109),(R (R Z7432 u59 59) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4766 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),(R Z6406 u28 28),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,(R Z7498 u58 58),Z1975,Z1975⟩,Z3319⟩,⟨⟨Z244,(R (R Z4896 u8 8) u72 72),Z244,Z244⟩,⟨(R u20 Z1212 20),(R Z6620 u58 58),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R Z2291 u124 124),Z3620⟩,⟨⟨Z506,(R (R Z5871 u56 56) u127 127),Z506,Z506⟩,⟨Z1451,Z6949,Z1451,Z1451⟩,(R (R Z2486 u80 80) u128 128),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z695,Z6134,Z695,Z695⟩,⟨(R Z1654 u128 128),(R Z7262 u58 58),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2817,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4824 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,Z6454,Z1124,Z1124⟩,⟨(R u100 Z2067 100),(R (R Z7519 u28 28) u58 58),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3382⟩,⟨⟨Z298,(R Z5030 u103 103),Z298,Z298⟩,⟨(R u93 Z1293 93),(R Z6696 u59 59),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2321 109),Z3691⟩,⟨⟨Z542,Z5990,Z542,Z542⟩,⟨(R u93 Z1489 93),(R Z7066 u59 59),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2521 113),(R (R Z4031 u8 8) u72 72)⟩,⟨⟨(R Z774 u80 80),(R Z6206 u44 44),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z7317 u58 58),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R (R Z2892 u116 116) u128 128),Z4687⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4844 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,(R Z6498 u28 28),Z1146,Z1146⟩,⟨Z2176,Z7568,Z2176,Z2176⟩,Z3462⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5302 u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R Z6795 u28 28),Z1349,Z1349⟩,(R u45 Z2339 45),Z3758⟩,⟨⟨Z565,Z6032,Z565,Z565⟩,⟨(R u29 Z1509 29),(R Z7093 u59 59),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2713 113),Z4074⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6302 u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1853 100),(R Z7403 u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2998 u124 124),(R (R (R Z4750 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z6550,Z1181,Z1181⟩,⟨Z2235,(R Z7697 u28 28),Z2235,Z2235⟩,Z3563⟩,⟨⟨Z471,Z5656,Z471,Z471⟩,⟨Z1392,(R (R Z6836 u28 28) u58 58),Z1392,Z1392⟩,(R u45 Z2394 45),Z3879⟩,⟨⟨Z611,Z6084,Z611,Z611⟩,⟨(R u29 Z1566 29),(R Z7188 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2773,Z4212⟩,⟨⟨(R Z984 u84 84),Z6352,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1924,(R (R Z7451 u59 59) u80 80),Z1924,Z1924⟩,(R Z3206 u128 128),(R (R Z4771 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z6416,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1984,Z7503,Z1984,Z1984⟩,Z3327⟩,⟨⟨(R Z268 u8 8),(R (R (R Z4903 u8 8) u72 72) u127 127),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1242,(R Z6640 u44 44),Z1242,Z1242⟩,(R u45 Z2302 45),Z3639⟩,⟨⟨Z511,Z5962,Z511,Z511⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6956 u58 58),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2507 113),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R Z719 u80 80),Z6154,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z7290 u58 58) u59 59),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R Z2836 u103 103),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4829 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1132,Z6464,Z1132,Z1132⟩,⟨(R u45 Z2084 45),Z7531,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3422⟩,⟨⟨Z315,(R Z5056 u127 127),Z315,Z315⟩,⟨(R (R Z1329 u28 28) u58 58),Z6735,(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,(R u109 Z2325 109),Z3715⟩,⟨⟨Z546,Z5998,Z546,Z546⟩,⟨(R u93 Z1493 93),(R Z7073 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2556 113),(R (R (R Z4035 u8 8) u56 56) u72 72)⟩,⟨⟨Z781,(R Z6234 u80 80),Z781,Z781⟩,⟨Z1763,(R (R Z7346 u28 28) u44 44),Z1763,Z1763⟩,(R u113 Z2928 113),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4850 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1155,(R (R Z6506 u28 28) u44 44),Z1155,Z1155⟩,⟨Z2184,(R Z7576 u59 59),Z2184,Z2184⟩,Z3467⟩,⟨⟨Z406,Z5457,Z406,Z406⟩,⟨Z1356,(R Z6803 u58 58),Z1356,Z1356⟩,(R u109 Z2359 109),Z3813⟩,⟨⟨Z576,Z6052,Z576,Z576⟩,⟨(R u93 Z1529 93),Z7114,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2731,Z4148⟩,⟨⟨Z927,(R Z6318 u80 80),Z927,Z927⟩,⟨(R u100 Z1862 100),(R (R Z7409 u59 59) u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R Z3048 u124 124) u127 127),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4878 u8 8) u72 72) u103 103),Z141,Z141⟩,⟨Z1192,(R Z6564 u59 59),Z1192,Z1192⟩,⟨Z2239,(R Z7708 u28 28),Z2239,Z2239⟩,Z3570⟩,⟨⟨Z478,(R Z5742 u127 127),Z478,Z478⟩,⟨Z1396,(R Z6899 u59 59),Z1396,Z1396⟩,(R u45 Z2398 45),Z3883⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6096 u59 59),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),Z7202,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2778,Z4316⟩,⟨⟨(R u20 Z990 20),Z6365,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1940,(R Z7464 u80 80),Z1940,Z1940⟩,(R Z3237 u59 59),(R (R (R Z4776 u8 8) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4782 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u52 (R u20 Z999 20) 52),Z6372,(R u52 (R u20 Z999 20) 52),(R u52 (R u20 Z999 20) 52)⟩,⟨Z1960,Z7489,Z1960,Z1960⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z194,(R (R (R Z4885 u8 8) u56 56) u72 72),Z194,Z194⟩,⟨Z1198,(R Z6592 u58 58),Z1198,Z1198⟩,⟨(R u100 Z2273 100),(R Z7789 u59 59),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3591⟩,⟨⟨Z492,(R Z5752 u127 127),Z492,Z492⟩,⟨Z1409,Z6918,Z1409,Z1409⟩,(R u64 Z2455 64),(R (R Z3975 u8 8) u72 72)⟩,⟨⟨Z682,Z6120,Z682,Z682⟩,⟨(R u93 Z1593 93),(R Z7212 u58 58),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2785,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4815 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z6430,Z1111,Z1111⟩,⟨Z2001,(R Z7510 u59 59),Z2001,Z2001⟩,Z3341⟩,⟨⟨Z290,Z4957,Z290,Z290⟩,⟨(R (R Z1253 u72 72) u84 84),Z6676,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u109 Z2314 109),Z3647⟩,⟨⟨Z520,Z5976,Z520,Z520⟩,⟨(R u29 Z1477 29),(R Z6987 u28 28),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2512 113),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z729,Z6178,Z729,Z729⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7307,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2870,(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z6478,Z1138,Z1138⟩,⟨(R u109 Z2122 109),Z7541,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3451⟩,⟨⟨(R Z322 u8 8),Z5213,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1337,(R Z6777 u59 59),Z1337,Z1337⟩,(R u45 Z2331 45),Z3724⟩,⟨⟨Z556,Z6014,Z556,Z556⟩,⟨(R u93 Z1498 93),Z7083,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2614 113),(R (R (R Z4046 u8 8) u72 72) u127 127)⟩,⟨⟨Z790,(R Z6252 u28 28),Z790,Z790⟩,⟨(R u100 Z1800 100),(R (R Z7381 u44 44) u59 59),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2989,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R Z6518 u28 28),Z1167,Z1167⟩,⟨(R (R Z2212 u44 44) u59 59),(R (R Z7630 u58 58) u59 59),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3506⟩,⟨⟨(R u1 Z421 1),(R Z5508 u127 127),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1383 u28 28) u59 59),(R Z6811 u44 44),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,(R u109 Z2364 109),Z3840⟩,⟨⟨Z595,Z6064,Z595,Z595⟩,⟨(R u93 Z1534 93),(R Z7150 u59 59),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2762,(R Z4175 u56 56)⟩,⟨⟨Z934,(R Z6336 u80 80),Z934,Z934⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z7426 u80 80),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u45 (R u29 Z3124 29) 45),(R (R Z4762 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4801 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z1008 20) 52),(R Z6394 u59 59),(R u52 (R u20 Z1008 20) 52),(R u52 (R u20 Z1008 20) 52)⟩,⟨Z1972,Z7493,Z1972,Z1972⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z4892 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1202 20),Z6614,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2281,(R (R (R Z7830 u44 44) u58 58) u59 59),Z2281,Z2281⟩,Z3596⟩,⟨⟨Z502,(R (R Z5813 u56 56) u127 127),Z502,Z502⟩,⟨Z1440,Z6946,Z1440,Z1440⟩,(R Z2483 u80 80),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z689,(R Z6128 u28 28),Z689,Z689⟩,⟨Z1637,(R Z7235 u58 58),Z1637,Z1637⟩,Z2802,Z4486⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4820 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,(R Z6440 u58 58),Z1119,Z1119⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R Z7515 u28 28) u44 44),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,Z3366⟩,⟨⟨(R Z295 u72 72),Z5010,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),(R Z6684 u59 59),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2318 109),Z3684⟩,⟨⟨Z534,Z5984,Z534,Z534⟩,⟨(R u93 Z1486 93),(R Z7050 u58 58),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2516 113),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R Z771 u80 80),Z6194,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z7312,Z1712,Z1712⟩,(R Z2889 u116 116),Z4667⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,(R Z6486 u59 59),Z1143,Z1143⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z7548 u44 44),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3456⟩,⟨⟨Z343,(R Z5260 u103 103),Z343,Z343⟩,⟨Z1346,(R Z6788 u80 80),Z1346,Z1346⟩,(R u45 Z2336 45),Z3739⟩,⟨⟨Z561,(R Z6022 u59 59),Z561,Z561⟩,⟨(R u29 Z1505 29),(R Z7088 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2626 u116 116),Z4056⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6287 u59 59),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1848 100),(R (R Z7400 u28 28) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2994 u124 124),(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4869 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1177,Z6536,Z1177,Z1177⟩,⟨Z2224,(R Z7669 u44 44),Z2224,Z2224⟩,Z3536⟩,⟨⟨Z455,(R Z5571 u127 127),Z455,Z455⟩,⟨Z1389,(R Z6826 u58 58),Z1389,Z1389⟩,(R u45 Z2385 45),Z3868⟩,⟨⟨Z605,(R Z6075 u44 44),Z605,Z605⟩,⟨(R u29 Z1556 29),Z7174,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2770,Z4198⟩,⟨⟨Z979,(R (R Z6344 u59 59) u80 80),Z979,Z979⟩,⟨(R u109 Z1906 109),(R (R (R Z7437 u28 28) u44 44) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3158,(R (R (R Z4767 u8 8) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4806 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),(R Z6408 u28 28),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,(R Z7499 u59 59),Z1976,Z1976⟩,Z3320⟩,⟨⟨Z247,(R (R (R Z4897 u8 8) u72 72) u127 127),Z247,Z247⟩,⟨Z1229,(R Z6622 u59 59),Z1229,Z1229⟩,(R u45 Z2297 45),Z3632⟩,⟨⟨Z507,Z5954,Z507,Z507⟩,⟨(R Z1460 u84 84),Z6950,(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R (R Z2487 u80 80) u128 128),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z696,Z6138,Z696,Z696⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7269 u58 58),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2820,Z4531⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4825 u8 8) u72 72) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,Z6456,Z1125,Z1125⟩,⟨(R u100 Z2068 100),Z7522,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3384⟩,⟨⟨(R Z299 u72 72),(R (R Z5032 u56 56) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1304,(R (R Z6701 u58 58) u59 59),Z1304,Z1304⟩,(R u109 Z2322 109),Z3707⟩,⟨⟨Z543,Z5992,Z543,Z543⟩,⟨(R u93 Z1490 93),(R Z7068 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2553 113),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z776,Z6214,Z776,Z776⟩,⟨(R u100 Z1749 100),(R Z7318 u59 59),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2916 u58 58) u59 59),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1147,(R Z6500 u28 28),Z1147,Z1147⟩,⟨Z2178,Z7570,Z2178,Z2178⟩,Z3463⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5312 u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1353,Z6797,Z1353,Z1353⟩,(R u109 Z2356 109),Z3759⟩,⟨⟨Z566,(R Z6042 u80 80),Z566,Z566⟩,⟨(R u29 Z1510 29),Z7095,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2714 113),Z4080⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6306 u28 28) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1855 100),(R (R Z7404 u44 44) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z3045,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4874 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1183,Z6552,Z1183,Z1183⟩,⟨Z2236,(R Z7701 u28 28),Z2236,Z2236⟩,Z3564⟩,⟨⟨Z472,(R Z5701 u127 127),Z472,Z472⟩,⟨Z1393,(R Z6876 u59 59),Z1393,Z1393⟩,(R u45 Z2395 45),Z3880⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6086,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z7191 u28 28) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2774,Z4220⟩,⟨⟨(R Z985 u84 84),Z6354,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1925,(R Z7453 u80 80),Z1925,Z1925⟩,(R Z3207 u128 128),(R (R Z4772 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4811 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,Z6418,Z1091,Z1091⟩,⟨Z1986,Z7504,Z1986,Z1986⟩,Z3333⟩,⟨⟨(R Z269 u8 8),(R Z4913 u103 103),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z6642 u44 44) u58 58),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u45 Z2303 45),Z3641⟩,⟨⟨Z512,Z5966,Z512,Z512⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6960 u28 28),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2508 113),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R Z720 u80 80),Z6156,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7293 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2837 u103 103) u127 127),(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1133,(R Z6466 u44 44),Z1133,Z1133⟩,⟨(R u45 Z2089 45),(R Z7532 u44 44),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3427⟩,⟨⟨Z316,(R Z5065 u103 103),Z316,Z316⟩,⟨(R (R Z1330 u28 28) u58 58),Z6736,(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,(R u109 Z2326 109),Z3716⟩,⟨⟨Z547,Z6000,Z547,Z547⟩,⟨(R u93 Z1494 93),(R Z7074 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2557 113),(R (R (R Z4036 u8 8) u56 56) u72 72)⟩,⟨⟨Z783,Z6238,Z783,Z783⟩,⟨Z1765,(R (R Z7351 u28 28) u59 59),Z1765,Z1765⟩,(R u113 Z2933 113),(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,(R (R Z6508 u28 28) u44 44),Z1158,Z1158⟩,⟨Z2185,(R (R Z7581 u28 28) u44 44),Z2185,Z2185⟩,Z3475⟩,⟨⟨(R u1 Z408 1),(R Z5463 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z6806,Z1358,Z1358⟩,(R u109 Z2360 109),Z3816⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z6054,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u93 Z1530 93),(R Z7119 u28 28),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2734,Z4155⟩,⟨⟨(R Z930 u84 84),(R (R Z6322 u44 44) u80 80),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z7412 u28 28) u80 80),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R Z3049 u124 124),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u103 103),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1193,Z6572,Z1193,Z1193⟩,⟨Z2240,(R (R Z7710 u28 28) u59 59),Z2240,Z2240⟩,Z3572⟩,⟨⟨Z480,Z5745,Z480,Z480⟩,⟨Z1402,Z6903,Z1402,Z1402⟩,(R u109 Z2409 109),Z3884⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6102,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z7205,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2780,Z4322⟩,⟨⟨(R u20 Z992 20),Z6366,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1943,(R (R Z7466 u59 59) u80 80),Z1943,Z1943⟩,(R u64 (R u60 Z3265 60) 64),(R (R Z4777 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4783 u8 8) u72 72) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1001 20),(R Z6374 u44 44),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1966,(R Z7490 u28 28),Z1966,Z1966⟩,(R u64 Z3274 64)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4888 u8 8) u72 72) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1199,(R Z6596 u59 59),Z1199,Z1199⟩,⟨Z2275,(R Z7810 u59 59),Z2275,Z2275⟩,Z3593⟩,⟨⟨Z496,(R (R Z5792 u56 56) u103 103),Z496,Z496⟩,⟨Z1410,(R Z6932 u80 80),Z1410,Z1410⟩,(R Z2457 u44 44),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z685,Z6122,Z685,Z685⟩,⟨Z1606,(R Z7224 u58 58),Z1606,Z1606⟩,Z2786,Z4374⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4817 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z6432,Z1114,Z1114⟩,⟨Z2030,(R Z7512 u28 28),Z2030,Z2030⟩,Z3351⟩,⟨⟨Z292,(R Z4983 u103 103),Z292,Z292⟩,⟨(R u29 Z1255 29),(R Z6678 u58 58),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2315 109),Z3651⟩,⟨⟨Z522,Z5978,Z522,Z522⟩,⟨(R u29 Z1483 29),(R (R Z6990 u28 28) u59 59),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2513 113),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z747,Z6182,Z747,Z747⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7309 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2882,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4836 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,Z6480,Z1139,Z1139⟩,⟨Z2136,Z7542,Z2136,Z2136⟩,Z3452⟩,⟨⟨(R Z323 u8 8),(R Z5254 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1343,(R Z6779 u80 80),Z1343,Z1343⟩,(R u45 Z2333 45),Z3733⟩,⟨⟨Z557,Z6016,Z557,Z557⟩,⟨(R u93 Z1499 93),(R Z7084 u28 28),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2615 113),(R (R (R Z4047 u8 8) u72 72) u127 127)⟩,⟨⟨Z793,Z6274,Z793,Z793⟩,⟨(R u100 Z1801 100),(R Z7390 u59 59),(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z2990,(R (R (R Z4743 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4857 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1169,(R Z6520 u28 28),Z1169,Z1169⟩,⟨Z2219,(R (R Z7636 u28 28) u44 44),Z2219,Z2219⟩,Z3530⟩,⟨⟨(R u65 Z434 65),Z5535,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1384 u28 28) u59 59),(R Z6815 u58 58),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,(R u109 Z2365 109),Z3854⟩,⟨⟨Z599,Z6070,Z599,Z599⟩,⟨(R u93 Z1535 93),(R Z7154 u44 44),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2763,(R Z4187 u127 127)⟩,⟨⟨Z936,(R (R Z6338 u58 58) u80 80),Z936,Z936⟩,⟨(R u45 Z1873 45),(R Z7429 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4763 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4802 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z6402,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1973,(R Z7494 u44 44),Z1973,Z1973⟩,(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,Z6616,Z1203,Z1203⟩,⟨(R u100 Z2283 100),(R Z7844 u59 59),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3613⟩,⟨⟨Z503,(R (R Z5833 u56 56) u103 103),Z503,Z503⟩,⟨Z1442,Z6947,Z1442,Z1442⟩,(R (R Z2484 u80 80) u128 128),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z693,Z6130,Z693,Z693⟩,⟨Z1643,(R (R Z7241 u28 28) u44 44),Z1643,Z1643⟩,Z2807,Z4494⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4821 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,(R Z6450 u28 28),Z1121,Z1121⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R Z7517 u28 28),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,Z3373⟩,⟨⟨(R Z296 u72 72),(R Z5011 u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),(R Z6692 u58 58),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2319 109),Z3689⟩,⟨⟨Z536,(R Z5986 u28 28),Z536,Z536⟩,⟨(R u93 Z1487 93),Z7060,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2518 113),(R (R Z4029 u8 8) u72 72)⟩,⟨⟨(R Z772 u80 80),Z6198,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1730,(R Z7313 u44 44),Z1730,Z1730⟩,(R Z2890 u128 128),(R Z4671 u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z4842 u8 8) u72 72),Z87,Z87⟩,⟨Z1144,(R Z6488 u59 59),Z1144,Z1144⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7559 u59 59),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3458⟩,⟨⟨(R Z347 u72 72),(R Z5267 u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1347,(R (R Z6791 u59 59) u80 80),Z1347,Z1347⟩,(R u45 Z2337 45),Z3741⟩,⟨⟨Z562,(R Z6024 u59 59),Z562,Z562⟩,⟨(R u29 Z1506 29),Z7090,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2682 49),Z4062⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6294 u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1849 100),(R Z7401 u80 80),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R Z2995 u124 124),(R (R (R Z4747 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4870 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1179,Z6540,Z1179,Z1179⟩,⟨Z2225,(R Z7680 u59 59),Z2225,Z2225⟩,Z3540⟩,⟨⟨Z459,(R Z5580 u127 127),Z459,Z459⟩,⟨Z1390,(R (R Z6832 u28 28) u44 44),Z1390,Z1390⟩,(R u45 Z2386 45),Z3875⟩,⟨⟨Z606,(R Z6076 u44 44),Z606,Z606⟩,⟨(R u29 Z1564 29),(R Z7177 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2771,Z4202⟩,⟨⟨Z980,Z6350,Z980,Z980⟩,⟨(R u109 Z1917 109),(R (R Z7439 u28 28) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z3183 u58 58),(R (R Z4769 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4807 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z6412,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1981,(R Z7501 u28 28),Z1981,Z1981⟩,Z3321⟩,⟨⟨Z256,(R (R (R Z4899 u8 8) u56 56) u72 72),Z256,Z256⟩,⟨Z1231,(R Z6624 u59 59),Z1231,Z1231⟩,(R u45 Z2298 45),Z3633⟩,⟨⟨Z508,Z5956,Z508,Z508⟩,⟨(R (R Z1461 u84 84) u124 124),Z6951,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R (R (R u49 Z2505 49) u50 50) u51 51),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z714,(R Z6142 u44 44),Z714,Z714⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z7275 u44 44) u58 58),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R (R Z2834 u103 103) u127 127),Z4536⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4826 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,Z6458,Z1127,Z1127⟩,⟨Z2070,Z7523,Z2070,Z2070⟩,Z3385⟩,⟨⟨Z300,(R Z5034 u103 103),Z300,Z300⟩,⟨Z1307,(R (R Z6704 u58 58) u59 59),Z1307,Z1307⟩,(R u109 Z2323 109),Z3708⟩,⟨⟨Z544,Z5994,Z544,Z544⟩,⟨(R u93 Z1491 93),(R Z7069 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2554 113),(R (R (R Z4033 u8 8) u56 56) u72 72)⟩,⟨⟨Z778,Z6218,Z778,Z778⟩,⟨(R u100 Z1750 100),(R Z7330 u59 59),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u113 Z2921 113),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4847 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R Z6502 u28 28),Z1148,Z1148⟩,⟨Z2182,(R Z7571 u44 44),Z2182,Z2182⟩,Z3464⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5442 u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1354,Z6798,Z1354,Z1354⟩,(R u109 Z2357 109),Z3763⟩,⟨⟨Z567,Z6046,Z567,Z567⟩,⟨(R u93 Z1527 93),(R Z7100 u44 44),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2719 113),Z4124⟩,⟨⟨(R u20 Z894 20),(R Z6310 u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1857 100),(R Z7406 u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z3046 u124 124) u127 127),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4875 u8 8) u72 72) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,Z6556,Z1184,Z1184⟩,⟨Z2237,(R (R Z7703 u28 28) u59 59),Z2237,Z2237⟩,Z3566⟩,⟨⟨Z475,(R Z5725 u103 103),Z475,Z475⟩,⟨Z1394,Z6887,Z1394,Z1394⟩,(R u45 Z2396 45),Z3881⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6094 u59 59),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),(R (R Z7199 u58 58) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2775,Z4236⟩,⟨⟨(R Z986 u84 84),(R Z6358 u28 28),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1936,(R Z7457 u80 80),Z1936,Z1936⟩,(R Z3208 u128 128),(R (R Z4773 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4812 u8 8) u72 72) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z6420,Z1095,Z1095⟩,⟨Z1987,(R Z7505 u44 44),Z1987,Z1987⟩,Z3335⟩,⟨⟨(R Z270 u8 8),(R Z4920 u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z6644 u44 44) u58 58),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u45 Z2306 45),Z3642⟩,⟨⟨Z515,(R Z5970 u80 80),Z515,Z515⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6971 u28 28),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2509 113),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R Z721 u80 80),(R Z6160 u58 58),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7296 u28 28) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2838 u103 103) u127 127),Z4599⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4831 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,(R Z6468 u44 44),Z1134,Z1134⟩,⟨(R u109 Z2110 109),(R Z7536 u58 58),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3432⟩,⟨⟨Z317,Z5093,Z317,Z317⟩,⟨(R (R Z1333 u28 28) u58 58),(R Z6753 u28 28),(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,(R u109 Z2328 109),Z3718⟩,⟨⟨Z550,(R Z6002 u44 44),Z550,Z550⟩,⟨(R u93 Z1495 93),(R Z7078 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2558 113),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z784,Z6242,Z784,Z784⟩,⟨(R (R Z1788 u36 36) u51 51),(R Z7368 u59 59),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,(R u113 Z2934 113),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4852 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R Z6514 u28 28),Z1160,Z1160⟩,⟨Z2187,(R Z7614 u44 44),Z2187,Z2187⟩,Z3500⟩,⟨⟨(R u1 Z414 1),Z5475,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,(R Z6807 u28 28),Z1360,Z1360⟩,(R u109 Z2361 109),Z3818⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z6056,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u93 Z1531 93),(R Z7120 u28 28),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2754,Z4156⟩,⟨⟨(R Z931 u84 84),(R Z6330 u80 80),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7415 u80 80),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R (R Z3050 u124 124) u127 127),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1195,(R Z6576 u44 44),Z1195,Z1195⟩,⟨Z2241,(R (R (R Z7716 u28 28) u44 44) u59 59),Z2241,Z2241⟩,Z3574⟩,⟨⟨Z486,(R Z5746 u127 127),Z486,Z486⟩,⟨Z1406,Z6904,Z1406,Z1406⟩,(R u109 Z2412 109),Z3885⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6110 u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z7206,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2781,Z4334⟩,⟨⟨(R u52 (R u20 Z993 20) 52),Z6367,(R u52 (R u20 Z993 20) 52),(R u52 (R u20 Z993 20) 52)⟩,⟨Z1948,(R (R (R Z7472 u44 44) u59 59) u80 80),Z1948,Z1948⟩,(R u64 Z3267 64),(R (R Z4778 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19951 ok19951)
