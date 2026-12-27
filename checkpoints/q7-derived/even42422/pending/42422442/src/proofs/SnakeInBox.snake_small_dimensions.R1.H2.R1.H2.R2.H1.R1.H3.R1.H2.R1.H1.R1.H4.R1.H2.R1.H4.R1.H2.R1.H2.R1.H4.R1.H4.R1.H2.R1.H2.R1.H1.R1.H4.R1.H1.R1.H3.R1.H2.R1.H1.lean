import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s31920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 990895282651873420) (lf 105563719991326) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 1130511268542185492) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 8707538824106122330132) (lf 17114587351) (lf 17114587351))) (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728186064937) (lf 109962706092076) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147973) (lf 1130504672546062372) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 135251071254566) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480967) (lf 7379562399781945344016) (lf 10671480967) (lf 10671480967)) (node (lf 16308953267) (lf 117660629778496) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879407022094) (lf 1130533261996294212) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 13798732086116386258998) (lf 891813885987192880) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 30238650343447) (lf 7822176177757792567324) (lf 30238650343447) (lf 30238650343447)) (node (lf 11511056563710483300376) (lf 698140415009931276) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076798001593970114710) (lf 135249057988616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599102173188) (lf 7822194198753371848744) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11806492703664705568816) (lf 85222217875478) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 942181) (lf 7674737328758622568468) (lf 942181) (lf 942181))) (node (node (lf 7379454317793767399558) (lf 6346364587667236257808) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118005452542083208) (lf 9371765743541136310324) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035209) (lf 891803996086911014) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241449) (lf 108864805060676) (lf 15638241449) (lf 15638241449))) (node (node (lf 79724190736521) (lf 139647641436176) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447573) (lf 1736788) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008921229187940496) (lf 1130537660177088582) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896633) (lf 9445615772429915291704) (lf 16577896633) (lf 16577896633))) (node (node (lf 100615985488007) (lf 98966515908636) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 936833944040112140) (lf 12416622745) (lf 12416622745)) (node (lf 1008923978503880856) (lf 7674674271766769500168) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 7896107275837910876200) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 16845668388) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 114359276273686) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720907) (lf 85771570872336) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915460010125) (lf 117659824472116) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 107762541953072) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307833036972) (lf 130855843250256) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7748434236364146507923) (lf 9371702677753190219800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 1130480481410842632) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 1130537662458789992) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 9002947964452679057476) (lf 2056315) (lf 2056315))) (node (node (lf 1261021641035644936) (lf 116558702215196) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548459) (lf 16845488142) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 9445777875628221857800) (lf 2056403) (lf 2056403)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 7379508371979579588652) (lf 31338833174565) (lf 31338833174565)) (node (lf 126458200121478) (lf 15838961772) (lf 126458200121478) (lf 126458200121478)) (node (lf 1892455) (lf 9445795897723312766998) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 7527046280379342618640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130853293572238) (lf 116560447045686) (lf 130853293572238) (lf 130853293572238)) (node (lf 8707854109071898132620) (lf 1130512370469748792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 828752495148138532) (lf 2007157) (lf 2007157))) (node (node (lf 117108525703317) (lf 112160387203096) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 936833943771676680) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 7305577260705321746440) (lf 47834326425623) (lf 47834326425623)) (lf 9445881521099733975230)) (node (node (lf 221203) (lf 94568603549726) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 1071941932995690510) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 7305739392490930634764) (lf 14832803997) (lf 14832803997)) (lf 3391789)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 7822338308443889827870) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 1130517865612050452) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976450695248) (lf 114359142055956) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919941079177) (lf 116559775957036) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 1044925283906158628) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 13959299120) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 105562780467216) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579221) (lf 139650862661696) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448785) (lf 1130537660042870852) (lf 5436448785) (lf 5436448785)) (node (lf 16577880279) (lf 936856480001851440) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830836371475) (lf 6641602571436743295004) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639157) (lf 738675560435449868) (lf 12416639157) (lf 12416639157)) (node (lf 15101255833) (lf 9445471630853560107016) (lf 15101255833) (lf 15101255833)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 7084360464600666636328) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 1130511268676403222) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1594336947366314084) (lf 9002902902068126203924) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 9597722763) (lf 7822104113566684741648) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 7896071253637961613364) (lf 11611234443) (lf 11611234443)) (node (lf 876619) (lf 1044926383417786406) (lf 876619) (lf 876619)) (node (lf 16040960235) (lf 130855037943876) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724123619464) (lf 7084252369413516525592) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702859460773) (lf 139652339056726) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008921229187940496) (lf 1130531063778312272) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023657) (lf 8560226100085774745656) (lf 2023657) (lf 2023657))) (node (node (lf 6715326495144419672198) (lf 100066027552796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416524441) (lf 1130533258238197772) (lf 12416524441) (lf 12416524441)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011)) (lf 3195157))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912192706764806) (lf 112161460944936) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1026937276964864197) (lf 2056240) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852564517) (lf 140747555733526) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093899) (lf 7379409277394614468624) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763674276) (lf 139650057355316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510062301381) (lf 114359611818032) (lf 121510062301381) (lf 121510062301381)) (node (lf 1648386740300103782) (lf 129757942218856) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 10402988040) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916741) (lf 1130537662727225452) (lf 14295916741) (lf 14295916741)) (node (lf 2089211) (lf 9445777908613570691140) (lf 2089211) (lf 2089211))) (node (node (lf 84122774184073) (lf 117658213859356) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 85221681004558) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 9395634188) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178789))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 98967589650476) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 16846323828) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 107763145932836) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980775231620) (lf 6715425569931664982032) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 139650191573046) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449747527) (lf 1130531062167699512) (lf 7449747527) (lf 7449747527)) (node (lf 16443662549) (lf 8707691955289546227748) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 117657945423896) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 1130533257969762312) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672326) (lf 7231799291609604079624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 70927023611969)) (node (node (lf 1269907) (lf 98966650126366) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 1130538755930636302) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 9445669791436188024844) (lf 794719) (lf 794719)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 117658348077086) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564831) (lf 1130537656821645332) (lf 1564831) (lf 1564831)) (node (lf 1585337444088922192) (lf 7305658332095684329492) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402121) (lf 1409068) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027399365) (lf 1130537657895387172) (lf 14027399365) (lf 14027399365)) (node (lf 1621353597059760168) (lf 17180917808) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 44533509398543) (lf 109960827043856) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 1638472) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 936857584546742342) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783927) (lf 1153030364848504880) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615582834835) (lf 94568469331996) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107875993) (lf 85221546786828) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843413) (lf 828737101985349640) (lf 1843413) (lf 1843413)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 7084369471799921393704) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1044920335768289302) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9445795896623801139220) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 6198808649475800924176) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 7822320306140008218676) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 1130534359494672422) (lf 15772246155) (lf 15772246155)) (node (lf 1639370194860933196) (lf 127556637229126) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 114358941237384) (lf 9371648634557661675544) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002857885867424759956) (lf 85221681618958) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 1098992668690514000) (lf 14430150867) (lf 14430150867)) (node (lf 2007273) (lf 9445795916415010439224) (lf 2007273) (lf 2007273))) (node (node (lf 7896026205551489900678) (lf 105563585773596) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 1130537656284774412) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 7674737322161552801800) (lf 1810635) (lf 1810635)) (lf 3424537))) (node (node (node (lf 4764917767) (lf 3539297) (lf 4764917767) (lf 4764917767)) (node (lf 15503532199) (lf 117659019165736) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276964839556) (lf 16845930564) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241477) (lf 7305793441184017317910) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 7379454313390888255504) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877763625100) (lf 105565330604086) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 138004547862576) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986913395) (lf 135255768875116) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840614172431630340) (lf 7896017195049270280216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 85221278351368) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803989) (lf 1108016360619688046) (lf 14832803989) (lf 14832803989)) (node (lf 70927023792239) (lf 9445669823322025230406) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 101715094446217) (lf 139648446742556) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 1130511268139532302) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 127552744914956) (lf 6510321693) (lf 6510321693)) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 100067101294636) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 16846340214) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 129753378816036) (lf 7986798631) (lf 7986798631))) (node (node (lf 2080514063) (lf 98965710602256) (lf 2080514063) (lf 2080514063)) (node (lf 1369121227708629008) (lf 7896125303430559924288) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5033746447) (lf 1130538758749208632) (lf 5033746447) (lf 5033746447)) (node (lf 16443416757) (lf 828753594659766310) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822122132367603810436) (lf 139648178307096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 1130537656016338952) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134471) (lf 90169080578056) (lf 14430134471) (lf 14430134471)) (lf 17248821441)) (node (node (lf 10478164998020038606868) (lf 7379517371482252951582) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 16845537300) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 114358739402766) (lf 8523604055) (lf 8523604055)) (lf 3506487)))) (node (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 139648580960286) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862534705) (lf 16845553686) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101305041) (lf 7305793440084505690132) (lf 15101305041) (lf 15101305041))) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 7527091336166825705524) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490495625) (lf 828753601303609382) (lf 13490495625) (lf 13490495625)) (node (lf 1621353596925313064) (lf 127555697705016) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 44533509398537) (lf 116557896908816) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025331) (lf 9371909871923351961676) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912724066449) (lf 1130533262130511942) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204310421687) (lf 7305793459875714990136) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615582834823) (lf 7379508363183486566428) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 882790748511567884) (lf 106115288703129) (lf 106115288703129)) (node (lf 1745049) (lf 1044909887320358920) (lf 1745049) (lf 1745049)) (lf 3391755))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631073957) (lf 105564391079976) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11953940565911115726917) (lf 1130537656955863062) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1876069) (lf 10066722838) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 7084252365015470014480) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 7896125296833490157620) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 1130538757541249062) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 135253218738246) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 6715371531134182948888) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 130852286586990) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1153059507275825232) (lf 14430134419) (lf 14430134419)) (node (lf 17248886969) (lf 9002902928456405270596) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759301653) (lf 109961632350236) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007659) (lf 698139315632504846) (lf 1007659) (lf 1007659)) (node (lf 1827019) (lf 9445624753240890982408) (lf 1827019) (lf 1827019)) (lf 3473693))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 15503515783) (lf 139649252048936) (lf 15503515783) (lf 15503515783)) (node (lf 126458200129735) (lf 13959913552) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906676901) (lf 8560181045397803286550) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 9371702673355143708688) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583335) (lf 7896125297933001785398) (lf 16040583335) (lf 16040583335)) (node (lf 130306960629901) (lf 138005219033136) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880275) (lf 140753998184566) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 7822284261949826400280) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 882790748243132424) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 76974940848136) (lf 134704470204565) (lf 134704470204565)) (node (lf 115457101795695841518534718) (lf 9003056057440805912656) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 828746454143238280) (lf 92369580261406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 1130517865209397262) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 6789140486433576091660) (lf 15101305045) (lf 15101305045)) (lf 3227943))) (node (node (node (lf 79791760605864921497911300) (lf 3309941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 7896071249239915102252) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532526851584983048) (lf 1130494776941264932) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638257863) (lf 101166210285606) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 7379517363785671557136) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282405043) (lf 7896161332227578953792) (lf 12282405043) (lf 12282405043)) (node (lf 7449665551) (lf 936856485035114564) (lf 7449665551) (lf 7449665551)) (node (lf 69826975260759) (lf 8560118003799113007142) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957885309060) (lf 86871887822876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638497305) (lf 698136016963354636) (lf 31339638497305) (lf 31339638497305)) (node (lf 14430036119) (lf 107761266884616) (lf 14430036119) (lf 14430036119)) (lf 3195139)) (node (node (lf 121506572181645) (lf 100066161770526) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 1130494775867523092) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 82473304375316) (lf 8523603999) (lf 8523603999)) (lf 3309881))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 8117414155484147122316) (lf 9371810767442782191646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 891797948303196180) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 101165002326036) (lf 14967038111) (lf 14967038111))) (node (node (lf 92918464454791) (lf 3277175) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128457) (lf 109962706092076) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 882795697320525860) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 140748629475366) (lf 16577781959) (lf 16577781959))) (node (node (lf 711647915559436422) (lf 7527136352371890192400) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308920467) (lf 117660629778496) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 1071964473856475204) (lf 1712209) (lf 1712209)) (node (lf 13798700558169410289718) (lf 1044936275599491120) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47830836387863) (lf 92369446043676) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 1130485979237498892) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761493) (lf 140746616209416) (lf 1761493) (lf 1761493)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3375437) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599370608644) (lf 94569274638376) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11806492703664571351088) (lf 137998776008726) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 876647) (lf 8560181044298291658772) (lf 876647) (lf 876647))) (node (node (lf 7379454317793767399556) (lf 6641512492847125954576) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044936279962468488) (lf 7379562419573154644020) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638012041) (lf 1130512369261789222) (lf 15638012041) (lf 15638012041)) (node (lf 15638012073) (lf 114362363281476) (lf 15638012073) (lf 15638012073))) (node (node (lf 114908697059469) (lf 139647641436176) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973625493) (lf 139652204838996) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912656949392) (lf 1130538759688732742) (lf 114912656949392) (lf 114912656949392)) (node (lf 17249001705) (lf 7674737348549831868472) (lf 17249001705) (lf 17249001705))) (node (node (lf 118208171532423) (lf 9371756723147742019612) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288604825) (lf 1130517865075179532) (lf 106115288604825) (lf 106115288604825)) (node (lf 778333) (lf 8560117987306438590472) (lf 778333) (lf 778333)) (lf 3162383))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 1324087979945549830) (lf 109962437656616) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 112713432342661) (lf 11141341222) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 127553416003606) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743115) (lf 9371648630159615164432) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884133) (lf 117659824472116) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 138001863180336) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 134154378182736) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 7527046284777389129752) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 698136016694919176) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1130538761970434152) (lf 64327135043605) (lf 64327135043605)) (node (lf 1040507) (lf 9076734940747651481668) (lf 1040507) (lf 1040507))) (node (node (lf 1261038683667218452) (lf 116558702215196) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548443) (lf 738675560569667598) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 78074720927756) (lf 1728667) (lf 1728667)) (lf 3473695))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 7527082324569524437036) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 16846258284) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 91270471270436) (lf 7449944167) (lf 7449944167))) (node (node (lf 7526974222789667537028) (lf 94567664025616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130854635782286) (lf 117659958689846) (lf 130854635782286) (lf 130854635782286)) (node (lf 8707854107422429315212) (lf 936849887965347896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1675403390463148084) (lf 1044925280483147812) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 1130517864806744072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 7674512142180183867400) (lf 65426781003799) (lf 65426781003799)) (lf 9445881521099197104318)) (node (node (lf 221195) (lf 94568603549726) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 1130534357884059662) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 7674674273965792755724) (lf 14832738461) (lf 14832738461)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 112160789856286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564855) (lf 1044920335634071572) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348688) (lf 127553281785876) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402149) (lf 116559775957036) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012103) (lf 1130533259848810532) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 15570108464) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 9371810759746200797200) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 7822338331533634011208) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 1107993270875504708) (lf 6510223433) (lf 6510223433)) (node (lf 16577880247) (lf 1153029265336860720) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447049751) (lf 6715389547731715719196) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719529) (lf 1130493675819008012) (lf 106115288719529) (lf 106115288719529)) (node (lf 1761481) (lf 747672308155727880) (lf 1761481) (lf 1761481)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3408207) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063557) (lf 7379508369780556333096) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922748) (lf 891797948437413910) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 8560226080294565445652) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 83572547584016) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 105565196386356) (lf 15772000427) (lf 15772000427)) (node (lf 614411) (lf 1130531060959739942) (lf 614411) (lf 614411)) (node (lf 15906726091) (lf 135253084520516) (lf 15906726091) (lf 15906726091))) (node (node (lf 936828446616682632) (lf 7379400274593406222360) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322458773) (lf 1835104) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1130533262801600592) (lf 1728595) (lf 1728595)) (node (lf 2023609) (lf 9002947957855609290808) (lf 2023609) (lf 2023609))) (node (node (lf 7895918115861830975622) (lf 9371765730346996776988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084382990303170461848) (lf 1071941932861472780) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 104576584825608356753915930) (lf 8560172030501967134728) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3277077))) (node (node (node (lf 1543626759) (lf 3473761) (lf 1543626759) (lf 1543626759)) (node (lf 1324114369164140550) (lf 112161460944936) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 954875284611965060) (lf 12349300792) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6778560549) (lf 7231952421693516349462) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 86871082516496) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 7527136373262611120182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 138002668585008) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718443) (lf 130857453863016) (lf 17114718443) (lf 17114718443))) (node (node (lf 46731190542357) (lf 6715425574329711493144) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 16845438984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416787) (lf 1153059509154873452) (lf 16443416787) (lf 16443416787)) (node (lf 2056435) (lf 8560226107782356140102) (lf 2056435) (lf 2056435))) (node (node (lf 10268893333) (lf 9371909845535072895004) (lf 10268893333) (lf 10268893333)) (node (lf 1564827) (lf 137998239137806) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 107761535320076) (lf 1810525) (lf 1810525)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 9371756731943835041836) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874311) (lf 16509747227) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 108862657576996) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980976582788) (lf 7084360451406527102992) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941055115281) (lf 139650191573046) (lf 26941055115281) (lf 26941055115281)) (node (lf 5436399631) (lf 1130533261190987832) (lf 5436399631) (lf 5436399631)) (node (lf 16443662517) (lf 8560181053094384680996) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136348821) (lf 123155503644696) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813353) (lf 1071941932593037320) (lf 31339772813353) (lf 31339772813353)) (node (lf 12617996332616565440534) (lf 7305586267904576503816) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17249067233)) (node (node (lf 1269899) (lf 98966650126366) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 698140415546802196) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 5534689832924518449166) (lf 8523620447) (lf 8523620447)) (lf 3424565)))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 999903581552459918) (lf 117658348077086) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2089151) (lf 1130538756333289492) (lf 2089151) (lf 2089151)) (node (lf 1585337444088905808) (lf 7231952420594004721684) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168319113) (lf 139649520484396) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 1107975678689460260) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 107764488110136) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175837705) (lf 112159850332176) (lf 26939175837705) (lf 26939175837705)) (node (lf 93089501971846011145191444) (lf 139651399532616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535388905489) (lf 1130517868967493702) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577781975) (lf 1062963868517138480) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421443301511) (lf 9371720694350722990108) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639145) (lf 137998104920076) (lf 12416639145) (lf 12416639145)) (node (lf 15101239449) (lf 882780298319101960) (lf 15101239449) (lf 15101239449)) (lf 3260681))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 7379517376979811090472) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 1130531059885998102) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 9003083046053221351444) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 6346382602065745772560) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055131661) (lf 109963242962996) (lf 26941055131661) (lf 26941055131661)) (node (lf 128656552321162) (lf 1098969578946330662) (lf 128656552321162) (lf 128656552321162)) (node (lf 1639370194860933164) (lf 129755660517446) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114358941221000) (lf 6641539518842936737816) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002839869819446395028) (lf 137998641618964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 1130537660848177232) (lf 16309199059) (lf 16309199059)) (node (lf 16443580601) (lf 9445840952411284226104) (lf 16443580601) (lf 16443580601))) (node (node (lf 7896026205551422750854) (lf 105563585773596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516123) (lf 1107970729880502284) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 8560181037701221892104) (lf 2056413) (lf 2056413)) (lf 3375389))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (node (lf 100616656707719) (lf 123156577386536) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 13288824902) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 7674728322658879438870) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 7527028265980833103888) (lf 95118293082253) (lf 95118293082253)) (node (lf 11476983951) (lf 105565330604086) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629957) (lf 130852286480432) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 135255903092846) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657363) (lf 98966247473176) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 137997836484616) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416773) (lf 1130538762373087342) (lf 16443416773) (lf 16443416773)) (node (lf 115457138711704186634747998) (lf 8707908146763358076998) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10268876937) (lf 6346436652957855711262) (lf 10268876937) (lf 10268876937)) (node (lf 2056371) (lf 891797947900542990) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 129751768203276) (lf 6241820749) (lf 6241820749)) (lf 3326245))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 9371765739143089799212) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120437257) (lf 17181139072) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 135250937036836) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961376916589078724614) (lf 98965710602256) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1369129474381381648) (lf 112163071557696) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 7449698319) (lf 1153059505665212472) (lf 7449698319) (lf 7449698319)) (node (lf 134705544077493) (lf 882796790993518630) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822230220957885309074) (lf 6346391615862070296604) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772715033) (lf 1130538755527983112) (lf 31339772715033) (lf 31339772715033)) (node (lf 14430134423) (lf 91268592222216) (lf 14430134423) (lf 14430134423)) (lf 141304291655872)) (node (node (lf 10478164998020038606860) (lf 7527091324072197799966) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 738675560972320788) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 127552879132686) (lf 6376054815) (lf 6376054815)) (lf 3178809)))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418941878276) (lf 6641602578033813061672) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 11806208975238779568176) (lf 738675561106538518) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17248821457) (lf 7674728321559367811092) (lf 17248821457) (lf 17248821457))) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 828755251310133384) (lf 7822239241346715402292) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 1130504672680280102) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 129754720993336) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389073414974177288) (lf 116557896908816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99517816152213) (lf 1671244) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 1071965573368102982) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372058511608756486326) (lf 7674728341350577111096) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488019) (lf 7527082315773431414812) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 1130511268005314572) (lf 12953526453) (lf 12953526453)) (node (lf 1843401) (lf 1152996279987863560) (lf 1843401) (lf 1843401)) (lf 3178765))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284316102788) (lf 105564391079976) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11953940561512800755716) (lf 1130538756467507222) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315726437) (lf 101165136543766) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 7379400270195359711248) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 112162266251316) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1153059504457252902) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 140750776959046) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14161191059) (lf 7084306412609045069848) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 138005084799003) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 1130533264412213352) (lf 16309182611) (lf 16309182611)) (node (lf 2105529) (lf 9076689904751377694788) (lf 2105529) (lf 2105529))) (node (node (lf 31337759301641) (lf 7822338307344378200092) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558540946620442) (lf 698140415144149006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 8560226073697495678984) (lf 2056415) (lf 2056415)) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981128999046) (lf 139649252048936) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117661167575174) (lf 16846028880) (lf 117661167575174) (lf 117661167575174)) (node (lf 16443547845) (lf 8560226081394077073430) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 6641602564839673528336) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040386703) (lf 112162400469046) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898132676) (lf 882806692436803640) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880243) (lf 747687701318516772) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 7822320290746845429784) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 1130511267736879112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 6789032397843495747592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358953199) (lf 9445777915210640457808) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269787) (lf 92369580261406) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 1044920335231418382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 7674584201973245181964) (lf 15101305037) (lf 15101305037)) (lf 3260711))) (node (node (node (lf 79791760605869319544422404) (lf 3342709) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 105564659515436) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532530700077006856) (lf 90170355744804) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257831) (lf 107763280150566) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956871) (lf 100065222246416) (lf 9731956871) (lf 9731956871)) (node (lf 12148170899) (lf 116561118134336) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407054918) (lf 1130517868833275972) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 69826975031351) (lf 9445561719338782097446) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 6346436651858344083484) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 1130481581190922252) (lf 35737953443865) (lf 35737953443865)) (node (lf 16577650839) (lf 108860778528776) (lf 16577650839) (lf 16577650839)) (lf 3219847)) (node (node (lf 846763051944411276) (lf 7527136360068471586846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523358271) (lf 85222083657748) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 7231799298206673846292) (lf 15101321431) (lf 15101321431)) (lf 3359035))))) (node (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 7896107270340352737310) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 1130512368053829652) (lf 1581247) (lf 1581247)) (node (lf 17114587295) (lf 107762072190996) (lf 17114587295) (lf 17114587295))) (node (node (lf 110510650499207) (lf 3309943) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 7822338316140471222316) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027399367) (lf 891802896575283236) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 13153894448) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 7822284257551779889168) (lf 1187857) (lf 1187857)) (node (lf 1089971177462849682) (lf 1572928) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5436448841) (lf 1130534361507938372) (lf 5436448841) (lf 5436448841)) (node (lf 13798732086115580952630) (lf 1062950674377408560) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 47832447000599) (lf 92369446043676) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974313) (lf 10403020812) (lf 101717107974313) (lf 101717107974313)) (node (lf 14430150809) (lf 738665108900970504) (lf 14430150809) (lf 14430150809)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3391821) (lf 4630618117) (lf 4630618117)) (node (lf 99517413531813) (lf 94569274638376) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 1130504671606538262) (lf 106115624304824) (lf 106115624304824)) (node (lf 942183) (lf 8707754996888236507156) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 7084234350616960499728) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962452104) (lf 7527136372163099492404) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560226109437932765320) (lf 936839992360697894) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 127556503011396) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114908697059465) (lf 6198808653873847435288) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025317) (lf 139652204838996) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734800) (lf 1153059506604736582) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105591) (lf 8560181064089500958776) (lf 2105591) (lf 2105591))) (node (node (lf 118209782210711) (lf 7822239228152575868956) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526441) (lf 1044920335097200652) (lf 12953526441) (lf 12953526441)) (node (lf 761939) (lf 9445561702846107680776) (lf 761939) (lf 761939)) (lf 3457297))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 1324114369164148775) (lf 109962437656616) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 125908377247941) (lf 16845684774) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 134150485868566) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787531) (lf 6346391609265000529936) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 1474612) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 108862053597232) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307430383788) (lf 135253889826896) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 46731190509587) (lf 7822194189957278826520) (lf 46731190509587) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 1130481580922486792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 1153059508886437992) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007731) (lf 9445669822222513602628) (lf 1007731) (lf 1007731))) (node (node (lf 1261038683667218440) (lf 9371900838335818137628) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2056381) (lf 747682759824424974) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 7674512144379207122956) (lf 2056395) (lf 2056395)) (lf 3490079))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 7896017206044386557996) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 15973179502) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 11006246948) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046280383705464964) (lf 94567664025616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130854635749518) (lf 117659958689846) (lf 130854635749518) (lf 130854635749518)) (node (lf 8707854109071898083468) (lf 1130517868027969592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13724904574675183108148) (lf 1153011673150652452) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136316053) (lf 116558433779736) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 1044920334828765192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 8559955857719852957704) (lf 52232641372183) (lf 52232641372183)) (lf 9408965512754617893054)) (node (node (lf 1286299) (lf 9371720695450234617886) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 1098963530759962638) (lf 4094074909) (lf 4094074909)) (node (lf 1008927826794610844) (lf 8707691942095406694412) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 112160789856286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 1130531059751780372) (lf 12819292319) (lf 12819292319)) (node (lf 1585337444088922204) (lf 135249863294996) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168335497) (lf 117659287601196) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512009) (lf 1071946881670430756) (lf 13490512009) (lf 13490512009)) (node (lf 57731139051561) (lf 15838576688) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 26939175854089) (lf 7527172381168909221904) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864357) (lf 112163608428616) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 1130538759554515012) (lf 5436416017) (lf 5436416017)) (node (lf 17114783975) (lf 936857579513495600) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546404981246148614) (lf 7527046286976412385308) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 747682759690207244) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761433) (lf 7231871349203642138632) (lf 1761433) (lf 1761433)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 125906229469349) (lf 7822230227550390878248) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922744) (lf 1130512368188047382) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925349) (lf 9002947938064399990804) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 83572547584016) (lf 13624270987) (lf 13624270987)) (node (lf 1400971) (lf 105565196386356) (lf 1400971) (lf 1400971)) (node (lf 15772262603) (lf 1130533259983028262) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 140750642741316) (lf 16040943819) (lf 16040943819))) (node (node (lf 936828446616682632) (lf 85772107743256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 2080894) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1071971070926241872) (lf 5839167571) (lf 5839167571)) (node (lf 17248985321) (lf 9076734934150581715000) (lf 17248985321) (lf 17248985321))) (node (node (lf 7896026205551489900690) (lf 7822284264148849655836) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 1130534357749841932) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 9076680864566774104072) (lf 1827037) (lf 1827037)) (lf 3277079))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 12282306727) (lf 116559507521576) (lf 12282306727) (lf 12282306727)) (node (lf 1026932878649892996) (lf 16845832248) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906709733) (lf 7305739397988488773654) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720901) (lf 86871082516496) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674252) (lf 7822284278442500816950) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724033677) (lf 127553751547952) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 135255500439656) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 7084360455804573614104) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 738675560167014408) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916693) (lf 1099009161364930670) (lf 14295916693) (lf 14295916693)) (node (lf 2056427) (lf 9002947965552190685254) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462601) (lf 1277980) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 1130504671069667342) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 108861046964236) (lf 6510321749) (lf 6510321749)) (lf 3227941))) (node (node (node (lf 13745036271621) (lf 3244399) (lf 13745036271621) (lf 13745036271621)) (node (lf 31338833174537) (lf 7084369473998944649260) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 16510050422) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 114360215797796) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 7527082309176361648144) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 109964048269376) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747471) (lf 1130534360702631992) (lf 7449747471) (lf 7449747471)) (node (lf 16443547861) (lf 9445777891021384646692) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283269) (lf 1245208) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 1130534357481406472) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104422856248672278) (lf 7674521149379438624776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249067201)) (node (node (lf 1286173) (lf 9371756724247253647390) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 1130485979774369812) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 90169483231246) (lf 6510338079) (lf 6510338079)) (lf 3359031)))) (node (node (node (node (lf 80273610948740) (lf 3293509) (lf 80273610948740) (lf 80273610948740)) (node (lf 8191210140077751713934) (lf 9371909846634584522782) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 1153059503249293332) (lf 17114325151) (lf 17114325151)) (node (lf 15101321425) (lf 7305739396888977145876) (lf 15101321425) (lf 15101321425))) (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160357) (lf 139649520484396) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 91269867372582) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 108863999754296) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361882121) (lf 112159850332176) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 116561923440716) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 1044943975603830854) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781943) (lf 1153035862406725680) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985504407) (lf 6715425576528734748700) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 828747552983023628) (lf 12416639129) (lf 12416639129)) (node (lf 1745097) (lf 891787497708060680) (lf 1745097) (lf 1745097)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 100066832859176) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 1130533258909286422) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 9445840932620074926100) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 6641530507245635469328) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 9371846808334429126708) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1130537658029604902) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 130855172161606) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1543675923) (lf 86871619387416) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 2056219) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 1107999867945271376) (lf 14295916691) (lf 14295916691)) (node (lf 2007225) (lf 7674737355146901635140) (lf 2007225) (lf 2007225))) (node (node (lf 1253401) (lf 7527172387765978988572) (lf 1253401) (lf 1253401)) (node (lf 1007679) (lf 1130538755796418572) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 8707754990291166740488) (lf 1810587) (lf 1810587)) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 123156577386536) (lf 12282290311) (lf 12282290311)) (node (lf 5839069255) (lf 13288562758) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 8560172038198548529174) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479126669) (lf 92368640737296) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040419495) (lf 7527172402059630149686) (lf 16040419495) (lf 16040419495)) (node (lf 121509793800333) (lf 138004682096688) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 135256305746036) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190675) (lf 7084369463003828371480) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 828747552714588168) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295802005) (lf 1130538762775740532) (lf 14295802005) (lf 14295802005)) (node (lf 115457138711704186634616894) (lf 9003056051943247773766) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12416393365) (lf 7379454321087469649950) (lf 12416393365) (lf 12416393365)) (node (lf 1400987) (lf 1130512367651176462) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 135249326424076) (lf 6241820701) (lf 6241820701)) (lf 3162407))) (node (node (node (lf 79790579942186610048679940) (lf 3195253) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 7379562415175108132908) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 17181925504) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 140748495257636) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 9371756716550672252944) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132547092496) (lf 112163071557696) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 7449862215) (lf 891820488761327684) (lf 7449862215) (lf 7449862215)) (node (lf 1103514964915290292) (lf 1044926379994775590) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230218758660702340) (lf 7822131141761518780444) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542185) (lf 1153006725885853704) (lf 35737953542185) (lf 35737953542185)) (node (lf 14967038151) (lf 9127198728) (lf 14967038151) (lf 14967038151)) (lf 3162371)) (node (node (lf 85837127663780156267462668) (lf 7822239229252087496734) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 1130493676355878932) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 135249460641806) (lf 1040479) (lf 1040479)) (lf 3211577)))) (node (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599370633253) (lf 7379472340983537303592) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 11806492703664705601592) (lf 747682760361295894) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942032) (lf 8560172037099036901396) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7379454313395251101828) (lf 5756068777307456864272) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962468516) (lf 7896026217641687826484) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638077641) (lf 882796796832153638) (lf 15638077641) (lf 15638077641)) (node (lf 15638257833) (lf 135252279214136) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389090457605750796) (lf 117657408552976) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322573477) (lf 139651667968076) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 1130534361642156102) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249001717) (lf 8560172056890246201400) (lf 17249001717) (lf 17249001717))) (node (node (lf 118208171532435) (lf 7822230220953321111580) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973658265) (lf 891797947766325260) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843353) (lf 7231952413996934955016) (lf 1843353) (lf 1843353)) (lf 3195149))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682362613892) (lf 7527172394363048755240) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11953940565910847266820) (lf 1153059503383511062) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852597349) (lf 107762206408726) (lf 7852597349) (lf 7852597349))) (node (node (lf 80999653353768227677749252) (lf 7822122127965194256400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90671650296583557193433100) (lf 7896161325630509187124) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344237589254090412032012) (lf 101165472088112) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833233580) (lf 127557308317776) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12013723795) (lf 7379454317788934766616) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 138005219033115) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089988771796639890) (lf 1071984265065775208) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1908921) (lf 9445624786226239815748) (lf 1908921) (lf 1908921))) (node (node (lf 31337759285257) (lf 112160655638556) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 1130485979371716622) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 9076734907762302648328) (lf 1826971) (lf 1826971)) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3228009) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 6715425585324827770924) (lf 1384489) (lf 1384489)) (node (lf 126457260597382) (lf 15570526312) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443547813) (lf 9002947939163911618582) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 6715389541134645952528) (lf 112711552835717) (lf 112711552835717)) (node (lf 104465014505614) (lf 9371864823832450269238) (lf 104465014505614) (lf 104465014505614)) (node (lf 8117504253868195217548) (lf 1130511270958104632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16309182643) (lf 6789149506826970382372) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657349) (lf 109961363914776) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 891797947497889800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 78074452492296) (lf 1761367) (lf 1761367)) (lf 141304358887647)) (node (node (lf 237595) (lf 6641602572536254922782) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 1130531059349127182) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 828739301008605196) (lf 15101304989) (lf 15101304989)) (lf 3309863))) (node (node (node (lf 79791760605869320014209030) (lf 3162487) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 105564659515436) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 137999715532836) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 114360350015526) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671497359) (lf 100065222246416) (lf 10671497359) (lf 10671497359)) (node (lf 16308936883) (lf 116561118134336) (lf 16308936883) (lf 16308936883)) (node (lf 12322848423588385046542) (lf 1044942876092203076) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13798732086116386390102) (lf 9445777892120896274470) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 17044108140563) (lf 6641584557038233780252) (lf 17044108140563) (lf 17044108140563)) (node (lf 11511025036863824265240) (lf 698139315498287116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116164759) (lf 114358336749576) (lf 135804116164759) (lf 135804116164759)) (lf 3227907)) (node (node (lf 990878240020267148) (lf 7896071241543333707806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 1130504671472320532) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 7305586274501646270484) (lf 17114603743) (lf 17114603743)) (lf 3391803))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3506497) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10551960965571011592206) (lf 109961766567966) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 936833944576983060) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 108861583835156) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325703) (lf 3342711) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335525) (lf 112161729380396) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 1130512369127571492) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 13288128560) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 105562780467216) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 1098986071620747332) (lf 6510223437) (lf 6510223437)) (node (lf 17114783987) (lf 891820483057057840) (lf 17114783987) (lf 17114783987))) (node (node (lf 30238650327059) (lf 9371702679952213475356) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974297) (lf 16845471756) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843415) (lf 7305649318299359805448) (lf 1843415) (lf 1843415)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 3457357) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 6715425583125804515368) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 882790749182656534) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942187) (lf 8781541973183208931348) (lf 942187) (lf 942187))) (node (node (lf 80396297311661228071944203) (lf 7526956208386795044880) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1417387) (lf 7822284277342989189172) (lf 1417387) (lf 1417387)) (node (lf 630859) (lf 1130517866820010022) (lf 630859) (lf 630859)) (node (lf 7449976939) (lf 129755526299716) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 6641530511643681980440) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915996881045) (lf 1753174) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329702032) (lf 1044949473161969744) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001657) (lf 9445624779629170049080) (lf 17249001657) (lf 17249001657))) (node (node (lf 118209782145159) (lf 7896026204447548293148) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526425) (lf 1130531059214909452) (lf 12953526425) (lf 12953526425)) (node (lf 761931) (lf 7305793433487435923464) (lf 761931) (lf 761931)) (lf 3522833))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 1324114368224616454) (lf 9371846801737359360040) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 117111747289221) (lf 1269808) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 135249997512726) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 7084261372214724771856) (lf 95118293049483) (lf 95118293049483)) (node (lf 846771849111306380) (lf 139650057355316) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 138001997414448) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 140751448047696) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 94568200896536) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 1130485978969063432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879316) (lf 1130534364192292972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007723) (lf 9003056050843736145988) (lf 1007723) (lf 1007723))) (node (node (lf 1261038683667202056) (lf 117658213859356) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564851) (lf 1130494775464869902) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 90169349013516) (lf 1663131) (lf 1663131)) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061863) (lf 98967589650476) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259987013) (lf 16846274670) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 101166076067876) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980976582794) (lf 9371720687753653223440) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176328683662) (lf 1490998) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436432455) (lf 1044936279022436408) (lf 5436432455) (lf 5436432455)) (node (lf 1675403389523623988) (lf 8560118002699601379364) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 99516339626117) (lf 9371900836136794882072) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1130531058946473992) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 82472499068936) (lf 65426780905495) (lf 65426780905495)) (lf 2105473)) (node (node (lf 1302683) (lf 7379508364282998194206) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 1107970730014720014) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 8707800028486463782924) (lf 6510338135) (lf 6510338135)) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 116558836432926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325175) (lf 1130533258775068692) (lf 17114325175) (lf 17114325175)) (node (lf 12987084341976450695248) (lf 140747421515796) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160359) (lf 117659287601196) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 1098968479434702884) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059760200) (lf 16509747248) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361898505) (lf 109960827043856) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864341) (lf 117661166649416) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 1153059506470518852) (lf 6510223377) (lf 6510223377)) (node (lf 17114783959) (lf 1044943972181000240) (lf 17114783959) (lf 17114783959))) (node (node (lf 87421443301523) (lf 94568469331996) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526455) (lf 1130494775330652172) (lf 12953526455) (lf 12953526455)) (node (lf 15101239497) (lf 9445480638052814864392) (lf 15101239497) (lf 15101239497)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 98967321215016) (lf 125905424130181) (lf 125905424130181)) (node (lf 140750441906360) (lf 936833944711200790) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990885) (lf 9076734914359372414996) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 5829873768000938803216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1925291) (lf 7527172400960118521908) (lf 1925291) (lf 1925291)) (node (lf 13758980235) (lf 1071947981182058534) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 114362497499206) (lf 1941613) (lf 1941613))) (node (node (lf 114358941237388) (lf 85772107743256) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424759972) (lf 85221547401228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 1130534362313244752) (lf 5839151123) (lf 5839151123)) (node (lf 2105589) (lf 9445777902016500924472) (lf 2105589) (lf 2105589))) (node (node (lf 7896026202252887867526) (lf 7896071240443822080028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 1098963530625744908) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 9445615746041636225032) (lf 1810643) (lf 1810643)) (lf 3326231))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 11342766215) (lf 116559507521576) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276696404100) (lf 13154607172) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443580645) (lf 7674674279463350894614) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 6346436645261274316816) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 7896071254737473241142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 138004279394352) (lf 121510062301325) (lf 121510062301325)) (node (lf 139654017663206) (lf 140753058660456) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801187861) (lf 7379508360984463310872) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1130494775062216712) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804037) (lf 1130537662861443182) (lf 14832804037) (lf 14832804037)) (node (lf 2089087) (lf 9076734941847163109446) (lf 2089087) (lf 2089087))) (node (node (lf 10268893321) (lf 139648446742556) (lf 10268893321) (lf 10268893321)) (node (lf 1466539) (lf 882790748645785614) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 114358605185036) (lf 6510321741) (lf 6510321741)) (lf 3260709))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 100067101294636) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 16509788278) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 127554355527716) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140973579) (lf 7822230214356251344912) (lf 1140973579) (lf 1140973579)) (node (lf 35737416572945) (lf 7822338327135587500096) (lf 35737416572945) (lf 35737416572945)) (node (lf 7449698375) (lf 1130537659237564472) (lf 7449698375) (lf 7449698375)) (node (lf 16443547829) (lf 9445840941416167948324) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641530511650192507012) (lf 139648178307096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558569) (lf 1098963530357309448) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104422856248573974) (lf 8559964864919107715080) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141304358772929)) (node (node (lf 10478164980977407000588) (lf 7084369466302363254814) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 10403086356) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 107761669537806) (lf 778327) (lf 778327)) (lf 3424567)))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1294366) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 10403102742) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 7674674278363839266836) (lf 17248821471) (lf 17248821471))) (node (node (lf 110512261177481) (lf 3441023) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 7084369478396991160372) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012101) (lf 137999849750566) (lf 15638012101) (lf 15638012101)) (node (lf 1621353597059530792) (lf 114361557975096) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 44533509398541) (lf 9371864802941729341456) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740181) (lf 117661435084876) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750363153) (lf 1130531063107223622) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 1153049056546455600) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171548823) (lf 7084360458003596869660) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703145) (lf 1130504670935449612) (lf 106115288703145) (lf 106115288703145)) (node (lf 14295834777) (lf 936823494652854280) (lf 14295834777) (lf 14295834777)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 810742502202318980) (lf 7379562412976084877352) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412128261) (lf 1130534358420930582) (lf 46734412128261) (lf 46734412128261)) (node (lf 133056612319460) (lf 90170020102166) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 42333143965709) (lf 6715317483540607893520) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 7822338320538517733428) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 1107976778201088038) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 134153707094086) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 6641584554839210524696) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 10402881584) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 1130538760359821392) (lf 16309215443) (lf 16309215443)) (node (lf 2105577) (lf 8560181070686570725444) (lf 2105577) (lf 2105577))) (node (node (lf 13745439023113) (lf 7822320292945868685340) (lf 13745439023113) (lf 13745439023113)) (node (lf 352283) (lf 1153059502712422412) (lf 352283) (lf 352283)) (node (lf 1827027) (lf 9076689871766028861448) (lf 1827027) (lf 1827027)) (lf 3440925))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 15503646887) (lf 1376296) (lf 15503646887) (lf 15503646887)) (node (lf 12027736550504451858438) (lf 16845946950) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906676933) (lf 7674737329858134196246) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 92368640737296) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040419471) (lf 7896107283534492270646) (lf 16040419471) (lf 16040419471)) (node (lf 130305886822541) (lf 138005084799024) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 140753863966836) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 100065759117336) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 1130504670667014152) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416725) (lf 1153059509691744372) (lf 16443416725) (lf 16443416725)) (node (lf 115457138711704186097745982) (lf 9445777909713082318918) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12416393353) (lf 7822176178857304195102) (lf 12416393353) (lf 12416393353)) (node (lf 2056363) (lf 936833944174329870) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 140746884644876) (lf 6241755165) (lf 6241755165)) (lf 3211559))) (node (node (node (lf 79791760533807327459983364) (lf 3277173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 7822284272944942678060) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 747687708499165220) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 11140464678) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 7084369458605781860368) (lf 9731956875) (lf 9731956875)) (node (lf 3691421747) (lf 9371864829330008408128) (lf 3691421747) (lf 3691421747)) (node (lf 6375923727) (lf 1130512371275055172) (lf 6375923727) (lf 6375923727)) (node (lf 2023543) (lf 7231952430489609371686) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 86871887822876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542169) (lf 1153059502443986952) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577650887) (lf 101164197019656) (lf 16577650887) (lf 16577650887)) (lf 3187075)) (node (node (lf 103914386137229) (lf 100066161770526) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592311) (lf 747682760227078164) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 140747018862606) (lf 778271) (lf 778271)) (lf 3277113)))) (node (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923201055662084) (lf 7527046293573482151976) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 11806492703664705601584) (lf 1130494776001740822) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 843877) (lf 9076680871163843870740) (lf 843877) (lf 843877))) (node (node (lf 7379454317793297612932) (lf 6198790635077291409424) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044928033423917192) (lf 100067638165556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027399305) (lf 1130511269750145062) (lf 14027399305) (lf 14027399305)) (node (lf 15638241481) (lf 140749837434936) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457605734408) (lf 1179664) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916265447589) (lf 9371909876321398472788) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 1098987171132375110) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023669) (lf 9076680890955053170744) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 98966515908636) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 1130512367516958732) (lf 12416622761) (lf 12416622761)) (node (lf 1646745) (lf 7305739390291907379208) (lf 1646745) (lf 1646745)) (lf 3244301))) (node (node (node (lf 13221798021) (lf 3473755) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631049348) (lf 7822320299542938452008) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565911115702276) (lf 11007123492) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7047258181) (lf 108861718052886) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 85771570872336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 9371900851529957670964) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 138001057775664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 129756331606096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 92369177608216) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 698134917183275016) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 1130534363923857512) (lf 1744981) (lf 1744981)) (node (lf 1153056760913526968) (lf 8560226106682844512324) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10330428896601853558792) (lf 7896161312436369653788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548467) (lf 10403037198) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 9445669789237164769288) (lf 1728715) (lf 1728715)) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3260777) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663461) (lf 7084360466799689891884) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575462789254) (lf 16846225512) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15369543845) (lf 9076734915458884042774) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 7379472327789397770256) (lf 112711552966797) (lf 112711552966797)) (node (lf 130854635782310) (lf 116560447045686) (lf 130854635782310) (lf 130854635782310)) (node (lf 8707800064226900869260) (lf 891813891691561016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056519836713138) (lf 8560036937906308562980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339658901) (lf 112160387203096) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 1130512367248523272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 81372987424776) (lf 65426781003847) (lf 65426781003847)) (lf 9445881521099734106302)) (node (node (lf 253979) (lf 7822194193255813709854) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 1130533258372415502) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 936825693676109836) (lf 14832804045) (lf 14832804045)) (lf 3326247))) (node (node (node (lf 79791760605869320014209028) (lf 3211639) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 7527172396562072010796) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512069) (lf 828752501791981604) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 127554489745446) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 9371765723749927010320) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 9371900858127027437632) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879407054862) (lf 1130531062973005892) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13798732086116386390070) (lf 882806686598234160) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 17044108140551) (lf 7379454319987958022172) (lf 17044108140551) (lf 17044108140551)) (node (lf 11511056563710617518104) (lf 1130484879725854732) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 135804116066455) (lf 127552476479496) (lf 135804116066455) (lf 135804116066455)) (lf 3260675)) (node (node (lf 990895282651873428) (lf 105563719991326) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341879) (lf 882790749048438804) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 7674521155976508391444) (lf 15101321375) (lf 15101321375)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p31920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c6338905480ff1aa435f407d80fa000403f50c586aa096a861c01f0879430615886bea0831ed43df480f855e0f6a382d041101d1c0638286250e0142fe33c848b08b942f601e90bc9ff719cc12447998cf63fea053c799014d42f624b844ea08f06ec19d904700f942ee01a9014a173216434950b7882a1814108486390c61f7a846c33b061e1fcc84650b58012196c2a9844ea16715540b850b190861f72856c81d215a1a3a857c5b909b542b64218860a157120c81750a980ce3f1a853c6d30cb618da852c65b0aa640c2851c3432119218e3ff88630d21376e00e80191bb54286337856708ad427e83c804910c2427603d879590861e5284dc1cf00ae027a84cc68306c7016c22f436186c20f1c1b15097805a04848315095867a09bc12490390d2d424e2bc845ea123003400481a8a11f00240d5508d8cd2013c12447db826a06e419d8249031a1f6c3d6c86f0f59422e14c84a301410cde030845c86670cdc1df8332a113077c3a185eb08021d547b582089f6b019c7da50878c521bf442a888d10fd2ab65568a5587ba0f7c53441b194aa1da452d41ad836200440d64ff78e223fda842d085210e39bc13c8e98a10f09f41428e66a10b35fc6bb827b1ae1420e76b8e750622383a840c037046d41fe1fc85ed201925561bc836b06ea255283ec13702dd1b1600980c91ef91b06362862d0d8141ee0fe81371ef941e63338694a0ef197c11f507581520382839c40b06b541c609b81aaa0df1ffc431506d80460aec10f506b826e05d2831c0a901c93e1e0f38f870b9105660ac9062a0d30e940515067868e419644b87ef91121fba831c5e1084508060f28200a0c302a4071505f83d60794071505d8a661b7a82dc85b10eb223443a50598152040a82bc2a90029415619e8248a0a71014212505180a6115a43bc7cf10de21da827c2f907b541361e183d5058d412e01e8170a0931a0431b504784924116429878c8ae704fc2b9853ca08701e43e5c7cb208322343c7503f90ba1f9e44087e6a07b1a4c81dc2472073214c42c503791161f8a40cc0791032222c3c650358022004c081503388ee11ac5af4c1199de0c2c608482d911220b2818c499205f00cc227502d8c6e1d2c36c85c8a0570f8420e50298f92409e4458818a04b40948138e7f04be39ba813c27704d6398a812ce651d16099473b5023800602fa810c33d1465406e3a5901aa03f18fc238843aa03b1e7c3e6501b8daa172280cc30b0c82009c11047f386fa1f5444587f2a02f405c08b81091be1405e6e181111b9d405609b8170a027129c2e784bc81d7181420a876281cf039c00580ea9ef310347bc500da01a1832808c1df07fa0604104500f8c1e403620f900b909a213c403421183ce0842217c5cd0c1105e62b687870f8105ce0b9800d02f110b6018865d064a0a4c11e40a3885e0ef421640a181460024050477b807a112a3bcc0070ef61de2804c6ad0965401e3a487070ec216dc36f50058c1e1d5c801c89110891ec644487b0a003104c3b24fff8ca211227fec65305161a927fdc353051e096a7fcc641043d3fde207875e9feb198c34b4ff386020f6a7f8c2f906b93fbe01e81748feb3f743fa47658e921d923fbc86f0fed38e608980451fe23fbc71c4ff1822601247434fef9fde011c02081151fb239f27f7c113022a3a2434380411fdb121422e4feb807e0052269c65709a611227f4c4811fad3f9e7f186948f5322343d4486b911621aa3c1c78310f13f965f18be10b913f8e7ee885a9fc3197c01f844c9fbf210c40a4fdd911a1f2a7edc369126d3f662bc848508b53f5e33c845c9fab15e4242845e9fa704e41ed4fd1826e1f4e01d832b02e91e163c287d2815f07ac0574fcf816e02e44c74fcd8cfe3f1634382de8f8f3e945e4478b8f8e183c3c588508f7b3f143de4fcb8d8e0b8a7e4c6a90d9d3f1e343845c9f8b224c4224fc382d2056400a4fc1854e0b8a0ffc5e103fd3efe34384609f5b07947d64fbd87da10aa298c5310ab53eee408879f91021e7a414c8931051204e0a888130f5721bc3d548679102219a7dcc5db09b93ede446880e9f6b1a1c12d4fb38876219c44088109f632114419c89310653ebe3da88468fc3223c3f04837909e20da3c3c78710693eb62f183ed04013eae40a88430fa13d862f18f608ebf1d243af4fa98d2a3e9e407888d10b53e960f381eb02053e8e35486bc9f430a9c16f4f9f854e1ae411482c89f3b18cc31a86ce9f3718ac31686ce9f330fac2124f97874610921ccc3991ecd0d961b283cf05cd3e5606d82009f270a9c1664f918faa222c4064f8f895e17227c6c05d02053dee1fb8f7a8f131e243d2811c9f17200c3dac88f0f693e2611283ef058d084e08082129f0f04fc10847e9911e1fa27c2c52d0ad93e0e17c8f81854e0fbc1ed4f7f87e2057c2114f7d840207f41f881749ef70bdc1a34f7983ce06541084f778cb6113a7bac7c910a7222c3ea48098f1620223bbc77710a618a27b9c13700293dc60f382129edf20047b6c8930f793dae44c87c5909e1f12448c89311213da621283bf06b90e5e1cb8f6787d210927b2c3ef05913d8e448889310013d860f280df07e608027afc5e90c1d07fe0f2816103fd108e0f281fe8843108c1d684209ebb07742e883e103e1184e0ef85ed07f20822308c4ad09b5168e30985a30c21) (ReplayFast.packedGroup 6 0x1e141105037809a19a481b42c1858208da8d5c669231d46a67f38ff8a34f19ec32991a584b608f41a7823aa347197c11e51a182fa1dd28cfc65f047546760188236a33740643208fe6a3333f7442d86908f9f3f7411047ab8f561f3a8cbc033093602728cac55702e9464e0af919187e2178c211518f80561904349885b1f6e3f7421d821f096a0ac484b518d8c821a5288fc02b087a088429f911ea07319a481c44e58cd209c412344df89be16c4272518b8ce6014c8c4c853048d461e31f90f7227137b6206835e8aa3216c7db8509203d15362a8854c8d331a646f65185871a10928c1c4b50d754606306877f108d3fbe09b8feea2ff0be4196517d855e18da8bdc6310d7545e6203842a9f77190c0528025057202fc7dd843aa26f12dc80f46998d3244da8bbcf9d0e3542b631d90aca2eb1ed47ae5173878208028b8c63b0d1d441e0279106a2df216c3475039a07244fa8b6cfb710b61a5a8b5c41522d318147b84699891a1a628b3c5db09b545964308696a2c7056c0a051618c7a1a5289cc02522712b5e323843c940b27c4502818115ad27c60c2818313e1457e2aa844e93ab24f4520818313a94576148809ea2b700cc328844ca2b316e430e5137a26e39b2773c3ed08453b7e17f81409dbb3b7c7738edd04d63b828abc5e303f92c2e2a18b0aa2ab16fc26e46999bda39b48a891368d2f1a6430f8696841f17fc10751538c7a0b422acc5591eed454602d845aa29f016c809514d852219ec352514b8c0a08528a4c4af015d321e6428c870b910d962058364a28f1e043ee5145897210ea8a1c64d0d4940e681c913ca28344f431f802910b63edc21e513f809a19a4123513d8c7e1a4a89dc67f08bd42c642c8690877742c47fd430985660c241dd51398972407a89bc4eb1cd5449e32b844ca2371a8439487310dbe18da88bc6750d4a1dac7cd511581820052880c40d21d717fc7b850e38972009431f8fa9203d437602b90cd839e026a84fc5dd03f93b7e84f8ee304ce3b7a84fc26f05023b6a84ac63f20f141ee31d8690a08f1a1c22f50138cf2117a7cac5d10c193df633490949ef711bc84f489384da411a447c1e520f522360f28f7c911719a489348898c76446a441c669222d21c6334911490df125c8754857808644023f9c0470fe5213e02390e2909b014c866484380a64372420c507202507c60ee81f08417077c105483f8bc63e520f9c1dd03e507d60ee81f483df07740f7480b86d23dea104c1df0411081e0ef82068427104410947598e861d623aac7430ea91d4e3a187528eaf1d0c3ab47bb90161eea3d3c80b0f4d1ffe427884c8f2f1ffc3cb478190861e0240ec84310391e8642187a0904f21c4413482190e220823d2c8710f491fae44487ea8eff223c3bf43bb911e0eea053c88f014d209644788248ffb224c3fe47ed91261fb241ec86f11051e76446879c8eeb222c3ba462990ae18a22d5c8410b5520ee41e85aa907320fc2d547fd907216aa3bfc83b0b550eee3fe83ba800f1dfc003477d8efa001a3bac775000d1e063c08006a1a70794869508b83ae422a7fdc0531ff541763a5905ca0db1914836501984f640627ccc4051f313f660328fd89fab01947ea4ffd8cf63ff20a0c1e902811b7e3a586de8ec31d243b047638e921d8a0fdc1e503f507f60f281fc84070794101420f83ce083a10ac1e7042908360f3820c8f33018c3cc40eb8e9203aa89ac4cd089944ce1e783c906b944c60c7801485a319a4889824885970b2c1e082d0a25f1a1c896c48d08b944ae241845ca253004c070512784d640f2892c05b224719fc22e5099891a15dc84c4f838d521aea40ac65710290d3e2058f8285ab0a3402c868105aa0b641a751218d021b3a88fc30702e9447602c828d21891f7e3ff87dea2370a04349510784de441a88cc4af09c10d3e12d834f07b5445e13586968f5f1b442b383430f5d431e0198499213540063009000a00b17ac802508d84de42323d7c18d0e06431c3d7511584de19c4889d0390d291b162f186c4a2231b44381888310de217c348510f860e05427dfc0651f7d443680d85c9221704fc29e510980ce3efa883c669219544160838078906b16ac41a88891079440e1a98fb4a20319a487150ff8c7e43f63318692a1f7044c03c50f98c7a41e2862c685218943de7d39078a0df1e5c8378692a1eb41bc3cb50e583a24392879d04500e943c63ef86290ffe215a849c065212515362a685c88fb7013c3ed50ef8cf2016c22e437f84fe10641bf50ed8cea1a923f9c1bd061e1fca432c88d10c943ae01986512062166404f48818c8e150c37247f384da0cf43f986708f47222c3d1486d910221b2874c2b90c8612ec86747d58faa0bc2873c1d321cb00bc04f50bd8ca242f243dc7df0dca1ffc43d50bd8aaa42f23fdc8930ff60eea871c269048d438606f8170a1bf193403f50dd86763fea86dc1d3005e026a86cc679091e117286bc71706c143560e4809ea1a717840fe5037848e0bcc3ead0370fa943461e082dca1970cec12448158072432a190c81d102a1c0a18bc321062e0f6a867c6a70d69424e33c848b21250d461a883daa19b0d0c8508ffb216342c440e50cb89ae113226ac4d5098a1722864c6a90d9e1c1c31b50c78ffe221a42ac88d10aa18a240ac84311091e0e3c1881490fb222c43e5055808e)) (q (ReplayFast.packedGroup 6 0x1f9c1785361808e19a49a1535f88c611dc9228d14a6bb2f4c16d8ca0a6b70f0c15c83d5059a2a429acc41914f54d5e39e829aa6ab10ec9a9c70500f13eee25d8fbaa6a307ac0f383d50796040c17147e59fba1f929a7c35321214d360f481e7036a06f40db8c7f18360d4c0d4534b861a299a9a4c10905e14d1e2bb835ea68b0f541e582dca6873e9408291d2a683411403c533f87f2107299ed33d04ee09ac63b533d9912097c654533b8c461a4299cc1251f494cde3968760a66b46243e4533383d207ac00a53318092199c90a532f84ee46a2996c03100294cae0f581e700fa4974082810316f1487e0c1820687571a1c033921e82c305ac0b083aa900b02ec0f947ef8fde2012994c5d1253d4c9e0ce81a300294c962f5874303ba17443bf530186564c02991c2eb00de047a990c40d0c060694108531f8ba23d2a98ec40d032a08320cbc603032e084298dc40d0342083298cc5d11e963ebc30653178a1e17a498ac5d11e964c4e7d7860ea62303c4287820b0f7a168a987c5a3023a1e9e3d38850a61b196c2ac844f2617036c101530984164c1e3de860c9e970f9c05a81f29e7f17ac2f68a029b773cfc6dd84691e954c1623284731b3d4c0e05880ed025d4ade1e083bd049e4ada980c65d047d4bfe127829a8793104c172c70f0c021d82170c2e507920b82975c3f125d54bf629687fca5f709341b052f98ba620e297bc24d25eb44cc16f47638bfa1dac2098762a5e717747bf52f181aa07f2977c53902813e5e2028f96a5db10042fc8756a5d7057c0fd52e98cb208ea973c40507314b9636c853c9f9703b47e552e3880a4b861cd8428a5bf196411c52dd8e221d8296dc0d51f5917ee2fd861ca5b305ec2b652d784aa41ca96ac3fb0ea946162019184a5a7141c30452d1906e15b2966c0cf25994b3e153841305c54b360618014a5970be419852c98b721382963c4dd258b195c22752c38f1e01da832d0650ea94b063f787c0a57f22443ab52bd8a6a050295dc2631de94ae612a92b781f60b72418c7bb10614ad606981fb059a0b1c0ae865904794ace112832ea563129c27f52af80be0052956c3a701454aae3ff8608a50b0a4c94252a988121db421551778cfa45da953c403071e1092952c403071e10a2943c411250d4a8e3418458904f1dc441392a187d64a4a94fc14903e14a761e782c8904f1dc4413529b82d6108a413c82725330fa494948278a36209c58d52978bba3b9a413ca91094e2b1441389cd07da1dc494948278a3a140c0f688270b222c8294ac6fb0ea94a4e202842a904f174c58889cd086602ec948882709794a461f185d3017607d60a781f4a51f0e8c051528d8ee241a2945c0fd05c54a267cd90eca50f17fc07e8f70904f209c3dc52858062027a41bc83711314a0e32e8238a50312cc2e4527f81a6080293ec2c724f70aac35d5279807a449a93bc40307063d9a93ac38f014549ce01d8236a4e305ec37b835ea4df093416e526d8ca608e2935c5dd040149a6032845aa4cf192c8e35265839241c2931c65324c300c411d525f84e6471a8a7c48f229d0df68eb830d06f94976021810d00e9496e0de91c50f9601f28cac137039600d48ca41f9806a05dc0f281f90b91496609b81cb035d3dce02e8f72a4af046403e52558ce6091a929d1c70226410a928c23f01be05ca3e9c5570fa5493e00e81132086484271cc07b1c7201f2926c6692319492e03c879510c241e2924c419014628da923c5fd0ec149160309122a48719d4920c6530d492b5e2a18ad6a47f007c7bd523d8f2a21848e5523b8cd21a5291cc043246f1e3442984e4a46b00dc11d52338676090a918c4770d2d48be185821aa3f3197c8fc522d8af21182915c79500f148a613a8649062201d43e58220a3bf00ec8ef511f8c96447a913c6031ee14896145823ca44704c4073522188320e0290fc65f007e469290ec06306a6096a90dc03b0cba0cac11e496b8a0e25aa90cc0390895457e23f915ea42f007c90ac0790f2a218489e52138c8241e2908c641238d483e32f803f08a148360559008a417459403e520980f245963ca9164a40f199c237801d240b19048fa5203803e01ea8fec06723f948062e491ff827614f28fec4610b1611727f3c6410cc63f9c8e350fd8c8243f2882c01900864412881c287220547ee2bc847f208d47e601f844ea3ef3e9c21d51f5a0de01e22b8c5750ae217223d5c7ab04413efe2bc8fbea3e711f489a51f18c7e47928f7c5550ef547b632f8491226947ae325843b043e12d41589062a3d319442499134a3cf00fc8d34559807a156289ac0392269479621e843b0ba614b441cc4bf104e20e28f1c2b505e1478632491c6a34f0a2c8d351df852a194c8eec3230479476e0338fe8a3af0c348eb51d98c9610ea8e7c679239d475e3248220a28b192c8a247f585f20d7a1bec7f506f91eae3d58150a3ab19b412351d380f247468228246a39f121c19b42c1863e0b028e6c059013d472e2358692a39312e451e4fa99f5210ea866c055024243328e3c023056a087a8e2c029061608828e1c4a300620a5c84d50cb809e432a8e0c57922a146fe416883a8f9f1f3c42d51bd8cbe40c28ddc2f908160d7a81fc2f1207e1a5a8dcc62b08b946de315823aa36b015c0e6809ea3670a5c0188059234d46c6329823aa35f1a1c89551ad902e) (ReplayFast.packedGroup 6 0x313c2348c52a4230f0c1e584249f8b0f541e58fc505c5353668f8d4d09f22f928d0c6c126b52dd65b78b9519be336c63f80490c96494a5b7c27504fe31fa59fcb6107aa0f2c16f8c4716c24d6c3268b3f0d821af43188b6f07aa0f2c1718fc50d4a0a3c59f8c4705162d3415a872d16e9407680e80be96df0f541e5913b05c62dbc14786a51f8b14647d24b6f96de0a2c7e24b6f96aa2dbc1e183d1169a0cbc15a934aa2770f541e582de9f8b0f0c1e8926d266600ec1984ddb87120cc25bacb5507860f2c5ba842726b130be00e801917112dae01d930096c326d462e872926b61aa42de83cb16ba1cdc3b04b5d8cea1b3a5a1c46307a2170c5ae8469168634525aec46307a2170c67e8b438cea446c35249b5a6b60f540f483c303d626d45b58b4316b23fac1638fc696b3118c8918b5908ea11bc9984b5996ba119c5ac4b43a6b62dac35489b508c6311c1ea81e9078607ac7f386571fd60b1c6178b3f169a2d8415a802304ee484423587cd16ba1e7c9228b43202e12d43614c2f87860f540f581e9136a3f9c7f582c716d6118c62381e7050611dc23793ab1742376c7368d11056a4844922913b0f921f440968bd70af21e5446280a5008630bc8d0925c96d726d40f481eb16d63f147f58fe79fce11d423b8cf89fcf2d842388b589f8b2dac4da8c471f8a2cfc5a68b61056a09dc908811726c93f16141847727562e849b38e6c96d726d42318c4726b63f9c5b5847508de3f145c48b99173a007432b84cb24f211246a88b7d0aa64e845bc8baf008648a40da81b7275d3f167e292178506171c2de85b50b86321c68d86412422198c8cc4b6b9fce311c59f8b6b169a198c3208277233248427f3c9b508c60f540f483cb03d63fac7f38b5908ce2d74860cd5105c53f9e0f581e91fd6118c23a846f19ea3f169d18d5187aa0f2c7e28336936b311c0f481eb16920a0c6a88feb1fce006408990c1136a485c02480790f2a21849b05395a1fe4da627c8bcea6c3319487f8c4e936b43044da83d5079612147e2845ca6a3010c0228fd51775485e089801903d607a47f5828303ce346c67a90ff0c7e216c4308fb70f2a10f471c80790a7e06d40238045271e32846158c03035206f49b450c1936a354490b8b49188e3f9c9ad81eb03d23fac998863f0d52044c00c865905063fb49d3866919420b6c5e991050f1e1e447db87e708760bc425a90c0a6633fb467a52179692311c6a88fe70226006414180492411206640c93909fcf311c9ad921727593f1e32b93969aa326d46238b4905061a2c9ad8d510032044c9988fe7090a290c7e3829ea663199c024920700f21e544308693227a18e431e8c83191e4cae24884cb0aa611226a8cc4705062e24320801d1aa24ea490bc1051f4a4e826a8cc4705063fb45d593510cc6041434990f5265526d66238b4905064d6c9d589b5242e4eb45c48641003a4cac3ca88610d261984332939b272926d66238b49266226d42e385b503d607a49988feb09ba4d6c32c8b49188e4eac1418d510d521afc15893b30f221f9c1788c469aa3311c5a493ab1aa24cc66238b4927564ec461f4fe78506171c2de85b50b86321c9278fe7008e010c9ae8d1a955f33d49038c82936b00649d582830d16171c0f485b503d63fac26e84a5136a33d467c84e909d6340c5e782db26c126d600c89b5266234424dac01903d207940f591390972438c40b8a3d136a199c3cb8015045638e401d8aaf0292300a9dac0b30ee935469d8828303d207ac7f58015007635446818bff1fea006442d88611f6e1e5471c936f036a4e1c9da4d5180320a0c6a8885b10c23edc3ca93b7227238e49b781b5270e30ba6a8d0ff227a1984332939b1aa14ede0f481eb1fd6005401d8c0722722ffa9dac1e903d6306c6178feb2272309a9d9c0191c72441403c81b5008e01149c38c1d05b62eea9d8c28326cf0ad49b3532ba65601e40da8045275d4eb6141921703d207ac32c8feb002a2e6400b803b16fa4eb4995936f036a4ebe9c38b80a75b1e3c3ca8fb710c22b5c87f913d175e2eac33286690d522ecc5c686d32091485e0f481eb173a4ea433380491fd6485c5cc53ab8232044c5d053a997122e74903c049240d4e9e00c913d10c21e549d2c0790092314a9d1c3d507960b8a9d0c10d02262de29cfc1331f494e76029888aa73715dc230539984ee48429cbc4cb00fd4e561418bb31926493c7f380470086354465b82db17cd4e4e9c986810cfa32da9c9cd510d0a32ba9c8c04908ad4e3e0f481e5007605c29c6c6a920914e2e1328c7aa713195c9be538783d2079c2bc81aaa70b18fc3208cc1007e31ea9c1c6650d294e0611882c6a6ff195c248937d8996113299bc707266e1b7a9bdccc509d233229bcc4cb0d814dde185833d144d4dd639e8cbca6e71f2c03a53718e620cc29add35b188d238608b84b911c14d6e9ad8c60a6df01140db8074a02f029408480be950b314c2338c5c9287250c4c6c08b11c2045c62c4943a6e200cc018802f26de07944c68a1f267a0b6c80b89430292052c53186f11509405e044901711c14dc60198031005e1cc49b7c1e5131a0f0c2da83d10b860cd42ad8a63029e2a129b6c46720f14dae23186969fdb19fc7f6535ba6b62e12925c0490c760a0c237924aa6d30d4c66f536199fa32741419360a6cf48449b2c7cd26c7))) (q (q (ReplayFast.packedGroup 6 0xa0c13a8c88969b2d34142828319792d368d08ccc931b0e241d081ac91c32d344c68b490cf61cf45b288e119292d96134826d19792d365a6825d16a20234004864d047a1cf41e183d10e620cc48a185950b3e4e3a5a8c03726592d364c68b6516a22d344c6827324d92d965b28c7b0e7a2dba5b2c27904ea4dd25aacb55267a31fa5aacb5526b22d924bfc03d12fd1e0e3c1888099cf26345a44c7f99ce09f463f533d850a4cf29acc27b050a2d3299ecb6504f2322299cc1c901314cb632c82c5047528764da8a1d09f234b24c6d32d04ba263433d84a322852636621898d1896099c623532d931a312c62e8281188d4c06268905ea4f33e94090808ca45f02340169332931b263490ac009005a02324c6c98d2666016439e933d199a4e2c64a498d84ba196411d82c5011a016439e898c8f57192418887aa91db1cf4198424384d206ec19d925d208a090a46dc8db017623b289cc039099a417a897c127005a0272879c1e903d6019c00a50b38c9600ac821d043043d354614281bb00f9338e1318078830f1e8c429824301e6061c3ba4c9984c611dc3349204980f17e41054bab88da4d7a542c63b04e21a4a53fcfe7242a33e2510cf6f0839287e666846f1989287627684eb1a3526d62e385bd0b6a170c5eb8fe509d22f4a4c6cc4718ba09ac621497f83d207948594943928632541418ca8928709a41388ccc921b43d444448e184fe32623eac7d523a9234e15c82f0812302346238b850212044c5df80551691023604689b5093e024245dc6b70c6d02464da81e903d64cb49ad89b5011a1f946278c47136a02349ad87e50122097445d8b85096a009461f82b524ce1f343cf901711a5237e015864b121a499a469d339177d22ee9ad89b5266602343f280910116148a450cc8d09f22f0a3f2c657006612549be409191420f0c1ea89b5266600c416387e50122023462388bb170a313c15a93990f9a1f9c24f8a1d150a448c6a89349177d22ee0188c3e914326d499980310fca311c13b8c3e8fcb3174048c08d136a4d6c1ea83c30c9a12843528631266600c416386bc811b26d49ad85c70b6a4dcc26e808d01221f940bb8d268fcb26d40f481eb265a02445d08c4711be02343f282db17ae04244da937319f24d6c35485c70b6a13741ea83c303ca170c16393591cda09dc9998a1f005e234c50e84330d7e288432a855a8fcb26d446f937301222e842e385b509ba311c1ea81e9078607ac1468289058e4d6400a8e6d19c60f0c0f283d1005e022c603832d131a0c2c4c480b711b502462e385b5136a237c9b984dd188e0f540f483c303ca0f440f58b85022e1f94148828d05120b1c00a802f01160244047832d11762384238922f17fe22cc450814911b5238667e8c89056a2382486cfab08751f9662387e526b6171c2da89b526e613740468177170a045c1ea81e9078607ac00a8031058e24344a19139102e1e149cc8c3e928700c40f2922f24f2234c50e490d88e248bc93c8a228fcb4d6c2e385b5136a4dcc26e808d02ee311c5c283d503d20f0c0f58cfd09720054018802f058e322460582b5128505de354864d0d7502364da88df26e6311c0f481e5121a023412e828d05121f944bf8b89174a2eac5cc8b950056190423890ff10b63edc7ee843d0442406429f830716fa00bc0bb497f988e26d446f9373121a023412e82890fca25fc53f9361239129fe2e38c47136a237c2da937309ba243404683c307aa0a24163825d0fca25fc53f933292ff07a40f58687002a024422e47e5974233e46968d271cda499c331863f2331023662c89b503d207ac9968c47136a237c486912f0b8e16d49b984dd07aa0f0c1639333002e00bc980868712fe045c3f288e1011a11723f2ccfd190649e487987e5273125fe5d28b9908e225fa980c5c70b6a137453f527999fa09dc6414a7fa60249e425c88e1011a29fc23284711a2949e693c8cf4a25f4d948979358a6cb00c4999512fa6ca44bc8e4497f83ca2e245d28bab16fa192c13b8663228243fc42d8fdd091a08840a7897ea6cb114c9809361856a13a4646535997420ad4736522fa6b22e62486c9b50946237c33d89b50522450c9ad48dfa2764d1448689b511be314c241924491bf311c4da8c59245e0f0c1ea82c726ca171c2da84dd170a313c62e847111bd47262e385bd0b6a170c5ce82b5190d24361e183d5245e0b1c62c89b5188e4d6c2e385b526c244ec9b2937309ba237c235846519f9237e99e811703ca4ccc46988bb0116472462748bb921a22ec05d88de91a7024404688b111a602ec467537383d207ac0198014a6cb4d6c1e183d5245e0b1c7d1536188a62e345c49361174a3e8c980536184be40ee339805308d640ec9265359856a320a9a5c4eb179d48be0f581e9265a26d25b0d373245d26d64da8b6107aa0f2c9cf82e2913f167c44f5301a6022e727d1c64d1f454c062748baaa4f313a4681526d8e7a2d528f1c079208a4752879d1e3190529d602390f323a926d64da8a7518b948460f481e500760c8c0ea816ea34309fc6734bc5995e328427c8bc49f8b19348bd86a4967f006400f8b9894eb0f0c1ea8a75058e2d841ea83cb05be12747fe4a7596c24d6c9bc8b3f23423f143268c4707aa0f2c16f82e30cf63ff48e786a5185e0a3c908873724da2dd461f8b8518e60ad420c8a74a4db) (ReplayFast.packedGroup 6 0x218422b8b790e8a1d1c3bb41a991c231840f281eb198a01240d484f700f21e3c3ca8fb71fba218450f8aaf01d24e1483c4aaf896a134426b8cc9203e330250fc8e118c20ac41628ff918f513de0f281eb09ed06a60248c6103ca07ac08281a9002e007c07184d7198106a608288e118c207940f581a901c64c0407084b509ae332415882c51982407c63d88170f0b1e147fc41a9820a199c59b80b111c2076c0f28039006e4e146608c7b0352039c1588ff90f921f448138fdf08ae10ec25385ef0a1247c20d4c0391982199c4708c6109a233242a8913c831303cc6308189020a06a46628cd300922abc00b8a1e955f334c980937a943f199c59b80b111c231840ed81e5007200dc6608c7b09d2332426880e705623fe43e487d1204e3f7c22b84f509de47c20d4c10518c2171c2de85b50b86043408c81a9143e3f94696930100123e9250fc66711c231840f28a1f1686417c0738017007200dc1588c830c8246a250fc667009202c447081db03ce007c87f863f10b621647db90270876115c25a84f509de417c8f8800920b22cc20d4c8e118c2079468d8d1109a24c0489c80e7002e00dc67a82b1190a43fc7f18ff8831303cc47081e903ca079c89d8b2f143e346c331818921fe18fc42d88611f6e1e5421e807900fa14fc0208045036a30ac0d4835319be06f485d8c028313238463081e903d633d401c8015031201049024a1f8162238463081db03ca07ac024866700f21e3c3c687951f6e3f74813886108ae2abc59c8b8116f2340c50f84d71ff20ac40744b798bde199c31f91cb16f210ea5c0cb390bde199c05888e103b600e401b8d03191a18fc8ec91cb16f3129c8f24aaf91c2318427c84e921fe481c5bc8039006e2aba5bccb4303ca07ac42680e301d2048c5b7c2c51cd92d0e26884d719f12cbe63081e903d6005c00f801d143e062427c92af109906262e381e50b7a16d42e181eb190e062467a4a1f83ca07ac6818189191921360f281eb179e06245e144f7802e13da390c1231f4913de00f801d198231ec0c4c4d7058a03a2079c8e118c20234048800900822fec079805f109a13dc0c48b8d194232bc00c84e900f232943ca886126fe2f920c4c8e1011a03cc02f884d18c22fec27b8a1f00ba01040488669165e00645c88b9d170206249ce88930c7a2e543908bae965f0234020809111c22d3250fc08d008202445d28ca91a7a00648f144f7811a002450f84f719fa345227bc46f09ed21365fd808d001231844268b2f143e32f427b8d14965f03cc046805f17f6010404888e1165e2d0c5ce8ca100322d3691b807896872384048808d00822fec079805f109a2cbc0048b8511c2006403c878d0f2a214c430866709ca2384630937f227a3272597cb4d1a2921360798bfb11c22134046805d00be010407d8b431a2a328459784e496870234020809116862d365d28ca9003219cc8e94b43811a0104048806b03ca2cbc2728c95171a3074927801918ee235445f807905461e343c892110fce2fdc178813527692cbe046804101221f743ca807900322e12426cbab1a4e11bc6884189974a2e045c68bb308de2132079cbfb01e6062468a8bd3198a23845ce8c6109ee44143c68853227e32843c887e70cb202340048091168526d612788d089ef11dc688846308ea250c67a418998c203cc5fd808d0082002404888e1031211bc9a284f7003201e43c687910f2a409c3f3886116de2cbc4da8be126fe4e52597c04100c62eec8508be70cce318432c88e10d8e1aa45979049169a472a5b7c08d00c6318432c80090122238427584f9165e30845a1c24f04760ac41784b2f8082318432c90a1165e2d0c120939311c2318467c8d2d1a6a1aa485390f91a612d0e1209393001231849bf8d031a161aa4367870720912cbe470909489ef199c23788e118c2076c5978b7916861e3c3c68fb7204e115c27884f709d62e849bf8b3f23e22e623d1c4b50ef318fc21d4189811a0104004809111c231846668ba5003233f403c878d10a606246188063195219cc427418997b62e94046809101e62fec035817b00d231840048cfd09f234f4020865903120ac4127823a8313318435480a5003223845b7807881e72fec04680410122238463083d50796079c8268c2f143e01e43c7878d1fba409c67382dd00c6093c0798ccd19122e945ed8c3124a60ad405287790c3e274c0c4845681e70244046804111c230bc03c878d0f46409c33384571f8e2f0c5c48c1b014a03cc0c487749f8f0244470920699cf345466291c91ff2321250fd04d011a002450f8ce708de33f665e846d1a4d339e68a8b9d08ee11d46888cf51f8e485a65ec46f08d24dfc67e4c7f88fa4e22605cccd08ea33025fdc3cb011a01841ea806705b92f966548caf21fe32725b2c47d12852d3631e86d317c92d0e8828b849287132c7f048e198c209744708ce712862d945a8808d00ce09744708ce716ca19645a8808d001208ec1588b4d047a0c8c4a1805f00c601040488bfb0506302c5d28c3117b6006c0db80a51a2a196427c84eb1a7a349c35486bb096a132c05f8b430f3a4b0a5fdc8e119ce250c12e8b6516a2023402f8659001208ec1588b4d047a0c8c03180410122287c6628bc917f62e4461080a509f2006c0db8cd300ee1aa45b7c78f0f3a460c05f4b6596ca333413e8c7a96cb)) (q (ReplayFast.packedGroup 6 0x244046812d136a215a427cc6101e61d1c02488e1012201e43c68853188e195432686bf109e215c33d804900f23ff4450878f1fba114c352828f16ea475c3988d4c90af114c92a8bc4909f012404880790f1a214c046884d80be31948ea8c428e8f193435486750c6e1b3c2de83cb07a2170c99b46bf89264e2232ac3d50796195435f82e28e434da468146d383b606f484e87d08d7f00240468fa5019e03443608c608cab03cc004808d18c2193435486bb01ba1af227bc64b24b5076e32591c4835306a4451814b116906a60a7814d113906262439357228503ce0358c6107aa0f2c079818908c620546058c5d08de11dc23a8fe7168633d40d4800916b243020d4c8e118c207940f590f301d2327415882c50cd2320c427801d1eea3fe20c4cc5d01e601ac63081e503d606240ed84f7002e007c00e801b21e62d0c0d480e910ae2dba27bc1db031203cc32a884d09ee1c84426845321e600e49988cf889ef03cc0c481db0caa213447084f721e600e401a803719821b4c082810d1f4a2f3a27bc0f30312076c32a884d11c231840f481eb09ee3fac42b8e6d1992329432086be89ef327427b804719822f3c086874700f1215e32b91f2909b31845a188e100120104033806120be215c0828c7f00f2327491c8bce8cab06241ea83cb0caa213450fc06105b9215e66488571949213632a81db01e61c863908ca5008e2132390c3d507961c8416e484d8cd2213242bcbd7021a4d0442b484d91c20f541e5934305b91e1608680788e8f1e343ca885310c213945f246bf808e222a27bc06b01da3e9427b81050246198c652804714fd19560ed818901e6019c87980350e8e0414623810d0caa3e945dc4655909a041487980370d0e019c31f88e1021a13dc35f866310b621848a08fdd0f2a1e1403d8fa50ca9213603382db1fda33243e3c10d17ad1d1e470818921e603cc01a80370c7e1f1c03381db00d631840f287470f1e3edc7ee8b2f109a0b6c7f68e6d1ff20ac4911484d80ce0f541e582e301da1afa3a3d0f3006a00dc31f87c70d0e019c03c80430caa0b6c35fd0ff09ed1956021935117ad13de2e385bd0b6a170c7f287211a59076e0c480f311c2076c27b8009007200d401b86bf0e8e195416d86d30c7e1a5c3e3c00910b621847db8fdd0f2a10f403c807d008a06d43c2938717d51e163c2934c8da7079c6418bff0c82340c331869310b621847ee8795203201f49b78cdb036a4d3c6134655801200e43a38037006a238463086d319062ffc5e78641008601e43c787951fba21841108693062219943318d071a16195468146d380121d1c01b80350a0601ac4708c6103ca1f1c80f84b50262039c158884d0f1e1e547ee88611ff243fc89e8bf30cca2b5c369484d80f2010c5df47c783ce205c7db879710b601e403e913d008601140da866517762f9c1ac90908f0b053411046d3991a324c64786558d521b4c32a90488e8f079c0828119021e41645e446bf89ee002435f81050232043c3e346bf89ee00240ed818911c21afc03c807d008e01140da938718391afe07984f7006e00d401c81db031223843ca88610d7e1d1c0238c988e8f1e54430878f1f6e23846308c9d17ca2fdc354867f15ae44f465986650caa32dc36986368d7f320c63b863f247513de0ed818901e6238463081e903d643cc27b84b509ae1e1435f874700f21e3c3c68fb710a62abc80f8c9d10ae0054030884c8e8f07a40f5804100291afe07981db09ee1e140c490f311c21d1c35f478598c207940f581050232038450f8fab155d1d1e63084d7096a23843c787951f6e218480f924d193913de0c490f303b603cc47081e503d603a482f82b1020a13dc7fc87d10f2a1afe03c8047188513de82f810518c207ac0f280e9058a43cc4708c77008e2d320edc18901e601ac4708c6103ca07ac00b801f003a006c27b90f3023206a426b80e9056240fa0d4cc8317fe19645a882c5047e0c8c151418981e631840c481a903b6005c00f801d00361afc3a2c4d7189d1afe0f281eb01d20b146418bf30cae155422841db91c231840f281eb0d7e1d140ed810501c64c040708b2f05620b1440b87851cd9076e3a286bf11c231843a3804900f21e3c7db81db165f12d43bc8b4283b7238402480790f1e3f747db8c61016207940f580e905620b147fc81db1cda4dfc641474791c231840f281eb1a221344980812301d22f4c15882c50086321403c87cb1ff11d1635f88e102321d143c793a48e8b046405888e118c2171c0f285bd0b6a170c0f58fb71fba1d14627901f096a03a415882c51ff2076c64347458232238463085c703ca16f42da85c303d6195c26b845101d2154c15882c51ff2321c64780490cce18f491e80788d7f318435488e1001200e401a80370e8e1afc25a80d10e8a3edc3bc8cf51686320c08c92068e8f00dc01a800911c20ac406787451fba3fe461f47458e8a07a40f3878f103601e403d810d036a314c33384570aba3e940d58bb9036e2eea3a2c049008e010c9ae46bf806e00d401c80b111c207940f380e7020a1afc3c7807900fa01240238045036a33d46018c85194230ac31f925b269e337a35fc8e118c23f743a28bff1906190411086bf0622195468347459f6e238431f81db1806321492d8ad719be1cd468f41db8c7e23840ed80490cce01e43c68795204e) (q (ReplayFast.packedGroup 6 0x467e6b982611ae1461e8c3826f04da35fa8c3ce7f050a35ca18dc31b07b5460e3f687b2a2d30be4388835ca2bf015c0d74a7f846629fa8adc2e305ba1a048a6c05904b5452e01783329a2b104c68a51458e222cba89fc0d9058d44f638b81a506bd44ee2fc9010a23f0be481b834f0e96447a89cc3f706e2107243bc8770dc944c617d81370659447e17c834f08161d3412b51058de2059419947598dee1b1c3ac4d158d9a1b2c68a50e38dde08b4199478981e21e22870c6f725b1432620986cd05be43063428cb2a1770f8450e50a78d8e1bdc65950a19eda4242654cca91135427640090959eda3302848c3f9198142365c88f6b9ed6082283bcb9124e20822839c7b505da417e401841e9f974bb47e58c06a09b31cc63a834ea08f16b496445cb8b963dfa155c74d05560f6a81bc3ef04661bbc1975007832644c2802c0550139344606f8d10a00711547575001882a03b48b447c384661bbc19947898f121f0a7f3c1e905f63e0271cc1011c713f96118816306653f8e0b3930a9f8f03b41d74fbb8c0a3de27d5c15702ce00527d2cf6f04153e5601a90e09f230f3c1e0832e9c7303fc00a4ded82aa00526edc2fd0dbd1e0e3c18ad69a9b006c0de82851ef534f61978331007608ea69ac2fd0dd6401a698c70f200134b61f782330591349e3928cb29a3f0bec00a4d1b8dde1cfa68acf8105fa18da688c5e30405342e127810105c12f0e2f183f1178620fc21182130d8a341e0ab80149a070b7c67c82e299fb45f41ed4cf980be096a67ac2fd07b50b3e167833499cf219c3e64cbd87de32f266fc2330595336e510901099a700e42284ccd802606ba664c5251d8d331602a83ae998303c42fb820a997b0b2465bc31507b532ce30284150ec932be3668636972b17845ca4ca990121072652c3f301be0b32650c40d07b532761f88bc29933062c2f98208992b08b415242578c6e323c12b835c859f0f3c1674c9386360b3a647c70b0e2a18da646c2f91bd932261f88422990f0a9c1644c8581724c8a641c27524a531fe01a925098f7009c9144c778e864012632c4a1229929d61348a748487011c1214a858cd22a1262cc5e92621310e13b924e986311ac8c34c2f84d640da615c6672395309e23890e2984311c481c4893808e224a362c00b0d8905ae378816a9703196c5c04c1d8bce3e1260dc66322e1302e31e93828e8f19243a34c038be6487a5ffc01b26dd2fee0848fba97ef0f9494f4bf3803238e25f5c3ef25652f9e13e920697cb008c8a24be1809a091a053c1e3014d2f6e0dc908c900b0f9c4024b918bf22e425c4c3ff1711238602d88e097af00ac8ec4bd380a649525e7c065270d2b5e0148ad69793015c9324bc587e649fa5e1c5e125352efe01e915e858300dc1604bbb80ca47ea5dcc26b227d2ece02890a0907f079441f421383ce084a0ffc3ed03fd0d2e32c834a975f00fc8cf4bab852e498a5d2c49b22b52e860339046973b00fc83b4b99880e065a402c5d710092e56211820101523f0a0b4c169040505ae17c816b1bb52e462008754971b09348394b898be24a525c2c3df05da106a5c0c4490bc64c325bec5d51e952de62fc8f6d1122082419f8754943b175c50e4b758ed217ac3064b6f81a64baa5acc1810c252d36388835e9687179c7ca417982f2082259fc5f30306082259cc60d166f400c3aa4b31881649ba597c605082a1d822d5c4a70ba616aa557c2df05c602a49574a7f87de4a741974a1f8bc6080250ec0b703e50ebe20a914a869700dc162823e86930d2c1d783488d931a9c36449b5803a19047bd44e5808e1392470c489225d228632c82c3047522767db8fdd223d21be24d90ee90af0164148886e909f00ac325843c909b015c09b81c9035d1f1e33f86ce8e8f0c4411047218cae4caa168c33b05a116d6325802b0e4102462da809100b648ba32ac09b013a075c14e409181222d2432a874718a631642759279177d1d1e1ea83cb0e89195690a8c6107aa0f2c32a808d0e8b016402a82dc8e432b5c18891ac8d7f18c435e4655824e4c022dac091169103ce015864b043d02466308655012203cc2da867b08c61934352824f266516d663080f30e8e44ea048c5b50122314a2dac655266619541ea83cb21e6287a048c0f30122006400d85b5167e42f45be45b598c203cc048801d003e16d46418497102916d663086550122007c0f281eb058a1d1407440918092195407988e118c207940f580910b6a1f1c35f84d12602048c074810505620b1445090b30e411f1e2da84530caa44ec50e81e903d64aba2e3c28b16a116d60488c4718c203cc32688e10d521aec35e84d105620b142da8c6109ae134402488e10b8e0b6c3e390b3269633e23e3c1190f8d171e63084d709a212d402488e10b8e04646528b4324aa3e448ec45c7809201e4859878d193a214c92a45b5809239b408c80790f1a214c2758bc305b6495463b4091811a318407986550b6a171c02e805f0c9a19d435486370092238404880790f1a409c42986cf24aa30748508707196d171e1ea83cb05ba193433a86a90c6e0f442e185c70dbe1bac912904d0d79171e3268675219116d642680f3109e171c2de85b50b86215c7f284eb093a34b242bc4e909f212745eb484f811a017c89d484d8092238404880790f1a214c04680f300d631843a3884f109a) (ReplayFast.packedGroup 6 0x4fae32c86c2a7d34a548314de7856e0ad46f3464f8c9e194c19750658ca2113a57ec5cd15f90d361ff9065069926ee2e885cf0b9a26ea167c03f059d2ce62f58b38a3430bec1e982fd23414f9e1f88d1f1f560cc29f2c17b196d4f8e1fb900ca7c33f84199478b8bda1e2c10340d181a200528b1c2fb22c54f7e0ad855aa4c3196493053dd8bda4c1c10353db975e156a9ecc6f3065d4f5e2e889c38b9a270a9eac097026137b601a8dec9b9f195c2244cd38cae334a6aec02f1bda027a38cc40f0e324e826acc3e107be2642083cd5d1ab2373c0838d7c9ab3042c0878d589be3016c018809c9b871ef41044d5d9be2370c08a8d5c996f17b49838208863f0c7c65b4d998bce1832167c3ef007200f41674d91a7aa36641378d90a7ab09c41368f02a7a718cc29e520580ba017c90253d18b9e28329e7cd1f07b54f3602d8130943f035450f53cb8bda0fe430787bd04154f26054802d01c94f1e1358bd2a78b28841054b158b9e173458a53098bda0fe498453c38bce15a2666c00f19993f2e4488f6d054e102c7e5513b8bc22f123f5d357208232621a2c093026106fe17b81490fd60d1413181be8fd70bdc1f2814922761fac1894345880206041a2913aa783066412a8360970b42745c246d3803e1b4a90fc5e1040144ce1c9824d22662cc289fc05d0355438e1cf90e2844f089c89f47ef81b205740fd4357882a451417281ae860b0fdc3f742d7965e0fb490f84150c0a08441ab916b01d607943a4830505ad4efe0e682108207002c0048102a77b4d3c8af46db80620262182c13d0db60c120fac3e50baa07d29b2c5e302ba4ef29adc19126c94b7e01681d89a230fcc68841698bc20fcc06c8168a5070fac952508188164d6a730d28325be42045ce9273266d17e60dc8e60837f0ffc2fc8181037e08229dec0db03f943c68788244a77712dc586502d8d0640b29dcc3ed22f14ede24f90daa76b162c294508d8816093420085f9171a42341ae53b387da4a4a9d8c3771c054ebe11393a28fdf0da43f746a9858e1aa49d6c6590d754eae3888764a75312b42e4434786da0d1a9d3c76d25494e962ef85c9098a156a9d1c0dd058d4e86180835ca73f09342058fa099530fec654453b8a761b7a9cdc7250e5e1b7a9cbc5271d8d4e563a5830307b54e4e7b688911f954e3e3638752a71748e435a5389894e142427f5387830a419a9c2c18303854e0e1c9835ca6fb0f049a1537b81e2300a9bac6790c6d4bd61df835ea49b1034926514780a6451c5e94759880217e4202824d07164dd497a87c50ece226421383bf07820d743ac82dea6f31a8c15152f5881609341c593750f8a22645c892ed0dee1b1c97a5375871610042fc8c07041203b40bd9369a6d22cc29b7c76d0ec14da61e78b8c9a0f341c3db536585fe2e329b0c3f717090b5e16b83da9ed309342038f68a0cf0ffc37d906717114d7e2008cc0a6bb095416e505d8ca608f2374c6e920b94d6e7b6889120ee0f3c7e553598ca60b2a3f7c7ef10151bb637686e9195d1fbe3f7841aa6af0f942ea814f03e14d461fb841c9f9710047e54c9987fa32628d1c03f23451fae3f587c0a69f003400880988dcf00ec80a46e3806e00d419646218dce18843714caf8d9632ba9a6c00902e14d2e80a92b2a68b0cc401d832ea6870b8c16f805f20b14d06007800901c94cf62fc840104112de62008b78980f1004603532d88224cb299bc5df09c616fc2ad533187e24c427b3c4111ecd4cb68f2810100ae0832995d2b300620cb2988c15f246a4baa986c3e920a54c2e2db82149b1f09bc6c753018b4a15b296ec2ad0192452296cc3f708354b26329864f06654b0e36380ed05c14b060d092d6a577059c11ac235066532a665487569bbb3c1477082bb1bb90d169608344a5670cb4932823a8d7b196435e52af85f21bbc3758256901f1d34407529f8342066c00a529da4fe4a6e03182dc86830ffc2fc8b910682082267ac74b19e94a5601a8037066549fe17182dd0d02096a93ccd7f1ae609946b84fc782f63f1a7f1c5e307e23f8a0e0c33f038149c61ef841ea4df1f04683c7b1038520fe64e83f103ca178c8c9883f0d8a341c644513d881a44f291ad265246a0cb283bc5f908023db44489076a4db103c96e5265865a19741984ca185f232820dfc7c10f6206fa931c02f02e1496e3b69144a4ab015404c52538bde20a441984ff0b5215b2928c4b717ad493e2ef84daa49b180c0d282149deb09ec77a5187a30e35dc73c82711d3148f60ec858d0365472633a91c8a4533e2c20e4ee38a523b1a0bcc52d0be605e276dc5d5245136166c28ee3257636626c2cd8504e209f476d523990ce2172917c5d507c248a60a581f0a44b066496b51fb87de0cac16282029b170fbc18a91fa9b0b36141328d8aa4470fbc118913ea43f101c214508d8dee05ec8465217816e07ba90ac5b9018e02ba6c6c2671b19376e29b87090dd6376a65ec6cf0e9a32f26c4cdc104ee362265ec6a9197948462338db0a40f0e6c7cc520585f20d6a662c057198947ee15f83daa3e3084402e8f70a3cb02648ec802f03f5478e2db8210a3b300b404c51d3a3962d5c1408b66a3972d4c65f8285199d472633b8764a38b0f3c16351ad805a026a8d4ccf31a8a0a145bb51a18a7a17227b5c5f308022e240c58f6aa33f467c13c826d1cc5))))) (q (q (q (ReplayFast.packedGroup 6 0x30ea609c74b0e92304a5f6c74b0e922fb4609ca9d1a852fb63a5874908ea343454ec5770e351ebe31f923e8e2b3e142e98834848b15548fc423f84ba0a24149824523121c5411f846321321ebca2c91f9214a155454e8ce1194651846164a9da1321ebc2aa90a508d6516c1e283d3066219f4a2883cd0e4a1664213869110b2214c54e8c9b19da517c8ea4a9d953a325c60f8bf9196a32ec0dc830f0832253254ec0531086475461b47afa8a21ebc2338c29193e3374883885310b21c7ca2786908f5f514454e423f8e2a4624122846305260a2412e8ce528a208fc3d78a9d99c2328c6168cf7185e441a4d3c61b10f710943b947af88ce314211fc5bb0b82160401883c507a6197c8fc844d214a14fc2aa8331047e34443d78cf1197230ec6098bdb1aa91ebe1e283d3066251441e6835b10f6326c6128ce117fa33bc1a18567026a1ebc54e8149134d21ee43d8c1f19462fe465a833f0ace0c3c54e487b867a42c461c8bed185a18f418786d110f63fea858d0b10ace51866908bdb180942c619e8ae499cb1c548c4824505260a2412e8ce52161517632f8bbea163316c6268c71183231142388665220e314442990a510b231a47f6c63d0d21339602d828907ae0f347f682de985f214c31f90b08e2b0914231946505120a4c122918904ba118c018871519ca47e486e857b0aaa30ba672cc5108ce315a38ac46300620f341e9871506ba21340e790dd035a30bc6728d259a4a11ac2388cf69a4b344c2338cfa99cb16ec1e681251ee130bea28846300620f5c1e283d30cbe47e422690a50a7e0cc411f80d7059a1abc3f28c2f08d634dca2d8ce528ba329c6048d33067a1b44124830f10f530be1e283d306620f341ae8ce11946348c6028d21067a0c3c54f471588c600c41eb83cd21ba1c546708cc7194630bc33e82de985f0414a2c8cf70e4a11c46928d13083204946178bd48e2b5144231874b0e92119c235871528b21c6c64f83390e3e3feca2d88628e2b1c5433e862b0062437408283d7078a0f4c42687250e3e0cc411f82b128b651846618ccb0fca44d41665461a8a21a4442e87e705ea518420c8c74a8c3326c676945f0fa9516e31d863d289e34cc3f28d488fc70bc43f187e710a621745e986910c7a32d28c4c29718bd09161498289052e0974a2d8853048a33a465591891866518468b848d28ae503aa30c245052e0974a2d885305122f4c6555189809e48ca122d45b10a60a4c12e918928ce19a4a308c2528c630ec19e8244a8c742645e98c2ca8c319a40278246a3130974144869710b63edc8c486610cd2518ca285189a8b65184a33825d2311519e1448c44a8cb15e4934546387a60f34144829321320d743a6874b28b218dc64f865d196a2b5c5fc85791099518614491c118ae014c622545f99c2014c64d545d994e014c68951c1891a4702a2dc29704ba216434b8c5ea8b31d343a5865f0c6d43c635390f0a8af0f5c1e694558cfe0b7aa29c88922c23522a28c6670cd2328a672cceb0fca3392a27c63f0c7a34227bac67304be2f847ba80f2a89b014c81e544b856e087aa24c8631771511e026888aa88b016401882890139510e80485c8a88318642b8543f8ed24b529b6c63f26d950f61f681faa8770c3c3c151558bbe45542ad503d8cd240f2731d27904fa09c473154398296341c76d543787f217b48074d158e923452a1ac0f10a1e4f2aa19cfaf16854dbe204936e8447009c3248222a863127c89750d580ae00bc86a47cb8f96475aa17c3d107960d6aa16cbe1202e1e7c3ec5023a04601d2a15c055013543ee00c826921f5338e00e8ce2a853011c1348078a0a319cc8284fb3897600947d990e89e5739b47958e798622385a733ce671cf2098c6bb54278056088a955d2ab25a93b8610c83791dc1487e1f6921ea84b509448785111225509628b851516192cde2f58b36a69b00449a65423948624fc03888d4a8433ebc305541f83020ff465b538785ee4e1aa0ec4110c0a45ac108818f1c711d7e209875ea83719e422c5419a64222daa0bc5d1117d50561f281f09ed30e2c7b45169871245a290bc5d7242d26d613e89b4984309ac61046c583ca1b1253ec3e114f94d6e1c8935a82d70fc40b54747804e1d1a994c3eb22f114ee1f2932886070c0c29d541387aa024435783c3059947ae01591ea830f012c0c352b587e64ad288dc69d22351ebe02987aea8230fc47d58d1f06693bde1f08ef6a72b07a49ca52bf8bd64afc306540f8af25012a06c32f0ab20cb2914c3e703e529f61f38a7c940727bc5c48a0288bf167c2c6845ea20b0e848824eff801e00240744ef7a45207ca6c6cd8d1dee09a46ce4d8d84fe3632779cd931de609b477f4a158bd617b42f38a14a817155492754098aa60cc2a03c3f9167d40ae1fc902aa80b019422f5403801e002407054019b86183a9ffc6870c6d4ff62f687b30f6a3db4423820b0222183a669c4d719a50b3e167844aa7f717ac80753f987c2403a9f0d3e10ab54aae9558898966f2cdc30752bfa57e21129fbc3c7077a0cba9fac0471ef94fce009800d01c9474e09d81709b0b361418f8ccf16a609c464b51cba3a6472a9f8d29520c1458e00682fb02b64aca745c53522c539de6ba8e8b04e239da650c1e71941474e8e9827f050633a2673cfab08451ace67386b2a7df02c49f6c3e103e5) (ReplayFast.packedGroup 6 0x155c5b3846323f214fca2c866103c6468c183855316e21b44372887510b61a441358b528497092c41d874b0e9a515c31b47af87ae0f3416f4629a1ce075c198424b8d8611d4231865d0cb218fc1e683d323720104032806700b62d1c5a78b6916e219a43e38b6d0d4e092c5b9872b06b60caa125c6d1068618a43ef824a8d87155c62f457f87ae17141e985c1024a049c05780151aba426c0a045578ca6480a195c74b0e922a7211fcfb5268e2e820f1c1e3047e118c8548c00847f30042bf832b047e51c40f1828705160974343883b0cb208a411786c30f5e317c41185570d2e21843ca8c19111301140dd8c12904732fc611804503761a5c87a8c128f5f04142e285b30f5e044c0868fd509b62e8c8318bd88f5f3f5466546c383c61a1c11f9471050e0a2c12e87af199e32fc6658fd50d851ebe0f1883b045e08a403386870afe51c4143825d245a1ebc3618557984a01142ab86968d871a5c43087951aa2306230fcfa715ad15fe628832b847e0cac0f1865f1076208c689423fa8e20cac0f18287051609742bf865d1076338468b8cc7023208fc67b861f0d2d08fe0f1857f0cba20ec195823f1a320a2c68b947104ba1d3444484b509721b0c1628b9e911318fc00f916d087508fe0f1828b065615fc32e883b0a0608fc2e285b30d5e222426d84a5277633da444d47103c60cac2bf865d1076331c08c828b1a2e0a1c670825d28b21984444861f90c21e546a8807d185a06d40de8c050aa63f422bfd47103c60a1c145825d0afe187c60086871076516431c8fbf1a861a4c42d88611f6e1e5459d8cdd198630a408c8d509a87333c67f8c330232007c25b804526a930366a08cff1a863034677c6d1287530061958c569677007c89b461f8656078c30f865f1076315a30fc61f0afe51c40f1828704ba2cec32c822f045a33ac6808cd11a92514c08c885b10c23edc3ca878115ae354403e853f181e516c61a4b3b8c3e15fca38832b03c609743a6883b1a4233dc8b0801f184e216c5cf8fb7203e12d4a378d1890771d343a593fe8c3f0cac0f1828b0e9a1d2c68b8d3b0d0e2cea2bfd4710656078c143828b0e9a1d2c33094590afe187c59d8d3a8c3f09740f1828b050e0caca38866128b215fc3a6874b0cca187c08c883b1677196431b483b99d63b4434b88610f2a35442bd8c348c3f0cac3a685c507b216ec2d98cc719b2334432c902c8aff097430f8cdd19fe330c67b86650232343434b88610f2a3544614857f1075187e330861f003e12dc21d88171f6e1e5c42d869719d2333c68b811900ce01f40dd922d18651ac643286b0966b1d24367432b847e0cac5a5457b8af620ea411c1e3050e0f141e98491104520ae41591f89047208c8fc482b8aaa5022411c5530aaa0cc4a36432b86561ebe0f1828b18bd0cae0f1832b04a25162195c46f0092078c143825d10460cac65f8cdd19de20ac115822526da155e00f885b10c23edc3ca877900f212d40828113021a2e5c8318bcc8657208c237866704ba1d042ab801f06562cec3d781bd16690cae31f801f04ba20ac1958b339ef6007c23786670e8206f45998b35a6da216c42c8fb7204e1e043bc93910ba614b42a384a70bde46fa415c65d0e961bd429f881fa6da1af67d387808aaf208c68486bd036a06f40dd8c011852155c7e846bd90463424661846f0cce012412e86bd103e20743cb886100f62fcc444801b17363404600832b06951af64118d090cba078c661846f0cce012412e882b18522cd45cd86bd10c21e5403d801b18020cac8ca46bd8e9a222435e8d00966b11bc3a5801902262fcc92587951a0221847fa938d1a0920ee3a587490d0a0d6438d482b97661c7c686482398a209740f1828721ee11bc3338049003e1e043bc854121f2216443090270f2a4e4460980790aa2313462481bb0226043459a84a70bde174c31e874110761ff43bf8787104620ac7c284bf2712517636886a70eed43de31e846f21ed078e0f18c4499731cac65c4c0b8b76197c2d9874d0b8a0f648168cb908ee046439a847f28ba32d45fc8c0b003621843ca8bff00f2307c020946283c7078ca38c23f1695518e2bc845aa8bf119c56b46bd858a1af20f1d45f28c6214c42c81e308de517c12e869699af1a4491894688f0318fc23a90c283c7518c42988590fba1e54a2f86690f02097439a81e30d22011c31d863d28d2335c6908d4908ee43ec23f88151761078e3c0873528c6214c42c945f0cd2078aa37c2c50d85078ea2781e2a8d7332c5dc91d528d551b6a308b9ca8d734bc689924517b1518601f83d7078a5182a34c63b0c7a35246998b651a41519e34990f52851518e272945ea8c347b49bf82cca8bf1e0414a8c5ea3e70ac4a2c865f008e333c33f8d3f28be2e9c8f98d2902321f52a2fd4590cfe34fc1588047199e4dd608987d48f034dd43c08c5ea8b706d483554518ca648fa1ddc3bb20a14dd6329869d247f1d343a58636a4071d343a593748f0308fc34582a283c7097434841e183c2078c3c051898e9a17141ec85bb0b6634348168cf6a163006400d8b7ea0ab462c42c4ffb90c641526aac0650af211fc22d4ce58032045403c4cbb897610ea61ccca7193e328c5b28cac985f011c43847c78e9a1d243e34a9d8d062a72609c47524052fb6023874d0e961d24a2c86370c722fb46098a9d05a2)) (q (ReplayFast.packedGroup 6 0x2d44444c4e91a8e10de33a8636886b194c3a686bb175107562748bac83a312e425b81e3049607440ea8a3f086a10dc42a8889174e2d04024936d10c21544915488983c6222242ac1e3049643544448b97174e28ec5c141d5896e12e40e881e3243600ec0f08453049612940e981d510aa40540b8934f13aa2e5c5d88ba71706191c51dc05105a213a44358b8f05b62eb24eac1e316a204842758bde90ab12e425b81e30076215404c805510d622265a88c6290d713ac5bd485583c6486c01d885483ab00ec0f185b324e605cc0ba8bc5269d07460f181e108a6092c59983230cb249cc5d48a45094a07540e880d302e51d060f084db0e8121561e285b3010a4f9c06082008e2b078426d8c090e2a1d060f18a4a8e2b078c25b84b9181e2d445bf4689896e292a2bdcb6905063342214c3390aba21320f0c57b093e30045b291cb0af6166c42a8c01111221ac31e868903c60f141e687490e2a07842148cf28e2b15ec2cd8855093e30040f183c5079a1d245bb8429885206c60d88a3a83c3199c125869510b2409c42d8fb710c2314402487950e821c5400f81e090ab15ec24f888910d618f4600868904961d043928b3d1a1a33c442a8b7326da216c42c88611f6e409c3ca87148af721ac60086890496078c2bd8a430e4a21564ea8cf08af715ec4358c010496078c1e283cd0e9210a462689d510aa31d24eac281189121560d88a368af7300444486e116ca1cfc2ce8587079a0f14600842910d62d9412581e3181a31d4626824b03c627542bd8855230e2e8c5a949d58b760f341088c1918920a044ea4c0d80d6472c5224889981a31a238ac667003e430c4449391087614b42f784a70e2930363448c0c9827012400d81bd00f5303638f8c7098031a243958c7083a300c419181d1269e05d25eccfb3174d2e8e20c8a3696e313bc3fe49a7878a0f343a489a6961f0d7413690209107014c438468990d61a244418d050c7e19bc12581e30d1e21648138bb3186e21545b686f919a9220e337824b0e9a1d243678681161e21644418c9f0c7e1a3a441c66f0496220c347863f19852c3e5b2824b03c6214c8138bb3161e18fca278c9f18521cd49e38bd310aa3642587c24b204e2ecc429866f161e4f1c2728b5303c621546114b0f8496078c64f8c1f10aa2d3c0248c97003e1a3c42d88611f6e1e541418079148610ec082859b096a149242ac031093e426a37cc28314ad1a265b286f90c5621ac42a866f0dee092c0f187490d12513c39f868f10b63edc5998b0f1aae343ca2f8c14966700ec8ee468988a62d9437c862b10d6215437b86c70d1219bc12581e30e9a1b8490d873516e2343c60a8cf30c7e00a4347885b10b23edc813843b176612d461e86bb00c6352c25d8bb7286246a45998b7696e31d24587c751165921563a4861b0ee61cec42a486b96ca317a42ac3c5079a10923bbc419160d1be63a6874b0c6e2d9432e86590c7219bc12583c50b661be469d8d011a921a3c42d88591f6e409ca2f8bb309f2303c61a8bdf0076072c09b805d002a02a45d48025087a14fc10090148df3092c37c858b16211be6353865d0c7219bc37b8b6504961be46a086d10eee1d446a2873b19d2303401d886b10aa206a435cbb309f230cc5ee805d039604dc71c90708eef1d2459646f98d4e19bc3478859204e21ac3bb86d1161e1be43644b0f961e4e4424f8b7096cb127432981e307ae0f348768ffd05bd2a761eb83c515390cae34d863684972d9412581e32346118c8fc90bd11d9092e195824b18ae2d2c2348c5089b7078c2e285b309ba2d4426d48ed878a0f4c37888ec96cb2d9462f4b63a0662d8c2378d1296cb0cac5b2846f16952d961258c56953b049c166482389d22f8a195c32b079a015402c83d705b918a668b8cff08ca34a2195c46303c600c404f83c507a618a40f18463006202741958013013e0f141e990e703ae208c9669235046d208e0f1803108c6027c2e283d7013a0cac54e81d721ce1d341e285b307a61374411932b24ca1aec1664a9da25e0494057432b83c600c423183d30b820cac00a482383c60f5c1e28237047a1964166432ba136439c0a0424b84963144231832b1046078c018805b013e0f141e98629a3464294314432b8496155c1958cff067b155c32f883b1956078c5d78ccf04d247ca195c24b08c611dc19e832b050609c454e90a9193d2a7632f868d9076325a195c45303c61d342e283d90b7616cc1958baf0cbe468ca2c8fe123f20ac441d902d060e198433f84b50a7e1a3454e8d2f1aa6154c6a786d10dca21cc42990a31fb230da54ed4590cc21a440238fe1096a078c5d782b110b621644328853219e114ca3585bb0b661d342e283d90cbe40b45b28ed121463f6461a468d987232c4353938b20f50cae0f18cfb0d1a34241958c9f1f6a019c5d08339224615742bb8d051a1a198c888432b8cd2011c348885910a6092419c8fd9065630a41a18d0c8d1b114c3a6874b0cba1cd441d86372312337464f86611ff50cf6125845308c6078c3a685c507b20f142dd83cd0b660f4c31c868d0c7620ec8168c39153a513c8c487350e5e0d7466e8d0f084e330c19e841914612a760f191a323f21bc4a3448238496155c23181e316ce2d6c8d191f9104618f43788b709047092c5ad865f10762d3c2dd85b30e9a17141ec902d16e6) (ReplayFast.packedGroup 6 0x2fe42ad8b0a8c4f016c313826b04de32fc246867783ae027a313c6690c761a4c42d8fb7000344dc000903c8aff32c466a826b149115de0f680030a06136c12581e316ce2db45ad863b096e15fc8b8885b10b23edc43e913700021ac43138577169e222c5a945778cfe3ed4033833908c215742bb870316e515fe5b386690cca2d3c5b98067218a472c52441ed800607b45ad84b70a061a220f6c1ed00621b1c0f183cd10763e8411d4355983648e4867423fa19e219442d917083db016c315912c800706c412581e318b6000c35781ed047e15fc68b8cff16ce190c62488e117b20d522bfc1e30ca6155c5af84a1175643b454e842d1a3908fe0f68c5b000606c4125874d0e9608fc67b8d170c86194c2bf91df0e6a30146908ad7101a18dc33086750cee3474a2e8d228aff06c42bf869b28a115fe329824b03c61d343a5863719c20f341e986770cf6348c5878ca2847f1b0c0f6c1ed18b608fc2bf461f80ae4ce22bfc1b118ae0d543e38b6c86ab12248928c66847f06c40f1823f14ae0a0c663423f83da316c001824b03c608fc39a87c71a9e18ec1aa8cb104e2187a1aacfb506720d546a986650da21a3c42c887d090a1c0c2ae8ba08af709c4023903c847f07b462d80030c761f1c242868b0496078c1e683d319da0a142bd8fd5047e0d6c61b8cb114660cfc5f6457b8d0e1a0c6588c2f1aa510b601886c703c60f5c1e69445200a0b9a0f6cc5b03c20f5c1e684850d8e42a416f41e18362315a001c1b10496078c2bd8cf71a322d4432c8b9f198e00942bf8d1700062d7c018823d060e07b41408ce1085a0c8c69081e1180907b60f18b51173e00942bf8d1703da347412590ff10b63edc35e41ed83c6000c5af926105622d445cf80250afe345c31f8cc70496275425a877910223edc3cf885b202e2f5416d8ca304d648ea001c1e316a22e7c012857f1a2e331c125874d0e920a0c089800321fe34744ea9121096a328c3bc80bd8e0a50a2001c63f03c62d445cf80250496216c4308fb70f3a1e5438a843d17e601e4158853f036a000c02280bd185a07b40a586e7180915fe66381e316a22e7c32c824b0e9a1d2c2bf8b5f0e82328c33d86368e83044c3a6874904d2011ca14878d10a647545ae8d1c8aff078c1eb83cd0942319487682de8af7092c0f1874d0e96155c2bd8cff1a762d4432c8ba7107618dc6678025195619843128b670062016c2448df10afe08f2312c2690226011c8e894288af718943a0883b0cb242a4244857a8e8331241358c448e2b092c0f192e9084e005c3d146bd8ef212d44ea46258496078c30fc4851485109e3a693ea83c318fc56b87831f6e18948b741b1836228fa0e8c74d0cea2cd20d8c74d0e92109c5ae81d103c6078425b84b9036234ec5a88ba68363109c0e881e10972078c30f81b116a221aa0d8c42703a2078425c81b083c30784344c4db163510e63a683d7079a1d24367868105b906c60d8861f09d6199c12581e317be10e45e5868105060a045a28bcd223a48745f48bbd215a2eca30fc1b103c60b6c30f86bd192e0a0c1408b4f0d12326a35ec1b103c609c4135826f16a632fc344c0550242075c36d461f972609ac5c7443997ba2f2c1358bc6886f015401881e30b6604848308f7f0db5109e27481e103a2136c125874d0e9627546a384b7084e34fc329832b1619109e0e884e903c2136c4ea8d47096e114c0d8824b03c61a2c58684eb094a2f8c01884270c5608ec02a81e307ae0f142dd83cd19aa0b34140812120b233b49df86da884f1a2c0f084530496136c58684a50362078c2dd85c119aa0a041358ced1962487488e8581186e354c2b38b1683a3078467d81d1084e33fc32984358e9a1d2c21b442783c233ec0d884e909d634145e882db193e09ac66141b1836231420e8c4e91a0906c60f084db0496078c3a6874b086a06c432981d1096e0cac51e41d1836207440f081e30e62050c2d985c10ab634cc2a18a4c836310d40f084db03c606c43448d28836310d40f084db03c61a2433381d103c2092c0f183c5079a1d2452191410a8634cc39a872f0b36109c0d88d38886b078426d874d086a4eb4695443583c2136c21a89d5111234ea21ac1d1086a092c618936d0c3e2dda21ac24b03c60f141e687490e6a1cbc3988435186210e46758d4b0e82334221cc24b03c60f141e6874916a22e5c5db8741172510d612581e3078a0f343a48ce91a8a1d0466741d183c2136c12581e303a228fc21a84b9167910d651f81e30e2a07440f084db04962d940f1921b086a27c429f824b0d7a2ccc191865924e634ec1588cd11856216c42e8fb70fce10e428482f08d7b078c90d8b77086a27c429f86bd0b2a215235ec6bd16d2207c69d46bd8496078c5a88b410d7a2e9a5bbc1e31a922d445d849f18c7e191c6a044358a7e078c90d803b08a641740b28b7713e210d45bd8b510c8e35224f8d1df0496078c2dd83cd0e920f4c2e084a32386291c873893d0e52160402a835f1482085451989f10df630ea5bdc24b03c610d45a88b6919a2012400f90c302324d4a5bbc24b03c62d9625b8b3d8b2a28f235ec6bd21f107460e88a3f83c2316a51bc025197527563a693ac8e83109c20c81b10b3628da0e8c71503c2136c3a084b7097227540e848898ca61d343a58888947713a46a349d583c6194c3a6874b086a))) (q (q (ReplayFast.packedGroup 6 0x45434281e30cc22ebc158824b03aa3b4431d823e83ab092c0f1800323460c9401f937f09221cec7f084b503622ebc158874903aa355c6a5863d06a907563a88b128363000ca2c81150cf6317a08ac0bd0006078c5d79461022a1cf469441158e5602f40f18003175e518469b91a3064a34cc3688ca719960c1c125863d04d648ec42d885910ea1b9429f91f908fe462c68940bd8006078c8d18baf007e0f141e98503017a045424c90a50aaa3f8419881d7013e028402a80d7025d045605e91bd000502f605e80030cbe078c0ea81b11666078408a833d00065164330824b03c6346468b8c0516a219ec00d8b9f198e1894651411583c2078c00181b123460c940ea94590cc22ebc15881ed1a4218f408a8cc705061a449b1885c83db000c32f883b0d1607840d881e32346136c0f68c0b192d07b6001945903c6468c0f0865f10761a2c26d81150b7616cc3a685c507b240b40d8832503aa02f4330824b008e15fc03c879510c2335a0f0c1e30006075405e8baf0562197c1258b6916be2d442ab883b16822d4c5b38627169d06c60ea800328b2197c0d8857716bd06c60ea800328b206c43438c56836304540ea81e300062ebc158945903620cf468b8cc719c2328c33a827f008e1f5468e41b1822a075405e800328b2198412581e30d16472c0f08b5103622e7c6638ca3003218920d8c68b022a000ca2c866103c62ebc158865f04961d342e283d90b7616cc816867f036210dc0f68cbf0c4a326a0f6c1ed207e325a0f6c0471efa33643ea8d5283c3078c0018baf0562516468c8cd1195a19fc02387d51a8d0756195874d00061d2c32f81d52092516433d81e103da078c37c432b8e9a000c3a5865f08720756001945903aa0cac667867503c10cae125800328b2075421680bd0cc2078c19586750cfa34ec6558b51086e18945d3432b8af6000c32f81e304961d343a5826909d234fc1958a42885b2d9c33a843483ab10b421a868b000602f40f191a30496012426d9165022a01e400c81d516a228ea08ac0bd03c6046408a8cd116a22e4a2bdc4e9196110b634580bd000651640f191a3049619f4216804909b615ec6568c9716a2046421b92088af7078c00191a30d16136c02494590cfa02f42bf8c49049604642bd94288aff1a2c001865f0496078c00d843716a23b446078f7d166633aa2bdc24b22c910de001865f0496078c00c90b1166606c2216c00328b219f405e866103c6468c5d782b104962da45a98b4f16e62d44135805316823df408b8b57064a1f8a05ec00328b2197c05e842d0aee10dc5af457787ae0f3441d9454886f092c05e8437085a2d9c31d8b530aee4e745a74577817a10b4001865f0e9a1d2c21cd049086910b60f18003175e1abc1eb83c5059a10b42bd8438885b078c0018baf0d5e0f5c1e282cd085a15dc2bdc1e30006468c01f83d30b8215ea216c1e300062ebc35783d7078a0b342bf842d1a3915fe0f18003175e120c6f880d71fc110b635781e300062ebc1eb83c5059a000c216848303c6468c01f83d30b8213b45ea857b80aa0484054905901323fac8038ded028110b60f18003175e3f8406b842c886f078c0018baf0d5e0f5c1e282cd017a51648d185570cea10dc24d8ba523f2035c050816511d915de2758822886f2d7c21ac4e916d906c65d38b8f176a4fd45cb40bd800651640d88681017a125c0f191a3086a15dc26d8a530a1e15dc001945903c6468c05e849703621a0426d8baf0d5e0f5c1e28437059915de0f18003175e1abc1eb83c5059a51640d88681017a125c6678cab023209a421b44db80d60f5c1ec83cd23960a0c6c244358b3602f20d8c003017a11fc24b86af03c62ebc1eb83c5059a06c408c8437050610d221bc1e300062ebc46a80d7241e29242c7850714a510d668b81ed89d234fa0d8c003017a11fc0f640bd80d61abc281800303c6468c32f8baf04960f5c2e283d9078a0f342d983d31fc247e4270940b0aa6035c19880bd0aae20ec0d88d85148502f600181e30b8a1abc2818fe1175e16cc27080d7049602f40d881ed998e07862748cd48363046448740bd80065164340867523f2171435785031fc2502c1258c5f188a2fc4624863b0036109a001c1e100061a1c8fe400383da07842ab81b10006092c21a8cff199e32ac00f8643096e046405e843a886b18ec21a857b193d10d600181ed0362092c59d8fb710b62a1421a8285193645c43328cb8886b092c0d881ed000645b459d442784e219a408c946683db078c52b81ed03c2155c0d88ccf19a209c432c868c83db07842ab81b10006140c26d828313aa34ea0d8c0030a06136c0d881e307ae0f140f686530aae2d7c0188bab20ba15fc16684351a3a10dc21341ed836207b462b442789da2f520f6c0030a06136c0f68577084e27545b4457f8006140c26d89d4884f000c28184db0496078c2bf8d0116a219642138b9b1076330c1588c9f0c4f09ac08b903e8aff00c4001850309b6092c0f183cd07a6123484c86270afe426c7da84b918322b54622834318e115fe0f18c6316a22e1a2bbc1ed0e9a0f5c3a583cd1a76196441d94550c6d07b60f6857718be314401881e3079a0f4c2bf8fb50c4f016c2469099013e426c0eb835e8aff000c25b80310a06136c12581e30e9a1d2c2bf867f0c6e19743138cb500b616cc2e0848d21ce) (ReplayFast.packedGroup 6 0x3e1a5eec52d0bce15aa5eac5db0a3618725e8c191033203425d9c5ed1b86182a190cbb30ace0c825e0c12320c52ede35580ab09652e4e236925696c711cc92847cf8cd2011c3208279003a2d8c1248b9300f60db43e7923a972719048374b638cd2190413c9112956704948024a2b80b644aa4d3c3891fe121ee01d91a690e3046490547af8cca3fb221ec43b25f210f2338c55503963fba314c59102e5171696284e10895013663a8725009a18a45e88be30b8a2f943458003078a0f341e9835d053a19c462287af00aa439c1968bf1188231349bb8c708f5f2d8c92287ae8ce331d430d8bd1079a0f143a4887a809b2f445f185c518ea1cbc5ee872517ca31146268bc118e219a402688630ce118a62e28be317a231d43148003188a31046268bc10c82013443889a68c532f445f185c517ca1a2c0018629054231d46228c4d176e269e3928c708c532f445f185c517ca1a2c63a8003078a0f4c02a829d21ce0cb4515872f1725171663a8bd117c642a434583c5079a1d242e284250c52472c3b98c7517c6186c5b18a448c532f441e285c500060f4c63a872f065e01648738b931589171663a8bd117c6093c1288bf307ae0f3417189a70d16000c15283d3078a1cbc19785b3084a17140e990db024208040b9859117f117161e68bd1078a10943a5874d0c6e000c1e98c750e5e0cbc5f190a90b8a16cc5c98bf90b3a164431486570066026c5ea844a8c531a2c3148ab297f331d43a4877297e71d2c3a6825117e618da5fac03308952fce3a48f9a839304dc0e4802f11392fb601a91ea97cb000c5f68be519012fb6001827b04de31e25f4c36926a12f9613d826519352f8e62f873718e92e4e0018b93190232441878bf497273044186831117f92e2e0018b8b18fa2e4c15d8cd092a3016414890e6926706e44a58933031625425e2c03d17891c165f2870519c92f7e0238ce297bb000c320863d192118a6692862897b30a3433b4bd582421382192c46d06492ea608c8be69717000c5d48b8b19152ea615b82b517512f4639d8c74979b190c01582b7265d2e2e15c8b8a9797049c8d64bc782122eb25e2c55502e92ef601780570392026a5dbc3cd07a61bdc1ae9020976b143c7af4bb187f20f842e881f30f6a4ff482f49d586ee27520f7c14b03dd1b8e20582a705f20d3c7f381eb28261b8c00a920526b92eb613b936681a303140684ba7819a44521d5ce3b1aee06dc701435587560d525d1c65927192e7e006908e961b142c5864b9b9cee2e5c6bf82691cfd2e5e141826b1ae52e3e1ba82e908412e1e1c391ba97070d9c8404b7f85de10825b8c4f323011d5617692708be303f498e43b38be21d0c29685cd0c12211444888330eaa1d4c2b483b316e12dee2e88b752016136a5bbd175108d2dce07e84111f812db61ee837708392da6208928a96cf3ebc5ba4b658e2e25f25afc6030c41136e1f084da96bb35f474b81bd1c112d6e2748ec48da709e43694b538b6616ec30e4b4f8bd2182a5a6c5d10c150e0e2018382968b034c16346278302189a37cc5eb0df12d061f38eda87070e0c3fa4b3f87364c32524c401167d1d063a08e7484c33b74130827304ee097c77c42619492098477a4b3d8d46129259dc0ed261d2cd697a918496270fb48c24b0f85760ad47894b0b8c863eca56ac46b08ee369a54ec0d709b92a162068210906b20d47c24a5388323a6a524cef104ca3c0a521c0fd249928fe1c68f98947b0ffc63b47838f0614ea516cdaf145a36e2310c0fd0c4128ee058812e946f1dac30e49b5936a39d2516c4671b8127c61f68424905b174441649d5a80e3dbc99f497d87264bea49bc4090e220e3c1af83bf274d23b62e883e1286d1b9637280ea91bf50849ab489381fa45aa444cd2701d521ae2378da890cb1cdc3948b2e905720aca03485da016107242ac4a7230120ee2d6855a90631054172482d8c163ebc29d482b8f7a182a411c0032349207e20681950fe905be0b7855a8a8f4d5c41885468f8f0fa43e34197882a065a409c5e325e1204617c840f16991f8e12692fb0e520a823eacf8b03e11f1e17c838306611eee22a8eba8af71ed42bd435b85f20e0c201835a8f47101c970478d873e089419947839f5e168a3a0cd8304c63a0a391d19f1ccd1c5620791688df3145430746e78bd650fa372c72319651b0e20392268d7b0a5c35246b38752026a347c4191d0d1a3674984191d091a26322944a8d0b0adc07946838822065a33ec5ad08450456321802b056e1acc08a46278bda0ff4a00462188223dc22dfc4e91da516ae23a92108b1f1044108457f8f6e20b42a2457b908e155a2bbc3e90855155e2f4860c89b70fec20e443f8f7616aa21cc2db22d510de6c68ef2886b16fc927442d8a8610fa1d5c14d029226021aaca2d12fa052c49b433d80b24392195c043021e11dc03c424b808a092a192c049003a410a125c01d037609e403d423f8a862b5c187881283db12e446f41e38c8628da0f0c4eb1be907563228114836319cc23681191125045615b8273043d02f601f800321e60eaa001c1e30006468c1e283d3022a02f4248882a822b045405ec0bd18b504560d8800328b204543a6874b0cbe41240f191a3064a1984183803f04964dfc24891f90a7e07546a38d4f0c761a3c82d862083ab000c2488fe1096a00fc9bf81b128b2)) (q (ReplayFast.packedGroup 6 0x6247698ec508e6302a123c25f0cd211d4615418980d6001475c8217048219e40c441c9896a13446048ec4830f011c6368c710f921f44429879523aa091c3c28ed30cc2118c2398ec51a3a11642b89441099e147a011c02b04be499c05281870f91001610b88f90046118c0028d81003a11b42348ec51d5647a432890bd1baa3834089873d1b02090474e829b037a43b453a8ed2800b008c47c867300a6097c0028eab00561194762856521163a7412387d7017f3f748eb8428800b008c23188f90ce6014c12f8033174a194422784b50a7e072408290a5217a3b5470680270e8e1f243e688530f3e1f9c5f082491bea048402a8dd5056a02fc00287ab036a027c14c8e9d06e20bd20e4c8f90ca2008c2318033089e14fc12f90dd2116429485e8e471d3a3b547068027026a06e43d5402391f2085c4068d8100463b1425081c91d561f948f48ed1059631a454041c991f220346c080231d8a12842b2845304be07241dd480d8ce600745ef8ec5101a18946ea4bdf8ce6014c12f811923a22f7a406c01d11f2097c8f48eab0c96462c3e4880d0d12087c5eb8ed1056212d436048f99d9a23e4766867304be085c120846308de11ac2338d811d8a3aac2b28c81006619549cc80550f9237d44298be099033b3410b82411baa23e4231846f08ce36047558565005a133432a80e3268248642f083f30aaa108a615cbfd10a613925fec641217123e6320825f2899008e12f802320763b32421d0551855008e12f84eb1bea01540118dd5005a462c09087c9101a47ac755849b102a465c76882990c8a1a2415b8e9d004e0874706830d0ab23b52011c25f09d23b4c339805303da3aac24d933500461a248f08ed11daa2ff4396829915d91596339825f024e04946ea8df5056a008c5f0942d1eea1f5c25a8eab1fba2e947fc8ecc8393072470685b508531cc476a41c98ce6014c0e487d71036092421490508a1343bc86e83bb9d72422c723864b04be09046358c6f1d3a0d84421833b0fae0eec47c8fb71fba15842b2884f17ae1a1492f8509190134ce08c8c0a9a5f37d4695c05f09d242fc75c4c0b97be41146054d298cc6046423b84e923ea3ae40228fbf1c8d349e769848d093e2d6c75c4d259c1a072442d47058e0a1b4c6ea8c011c192bb674e8e8f1db2028c20c8aec9a471c2c180835e9a43002422d4d1d8156130c80444c9889a113c26484c10a92172268cc28d013d334e2aa8cd29a2f003400481ae9a2700c48e64d0f83d24b34a094d0da86614ea684c2a71662295a682c3e1201934061b487d4961f2c3c6ef42d1809e0b42673c38919cd2dbe5b792b4857f000c15f4be38c0a2f8a67fc405184927561ee89d4961b141c58641ef8baa07ba43dc00310f51e8e1f487a2885b00a421645ab88e216aa67dc04721f533de1b6938699e7000c8f34cf18006469a605c0471815187e017861e8eff00343bf495189462542408c38910210cf6146833c99db192ca1342238622088a5dbc0032365131e2638bb699d712248924ce9808e48da5e1d19317850b4613782d099cf102c95742cf9b9e0b3a672c3f119cd338e1e891a0860b0f741824cd98006362a66bc389223d320e0118c8289ef09e427b431f80060c7a66ac3010dbd33461fc875485cb10243b682e485cf0d4c173485d90ba1832667c41307b52d161f98b4498fb31f499f4ccb8046407410f4cc7809e475476990a31d95330e1fb85e9201d32fe1f083f90bda23b420f810b1f4932ee1fd8cba943b0f9450e4cbb8ed24fea65cc53d250132d62a4857299630f842eb81f0995b11547354335866a1cd41964c65870a3192651c5ff042131f64008f6d1122328a63ccc791ba631a66348c7d1b8d32ae1858ac4994f17b48084ca3980e4b0c97647578bd61d5a64fc8070ffe2ed2212c39b0849326e7748f05056a37922a3c52d0a8d325e7548ea109f237ba648c59b0a45098e73192791cfe098c7374c0f8be6060c6074c8b80e2071a0dfc379037d32062e984a7107131f615b8dc8970b0fe45c24c7998d239c415a8e8c98d30aec15c8e64868f0bdc1a34c679c7245aa487c50b121d31961268ff0932702e405b899292d7181c4b5895e98c7318c6b68e4f037a37fa631cc631ac606ec70b4c63837206dc6d04c5f85c64e3416e4321867e0c82071c00f0012038a62dc717226528865108208989b0a248a64c4985f20e1c1984c45882243aa620c5cd196d1e26660850f0f11145e28b85a2987b060c65b4a37882203f4106475f8e1a1b343af45fd8bfa28da61dc3ed074e414a61cd35f0f7a2ed21cbc405072d30de3b393b2986b1db48bc4c339ee247c45ca4c318bce2f92617c5e7108e2f92612c3a513e11dfe009801127cd139e3a184e709d21dfc44a87529847457c00690dc983f0f8405a90732451306e1bb8c0e981b1da45b64ba38ed230323b7c2a705ba3e4c5d182c68ec317f43b784090ec11f561f087d509b530567b68612982317fc8758f730421303e1fc926f041130361fd8b388a8f17540a78546858711cc38242bf857e0b0c1ed4819803a0464236881892670c2c4994c0b84d24752604c01f08e6011c9aa4c05857202fa600c0a9006a3dca12bc63107120be4319862b04ad2ff633a91428f0b010c3c24bf980c2116a5f9cbb9208a4972087cec51bea043c6c04be58b9a18325f1c749082a) (q (ReplayFast.packedGroup 6 0x1fc73981871da201f475c924b0232044c7628249a3da375203ec0751d9a0a547698663030e3b4431d828300fe39cc05e8df51c1a1a1c17a82490d263b14430879500f90a5605e82db1be9092623e8336830f02f46fa832500ea3b34141807f1ce6061c3ca8861049248c47624249a6d6250a0c3c0751d9a01fc739803f1c1a092403ec28308ee04642748bff00fa3ae472381bd22063a7203fc0bd1bea01d47668e0d004e001432082771d02061c6c0837d1da2195c14a885b1fba4e647fc8dd5056200e426b8bc100fe3b146948ed2852b3604766827706560a5475c432b800a3a04766827706550df66c080051d023b3413b80270d123f7442d82951d720cae34382f5231a198c192c2db1da50bd62318336852b11bc9094187800a3a047668277030e3f7442d8295064a3ae214ac05f235d061e13b93991ff21a246ea82b11da2135c84b40bd852a02f46c08483092a061a05ec29508c602f473980751d9a09dc7068027008604343c28c4305ea1e3c3ca8dd51da23f74430865709ae3fe4158807f21fa3b4a192c6410cce1a4217ac0751d9a02f473982771c1a009c34487d10f2a00147408bff17ce391c5dd8eb8852b02f473980751d9a383401380051d022f1c6ea829505e342a475c42958cce09dc32088151da2466434440bd81da383432f82950042006c6ea8d81017a0bd475c84eb1d8a125489a40bd8cbe00fc63680bc852b197c01f8c6d05e2360419280bd8512016405e829510450c961788d810cbe03b403a8ecd1d022ee43eb879d05ea3ae42758ec5092a1f947f091351da212d46ea8109014a301217aca2b0cfe0b82178c65f007e01d47668e0d18da31c40868283043606f40db8e9d1c8e0bc47408bb90fba1e5419594291d8a118c23784c91d7215d493442f186a60a1c881806304b60a5675c86810361086e141821b08c60a5475c847d10e23b1214ac10d007e492c2758ed104934dfc762421b85062fcc740810d1fc242a475c924b09d63b442658ec480eb383403a8df51d1e086c75c848110de360400d810d23b63a0400282691ce600fc7f491f900ca14fc72381b7026a090c5ff8e9d0f1e0a543d4910f20b9086e74780751bea194470682f11d8a47a42498dd50042086c74082f5089a3f8400482491ce50bd610d8e8123d2375405281090926194425a84cb1da230143d087d109f23b4c876825d051641b4739421ba3d2375424986510ce6001473989431fc23b4425a82b9285a097410d42f180ea078210dd0ed036313e476941879d7213ac76240759c1a061c02e805500c2017c7238d811d723a047478041092e42d476a8189003609a418781b100ea3b120c3ce0d18da086c7398cf31d023fa475c8053092e47e42a98ed51d1e0bc412e8297052a360474e801b030e0c3c03a8ec505ea2e4a03ac18723d23754089807505eb1e4c3fb873724423b62178c21b1ce600fc24b8e8f18da33cc7408fe91d72014c8d882b105ea3b4c17885bf1d8a47a45598dd526ea3602178c26704d20bc217ac4970ca243b2178cd8104bf19dc74e421b9c1a04447408e8f04363b148f491cf1baa3ae4124c2b5004e215c6c082750226012412f828f1d3a061c5b0421b9c1a04447408e8f004e1944124849710ae360413a811904be0a3c74e818706160bc42a98449089e12d401c8dd5056a086c3e687d10f3e1e5481142f19c1a3a741858d81042e3b541998c7b114601240ec90931d71097e42b8d810cf6096c398873d06723b5474e818706f9092608285031d1e125c42b8d81026609d440a91db1da23ae432282b7064907262bc8e46830f06f485e8e0c822300147474023890616145fc4005800a3ae40118d81030e3aac4378ecd022237d40e4810502422eb46ea41c9830e3aac0118d81000a3ae443780330906016c10b82410ca904460118d81000a3ae40c38eab10de3b340e48ec50906097c5dc8bc702221f646ea87e7102a0bc415b8ed08393008c6c080051d72061c755886f1d9a19a4320825f039251246fa41c9804636040028eb9030e3aac43780330906016c10b824115660494359829c830f008c6c081871bea09247628125039109260c38df5004636040028eb904be0924769924508c6123c0f68ecd23563752124c1871bea008c6c080051d72097c336824903da37540168121231e3b3424785088493001475c80231b02016c23184711fae3b320e4c1871bea00ac0118d81000a3ae412f91cf19d63b340e48ff90f92214c6638247a382391a0e4c2b1056e0ad47688dd509a24f220c3c0231b02001475c805b030e3b1461090d91d99061e0118d8101da001475c824119d60b82011c0051d7200740e48eab048e3b3433c824908e63b147ea91cf1c8e37d40c3810d00463752124c2471d9a0724755864b003a011c0028eb904be320c6ea81871bea473c76281191a6630248598ed3096a12dc15890df1da1061e0868186848f07241238eaa8393007402380051d72097c0e48ecd0c8219a412491d517723b4c6fa924508c611f42138ec4849300743eb88531fba2ff49cc868908c6375440a8ed08393001475c84810ca219e4023825f039237d48e792451d8a3b4c08c91d50fba2efca0787951c1a2ffc72341c9800a3ae42408679003a503c723824303131cf474e4187800a3ae412f864b030e1a240798ed1056207241238ecd21be) (ReplayFast.packedGroup 6 0x10e01f8d8100ee37d402180bd0036383400c8eab18da190c3988ed5085a2b5c63d84bb08d239cc6ea8eb9006e019c6784077821602f401f8d8100323aac00d8e0d005219ec67c91cf06723ae4234804900ee1e3c3c98fb70fee2b5c76a80bd007e360439e8e9d0e5a0dfc76c410b9d8a042c16d8d2b1da5042e762803f021e042c74e8d811d1e09fc00c8eab08e602f4098889f11a1043e7628d8102323a3a085c03f1b021e64723804500323aac23980bd0036383401480770f1e3edc56b8074817b00fc6c0801b1c1a06f40db8e9d0f32391a01fc01b1c1a19ec6368bb71ce600fc6ea80bd1bea043c7478df51baa3b1408580191d5612e4052864b056a04bc665827321163a72087c4a122863b4474782bb00323aac25d8029202e1e843e8873104463b5205ec03f1baa00647558c6d176e39cc32580590cf6006c70682db1d1e3b4c05e8ec50942450c76884bb21d221a47ef8731085a3b5205ec4e9017900fe02c803f094244ba01fc02d00b23b1401f80bda1b23ae201fc05909462f646368bb71ce6006c7068e9d0852006475584650b6a09cc747401b803625446c0401b817a3b1400c8eab18da01ac00f84730036391c022803f1ce6477c43d921b1d3a017c76a81bb021e191c03b878f1f6e10ec25b84b91da2171c6ea403f8036391c05e8ec503120064755864b08e6007c13c824b0f1e3edc7ee8b630876087c76884b50562437c76984ed00323aac00f864b043e0ac4239843b096a2d8c76890df1a5e3b4a00dc03f0aba19ec031801b08c23ae200dcc6d00c621ec73987991d3a006c09b80191d5602f47628473003e01ac02482c30e0a3754087803500f21e3c0e5889c817b127405e4165836237d205ec9511b0200fc2ae867b00323aac636914317423b4475c84690e623b540b28e47043639cc8ef887b1d3a3a3c02f827f017a37d210dc0191d56007c0c4824b04f21f2a0b2c9511b020064755803f0aba2e8475c84690f323a7400d8a4480eb1ccc76a403f8e7a01d46fa803f12a2360474e801b05e219ec8a18ed11d1e02f600c8eab08d2007c3c2878f1fba1a1427c8e7324863b4a03ac03f12a2360474e867b00323aac636805f05b621ec7478ed3003639cc03a8ec5239e450c75c8ed108d2012433586852052115a03ac2db1da613a4178403f807e122c75c403f92a2360402484631d3a00647558c6d003600fc02f82db10f63a3c7698e730cd6192c22b88191906206c7628dd51f6e3f740918bec807f127401f401b84fe3a3a00cc01b003201d200ec29700fd006600e80190932360200cc01b003201d685e8ecc8033006474080751d7202f4762821b1ce6059402f81e0843701d475c8ba91d1d02f6248801c803333a403f801904e20074231801b0cbe0c8c7478cfb1baa02f422084cd18fe3b140da9256817b006c2aa920e80333a3c00e84631d3a0a14345806b003602f46ea80191d020a8c33487cf19f639cc3ca921b0439006600c801d08c601d475c8049188639cc0b2805f00c637d472381bb043502f600e84630036091403a80bc848b1a2c0358e9d1d020a8c3e78e7324363b5431e82d1288e061e7238c011be902f675c80bd1da6007416d8df509d6124476241659d1e0a0c03a8eb90092199c00e8463003631b432f81871d3a02f476981651baa0064089924b00f23b443ca938d10c2458476a8b6b0dae0b6415f41659d72059472381bb0506199c00e8463003612446698ec51da224345c94165803600f409b80150aaa072c0b2920e843b21848b08ed4830f0a1c59940bd803a12445ad407588fe007600d85591daa007403a863d007a15543bd91f9258a3a3c25a8e731da20adc186821d0f9a3f74433885b26761ad203fc1111ce5007600d801d048a39ca00ece9d00ea006c2ac8ed50c7a00f403f80bd02223a041468e8f1b0200742aa877b258a12d47688689056e1f347ee886710b61ad4311869282cb1b1480a40bd80fe01f414681651b0101fe03f8d8102223a0405e816588de0bc205ec075148901fe00d833d00fb044474040758036097403a8e9d00fa39cc13e82651b020cf4740407d8cbe2cca03ac25d003600f4142827b04de36047398e811a26197c8fc81650479006e00d8e8e807f07847624023a1523a0200dc0231d72006c03f8e73007e02f46fa80751d9a383424c90a51daa061c762846b00f9061e559812505260a2486e8e9d1d022f6c723407d80ea3b3403f8e73007e006c05e8df500aa12640a890a51daa18f40118eb90cce01f4349415184ba0a0412f407d80fe39cc32f801b206214fc24c80bd1bea015401f8e0d10b621643d4807d047a027c04e90c7060e06d40908e471baa04d4010815080fb006c03f8e7300463ae412e828923163a02011c01b00fe39cc05e8df500ea3b347068a2b0d0e3a04135865f14561a1c74090ab0906198402a803f00462fe404f855d0af20a4c72387db1d39006e03f8e73017a37d403a8ecd1c1a31b46388d81003601f41248eb9030e118c23b91f91fc23b142a784c10ae22fe20c3ce811b023b340c38d811d02011c7668283052909266c0807d1d02011c03a8ecd0506383400d846f04920a5676281192411092603a8ecd1c1a006c03f8e73052a3b44925811304910a5601f937e830f19a4023803f1116189431d8dd51da2135c1628bc080fb01d47668e0d0036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f2c7478dd5250a39cc002d1c7000a0ad43e68e810fce1a1c9a483371be9000674780251d0201dc0008d8100323aac00f804310c21e543c28df500be00a400d802b1d8a129408c8687008900ae0128e8100ee00046c080191d56007c02188610f2a1e146fa805f00363b3442d8fb70ef212d47ee8c6d18e200ac0f186851baa39cc054812320b200dc2088e3920c2039416983f307b604f409c80478cfa0842015c503004a3a0403b80011b020064755801f008621843ca87851bea006c766885b1f6e1de43c08859204e00a46358c6f05b63b4c331802b0ba6007c024939100f213d4277852d022620e2022c079008a0724230404380ee006c34b8ecc804b00046c080191d56007c00d8ecd0c7e109c7628029004a00ae2428eb8804b01dc02140018052011c0008ed11d1e009474080051ce600c400d8ecd0cd201dc00c8eab184e01d46108dd51d7237d409080a906960b1402d909720ea1364672400180363b340128e810cd201dc01480191d5618fc349885b10b23edc8c58eb90912000476240258052006c76680250cce01fa012c02500ee00a400c8eab00363b3431f8fa9096a01f476284b7184e3b446ea848d1d7213ac6fa918f212e0b14739402580520064755802500563754739828916a23b4405e84b7008d02f603b80191d56006c766863f004a37540158e7305122d44768869310b600a435886a7091a127c7698eb91d8a0b6c0f0407d893e00a203bc07700fa360203bc01b00ee3b3203ec07d1da200a46938e8f04ba006c7668c6d18e20a0c1358277050236047408e731d3a00c445082d480fb097400d8ecd00323aac747828304d609dc1408d811d0239cc74e807d1baa2fec58583251be901f60148c6d18e20b0416a8ed300fa01fe2468eb880fb00a42748047893e3b12014c01b1d9a011c6c0802900ef0a0c747402980ee3a3c430879510b2214c0148eb900323aac0238d81003e006c76687851bea0cdc34384e51d0100a600c8eab008e360400f801b1d9a01249b6885b10c23edc3ca877900f212d40828551005101de00c8eab00363b3431f90790d2a3ae4028c01b1d9a19a40114047808e3a0402c805121ce3834747807d00ee3ae400d8ecd00323aac9b6885b1f6e2b5c76a87350e5e3a749248ed880a33a3c03e801b1d9a01dc75c8667008e3a0400c8eab05120a347398e9d00a24db48cd8d2480a30a247398e4700a2006c766866700323aac5e6802b0c7e31ac637936d10b621647db8fdd204e2f5c427939901e6115c25a84a70a5a375415885ef212e078421e407d80363b3403e8e7304ee3a3a03ec0471d02016400d8ecd00620544747407b84ee05440188e7280ef011c011404f85fe4bba023c01b1d9a011c1358e8e808f0064755801b1d9a011c81c8df4808f011c768801b1d9a0064755863f009e3ae403a8ec50cd2049429184b509a237540128fa880eb006c76680191d5618fc421404f9d1e006c76680191d5618fc445804f048d011e0888e730062006c766866900323aac31f869310b621647db885303c637540218eb9008e0a4c7478e9d1772441c6fa90cd1c8d011e00d8ecd00323aac6f888e102423b147478c211be9010e00c8eab00363b34334863f20aa1a4a014c5231d8900760e78c228037006c740807f0e7a011c6c091c31c8e0074706813500323aac01480431d3a06e411f8428803b011c6c091c31c8e128c021801d00363a048ef8e9d06c20cec51982671d1d019e28789188087010c00ec0471b02006c00e8e808087118c0238d81008639cc01880671d72016c33c845f013d019e0238d81008639cc018865308c6006475584651d8a43b45598164808f062400d8e81008e0064755801f18d631bc13680431ce601d403387d70fba3edc3ca881d00f606d40de81bb1c1a391c09b90930fa63ae476a90510c8e17bc21d90c3094e174c2a0883480eb0064755801f00363a0423484731d723b1484991cf00ea391a033c0671d7201dc8498e4680ef006c740826d008e48ca03ace8f048637d2033c01b1d0209b45e9404380fa006e00c8eab00360974148828b051e36047398e8f1d3a007c021846908e63ae47629093239e391c6fa81bb24ba02fc3c740438086383400c8eab00360a2c739864b0522360400f828f1d3a3a3c12e80671d7201246418dd500ee1e3c7db8fdd17ae07540798075096a3b441588ec521be16fa03bc0191d56007c3c2824b030d01d600c8eab00360a2c739864b1d1e0a446c080671d7201246418dd5003e0a3c74e825d03aa03cc76882b109a21b02033c0191d56006c1488d81003e0a3c74e8e8f051639cc12e80670f1e1e447ee87e723ae3b543968ed9083201d42438aec80eb006c747825d0522043c17940678086383400c8eab00360a446c0801f051e3a74747828b1ce609743c2824b1bea391c8e78c011d8a07b46ea404380323aac00d82911b02007c1478e9d1d1e0a2c739825d037a019c3e8879524ba37d401f8eb9239e3b14087847309ed00fe2348c1280373a3c03b8e730086042c01f8d8100323aac00d8e0d021a09d46fa91cf1d7211a402486d30b6a01d474e4077808600fc6c08c6d1d1e044c0868dd51bea00dc02f8cf080cf09e40ed4043817a00fc6c080191d56006c70680291d1e01dc6fa8043102e1e5c92e827f0311010e747810b0cf6010c768849d2285) (ReplayFast.packedGroup 6 0x243c90c90dd1d8e38246be8eaf1d461cbc39d84691d8633bc74b416780521c3c03b83f303ca181c4188415033a135c0d1858b10ca1cec48785270332089c0b3905706360b1a113c5791966068c0d2819d082a2f140ba8321054e089c93f419989ae06621a1c77b1d5e35f475185a308d221144808c15119101de2c180290e1e1d3c1f986070aba162c03b85791ec2000428785211d8e3abc39787370cde3b0c75e86d10dfa21fc442883d1f6e207442f80411d461dec90c81fa8083119c9b6945f08ae4e4412e8e090082439c6be432185b63abc0008ebd1d2e3a8c73e863f090d01de2c580290e1e1d3c303855d00ee42a47b080010a1e148473e8ec71c820d0c39b873b0e023af474b88870fbe441a03bc58b005201dc06f92190c0e162c290850f0e1e12e47208ea31d5e000439787370e7619bc7618ebd1d2e1b44233832080ef180438780770b0100a6014842f124515061fd884510a22de4404821a885f160c2a883fb0bd6153c2c580291ec2246c48a8911085e2144404858d0a81154601489088a9f07940148f610b16160c284854f0c0e148466b858d115a246c48a891111fa10cc28883711e8a1cec78d41b1871206c22a7c60700523d842c585830a12240c48089050866144429087731e8915064568b6d11e501de2d780768a7f0f3c64945398d7222ea26cc4d9002914de2e6891a8a470fec6064285850a0462284c3f317020b3a27bc72f0e760cc227ac71d0e4e0cc218dc003063513be6dd85ab10d63cd226bc0c709ad13b634d869f0c6d04e62088138823f168c3d3811e8223044451644e58c561bd226cd0572291135e06c9326844f0a9c11344d1a15249147d044cb8a6e1b7a113c3f3044d0e761538f89010e488c2654087873a089404392fe899f0f745f444cb818e005225ec3f30b5e14e403b842301b205d2122c5ed048a183a25cd3b51d8d00a67b086070a4a00a225bc6070a2a1dcc66444a38c0610447b88211033a38e224ac5cd0b9e2822217c511085d124e2838916891f0b1c165864d24f5122e008800902e9122633a82e0890f119c4414483849a0e449d0436584aa0d92240c2b505b911fe2e89434831b272c9ab8b1e800f06343d6800688fb1c1c657445f829a070a226c6d9221511061c491ba887b104415383f3084e011c11f8e39200e48547b84047831e054c02340298ee600a221dc3e503e510a611f85b702a63b7a213c3f30fdd0e9e1d38f98883b1d9c95642478bc63eb49b282471dcd0a161428d8e87771d2c7f9438386e22b8a1bfd12903550d4620283eb054e0d447cc437da4321dec84f434b9fc60fc417c838925964b043bf8fab068f38e496e4341816210c425e433d85da01ea19dcfe7069e06ba195c73b1f310c9620393b906031cec4f842f585d63b82179cac10a76271a178c5d113910b661b88cda85af2d6457242d5976232fc084811727950b461f692a8858b1db495042c388121db497042bf9f260b1c3b78301057d07b63b681ec858317749358423006a02a620680bd015243aa15dc76d25590ad609e8063035d0a56200874303be3db444883410ff50a3e17c838521190a362e792d2850f196c224427b8e2e0e0a13cc6f10f8d09be38987090c6d09b61f0818b0be6288212fc4070c06097c361408f811e4d6c043801484cf0ddc5c240db8dee4dba064c0c901b60052132c40118b1097e6008210849717a427e419987e607ea0c8c19103322e9a124c5070c15091e0a980c9200e08fa122d0951089090e17683f9213a49c211fc4111c72083211dc0f9081a17841068f71033616e45d380f3043903e607c931a8443201c3ff821f8a1e168a0e9c1d322d508767e190d283a703e40e9421b8ed210720f6c7a305ad078e1c487f483c305ec97a41dba5da13b460341d5895a18da0e9c0f51f86204a0e4c5d5029615fc91741b185f244f20c4c5ff0bba18720c3c06f06f2071a0b2c3e9209d05462f48801100e20a43ff84ff0b4e182a09cce39042904d62d187a7264504667978dc104da3bf2089c40b049a0b7c63e83cf06ce4232088c1111e9211a47ab411188ea11bc79e410f97ee460c1a3410d88164bda085c061202503ce5d39173015d03966f38b0e817f18f46a640bd8bfe4a7c108407f88062e3497d824d079e1bdc9c782de80fb173c37c407b87be32ea03ccd17236901de1f9820080eb03f4170405f80be01d4495814f12b501d60a4814d136d017e4cc894f02962ac2028c31110ee0882024c2891a25011615f823a80870f7465d402b87e2287a014c50f1d8d009638f832e804715cc2e4401b8462347a00cc2ad0029001609a804b0ee90006747800500363b3400c8eab000211d46c084671d72016c231807a800b006c76680191d5600042338eb908c6014431f886300363b3400c8eab000211d46c084711d8a119c75c80051ce600c4675805b08c6008c2bc8e47198e3a043438289066e313404f8b871a124672011c01b1d9a0064755800108ea36042338eb908c64542002c0251d3a000423180191d56006c76684671d72014423a8d81000a073c0e98e471c1a40643e488532196008a002c00108c60064755801b1d9a11c476284671d7211d46c0805b17963754747801b1d9a0064755800108ce3ae4231863f0009009600d8ecd00323aac00084751b0211c476284671d72016c231863f03ae)) (q (ReplayFast.packedGroup 6 0x3b415f871712fa1104533927105d228ba15fc40b03ca0fcc15380d3057e3f0204bc393049a025c9bc455183c22c120f1c1e103c61d9c1e482d483c707840f185510c0217d22a8c5ed0d120a341fc85ed108a211c4288f6d0f6a20243098b6d02f6154433686410e2e1a148dd46898bda0a34343c9b1108e1ed44028a7a8d0b0d9c1c4933f07be26220f1c1e3142d19f69f689768b170e242c541e383c217b40f1828d0bda211442388511eda1ed44049011160a0fe43098b6d02f615445738811133d078e2f6828d0bda21147b6901115ce1c5c2058845108e21447b68fcb0f6a202458483f90c262db40bd855103c6268a336c3f916da267a330c3df12e5078620281e106023ef2157c2af0d9d05661f6921f02b22e9a0f0c40505ca19b43b3857703c225dc50c85eb0cc227a20f0c9cd080a0b9459685ed0ece15dc562853b0f663db4808933d03c22b9a33bcbf70ce72014534466d8cda285a337cbf713d119b61728b2d139a17b4202866f1eda4e4c80883cf0cda2b9a337c5cf0f662fdc4028ac5240e2a42320c8451eda1902311c845108e3db43da90110c4519b61c790768cd321144238f6d0f6a40445fb8aa08a0302c42804667a59a0cfa331c80515291986283882c8cb70fac95341e1871e4a9438b81e08cb300a45494655a0d607ea325c5a3108e1ed440288c08c8f17a4322cfaf0519190e4228829090519068088ae68c7b507c573463b9356507c49842358de605b411a462593d61e0c4bc4623935620145394601908e1ed44f0880512ed02ee4c988c30176239a2fac5e9051914a628a88aa84db06e45bb40df87e6037a113c769044d086e1fd821a839b0ff41364079839a01e2022c6590089120e2838528864f143c48741678a1e059a18dc3270635100e205848282cb100c0b240bd881a02f22f9c76916f5175616a8b2a8b8f00a459342c387d20b0a2dfc40b18c9095e20582568a033e64153840528260fac28044e78bea139a2dac3f9144116be1c987e28b4f19b48784355836a0d522c5c3ef0dc516162f9882a8b0307945e144938a1e124a2bfc50f114d15d65008565a83e2b4a2a9c50715e515461f08f5d03724cfa2a7c80517ee297a195c14b154d0c3e6ac830f155900a601492a1065600a227ec4fd173509f613e8ee489cb139439f453fa30e4904391442f850609d477640df9a22037c21745298bd24ac2186c30d1cf10e8e1d182a28a430a9c9d782a71f3e093c65793950195142629c8ca48a030c7c16344fd8db6409226cc64d26b10a162d690ae84e30b3419f86ba809f067c027411982320a146d282711df5135e0dd8d5e897b18ac8bd44b983d23f4a254d27d0595038e07191ac88af173c4b0442f858e2ccc19fc2cd0cb20b1a0d3c255034e435a190c5cf16350c3e1f289b285ab2c14167c769165900a658280290ed22cb40148767079101061908ece805300a448380410b16181c21740418b0600a448380410b160c3c6988ddb195e1bbc11982a707de181c28785271cda0b3c35c82c8859f1c3c3a783070562157416780011d863a8c3688ced0f9221f437e86650e6e3af20cec7a510962ed2014c02905aa162c0ce402980520106303877280531d2418784131fce0b540148ddb1a6232bc2c683ef0b061cec02087c3206e1ae47ca853e833b181c487939680830c1c2ae86070b06162c0ce8529284a0b3c392872f0e761cdc2d18ec31d46000474b8ebd108e1b4433287b508ae21cc43c8875204e21f47ef885b00821c0c757833f0af2390222bc8811eba22fa167c4490cb60b3a16ac58305a910be287939685ab115c21785d105aa285a251c53919bd115e21785d1176a211c3da93ed01620a9c18783ef2702128a217c029085e27042e68456885f0c3c1f782a7085e128c11893a2885f00a44dd8457005226ec5da8845105217a4287830f0c0e14940d48ddb1a6232bc31c86ef085e3b0a243c5e9094e141c27e430f8b160c3a22bd43512ed10be2ae874f0e1e45ac659800101da1b1c36884ff0a0212a43379086861f00a41879417085e240447588b90a1617a430788470f6a4d5c29d89050b0a2292217c30f121e00a4187842f282e17b430788511012211c3da93cb090e0f74267933f06ea115c07688b718b622c2243c457116910be014830f085e505c2f4860f108e1ed422bcf5d0b0616340cc442fa82e22d445785e90c1e214440484cf28310c3e2c1830e885b17444d943438ba217344d6430f8a1e0c3a190c4671d750c3e3038029056215742938ec70ee61d3c3878001061e12d42c687370e5e05cc75e8ec31c1218f433286d10dfa21fc7db8fdd085a088c75191f91cd90c3e30380290a4e3b1c3b9870f00021d3c158855d0b1a1cdc397873b02e63af47618e971c121994368830f0dfa21fc7ee8875044622047368fe11d45089e2f592aa83531dcc76341a38066449a0cec607284a3b8a065c4d9019600520ccc1a9117a22a40a488ee82cf141c48940778e920a9c66740298b1a160c0b3807700523d8430385250c021d3c2ae870f0002162c4878e411d8e1cbc39b873b1d863af474b86d10cca1bf443f8887110a20f47db87df103a217c8838e7d2152160475784bd00821424751416782f601dc30381671ec214940cc858b0af2243c5de83428333181c7b0852500521c3c000807707e607ec06c858b0af2) (ReplayFast.packedGroup 6 0x7942e782270dee16141c481a10c0111062e78515164e089c37d8ae703ca335a203c159070601f44288809075a211c3da90bb014e2c9c2e78515044e1bec37b833d03de101c4c585bf12f50eb61bd8b7e870707bc0ac85cf080e0e0c5d186fb075a110457385cf16ea21444048ba30dee0fec280927105d216fc46a450185f20fc40f285cf17461bdc1ad88c5071206862068c8d033606844078ce7065e4b2c9a28019063511062e78b75108e1ed45d186fb0882237440288b68883173c5ba88511012211c3da8ba30dee0fec2209271100a0ba42df88b08883173c5ba885110122e8c37b88b309b60dec2df88ce875b05642e7838317461bec57381ef02b2101c1c183ad0b9e2dd4428880917461bdc1ad83fb0a0249c417485bf0882276a280c1ef02b2101c1c183ad0b9e0d6c22089e2875b173c5d186fb15ce173c5ba88511012211c3da8ba30dee0fec1d69271100a0ba42df8982875b173c5ba885110122e8c37b8d5904360dec2df8a248707101c0ac80a70a020eb454683df0706086a280c159075a07bc0ac80a70b9e2e8c37b83fb0b7e2a3c93882e914a112de4e388051519101e0ac80a7080e173c5938ba3084b1bec57344078c0e056420b8773209a07ba1d6c5cf100e1ffc5ba4279900e1ffc14641ef82b2173c5ba88511012148c562415982b207bc25b890683df05640f780a704f22c9c49083ad084a101c2e78500884b173c2f3860d10921ec40378ae8880f29642038c2480df06140374279814e09e44e88b291686211c3da866284f3248428a85cf0b8e179c3059207108e1ed44e78a1d158d07be0ac827903dd0c0637d92d084f3181c48f851504f2101c1808cc884f3029c59385cf084907be0ac86250bd6173c306884703de145446087b5100a23920f7c1590c46189431389cd0b9e17ac306884511222e2442387b5016e19dc90b931503de050c53882791515189e32588e48c4b189428a891e8c4b188c2f585cf0c1221144488b890cb62b9a311c0a7164d05660ac8b2c8a032ba4a0f8a1883e727f43138ace82b32c140f980a70a02110457383ed0b9e141c51e86c70c4228dc829839b00ea16b468b80631dce0564835444181fa1102280c0a7075a173c57383ff0a021bec59c45018b9e507c508442586b6285a1d6c3ed254d0d4642387b517ee19a44f641f383e60eb41a88425160d12fe94d833a884b179c2e7860d108e1ed420389cf17ee2b1c1f4842486a30eb40f983510bce173c306884511222e2456885e70b9e183442387b503ce26c45fb8805155629ec1a785bb0c410d462f385cf0c1a21144488b8915ce27342e785e70c1a211c3da81e717ee20143108a3724ee16ec1a88a66875b029c59480a71602029c2f5828d108e1ed459f82f283e7029c25f8b29160e28543128a190b9e183442387b5187a18ec3118669075a14040f94625942a173c30688470f6a273c5fb9277158d12fe05385cf097e2c041ad89fe87630ec427d44bf897e029c50a85070b9e1824422889117120d6c4fb92770c4912fe05385cf097e2844a0f8ae2897f173c0538a150c1a211c3da927705e511062068f71041a16b422044878a0e1bec1d9445f81fa4a7451b444181f208ec0cd8ba7111a04a401781fc810b021409643b18abe1ff21c5c64510090d6e2008c3c834f335c1ec858a833f1c5c20581e507e20e2412b82f91bb611040d3880f0c6e067c67392652576005419782ad06350b661fc82d884db428440041bf87c217442f683f90c1a21741368cb6823b0fe41ef82d880df01bc1b981c4814f2c6c08e80a70c0618840b3411d92da181c053811d037e081e3b388310ba906fe30380a70c061884292811d123e0ec43018621123e00a454880b90ece104407389cd100a1ee43d28c8514ae06941d2857715ce378c1b68ac4833b0dc49b0417d86da117a08ec96d023a029c69886c722d603b42f4864305190476283835b02fa029c2e781bf023a19641ef892105da330c574411d8b9e4934076865912420bb405c819d023906fe1ad817d0b9e17ac3078851101206fc10383df067a086c1b888fa86b705f40b3838a834b06945b2416582ca0b4c1ad438b82fa029c303838b123e2c141d8c3ed19fe14949968d7d00de295a1c5c17d123e081c4e693150bd62cb2103c17d00522a420f0cfcf1bd106fe99080a680ff0e2c03f417d96be029a05dc0bb128d029e053896c8177201449640a7942e029c3b383c9014e181c2ea817d014e1d9c0f0802925260fb405d417f8ece49d205dc76724ea10142bb80e701460e940bf80bb1b922a541758a5a82ff17b42e7817f017237241758a35130a40448208f4a82ff26445348a71037e2892053ca17014e173c2f6817d0a2a183c42288291a621b1c0788482814f285c0f0816703c205fc01489210b9e17b4053860e82ff17b42e7860f108a3db49af817d83c2247a08dc24d0541029e28a85ed10961e944238825108a20a47b685cf1526129c66080f12712121c05c83b1040e046c33584bf014e05fc0be806d0d9221b43be41e38816413a0f0c1e30ece0f240f181e105a919b61f980d31f261aec1f982a701a60cfa320c2a7168918064e989e50b7e18020f1c1e3142d180629189dc8aa303dc07d801483c717b414681e30bda19020f1c5ed051a15441fc85ed03c621144288f6d1012184c1058b6d02f6))) (q (q (ReplayFast.packedGroup 6 0x4da21c2c23100290d462f792fc86030774948852d087d0bce205824d0726323c9d042d7924a0dd449342cf859e0dbc7ed42cf92720dd44a542bfa59a0b2a146c103285507ce0f9845884f30fc46448157174e0802134c5d727d9092622e8337279907ce5fc81f2847724a44ac814f129907ce33f90a905c107863b583c882fb05f430541c386f206720d0c36d033b07845fb40518c920142063c5eb07fe1bec06385a51671039e2e8835a80fb01f458d40c797120614180407d814e173c03e8767018e0b3c073819d165e1bdc59391450bce2b9c1b881850a0e182c422884710921fb441988250f62202c7c2856d03862b1459085a90a56050c1f881a081cf01f406382cf0ece067431180e70ece45142f38b2f0dee173c4e68ae7030a09241f0837128722c8437883f7108a211c42488510fda1ed43d88809069232c440281c5083609a40a18a910f1a295a073cb2f0dee173c8a289cd158a2b9c1fb80e6833b031c0538b270b9e285c283858482fb494c42240c7960a031c03e817d0ece4ee20bec07d018e141c0538b270bce27340be87670f4608ea0bec07d018e1d9c99440c780fa031c0be81f313fe029c58181830ece173c0ce8ad107fa154c5d941f3881201f43b38fbc833b1c447fb819d000105f60638b05014e01f40f9850702f90676363819c82fb0b0c2e785e702fa182a11dc5cf0c16211c3da882d0ce507ce2048a1103e612dc28385ed0b9e50820f9ca110ece4a0c2bb81f320820bca0f9c5ed20222b8a0f0c1491a0d031e03e86070baa30dc03e80a7164e285450b81830b9e031c283860b1766211c20087b50cc6273a063ca170306181c2ea87670b9e0fac2838bb307ea4a942bb8bb30802031a0d0c6f1034106760ef85e70b9e129c283860b176621141da8829076103e60c2818313dd03d607c823b01ea2e5410e8fc3077e03345d3929f2579047e12a9070821f053457040e7830a043a063c60b17660d441fe89aa80fb09e4053807d01ce031c0f08b270c0a188408f8a9115ce067448f411f82ce181c292871119661b1c2e78d99108e209442288290bce2a4448f84a709f60eb417680b908a6115452b811f10822c4403584311679078605380e70b9e2c9c6cc88451eda501c50b40d98d8e0432063c0a700fa078414683f303ca173c59385e70c1a211441482a700ee031c1a080ed03e5031e1f981e500ee0a9c30284150e220eec17f8cb3018e0cfc65740c781b2031c94f8138851b0784073807d014e09e414680e700fa1d3c303852502ce3b1c39d87370e5e1c9474b8ebd1d8600041bd83710da2199437f883d10be1eba146c3f303ca173c14685e70c1a21147b6940700ee19b432086cb259e0afc07d80f7003627ac26789f8851b17a414688451eda19b436582d7057f1d242078711057e03ec3b285ad0709101e4f082e913b10b5e16b8a12870b0a9c1f980d30c8203dc101803b0972005213cc5e904f10e0e1c292ca83c327340f080a7164e2d0c42387b5100a2a421a0c41509020eba0f0c0e700fa1d242e780a7164e179c306884510a23db4404940703c20fbc1538a17194227341f0913915cd07862e785e70c1a05f642387b50881039e582807d068205f41c1876d03da041407385150c0e14940f0438380fa05f408283410b9e171c28a85e70c16211441488890d8e04142e385e720024e221a0c17d0682188c4ff85cf0a2a179c30588451eda4dea1a0c10500fa1454303876d199107ce24186c7111105f60be807d014e0e0c0f983411606101c1f885cf1606179c30688451052181420a890922d647c4253850701da03d427f8fab0d8e07ec65980eb019a347c27a44078b9e101a1a0c1f3070605f403e80a70a020fc41a082f9071220443888715173e018c83885bf256514062e78b03080f179c343860c83e707cc1c1c383160a0b4403e438382fa173c05383830a02101a117c22f195d140603e8605082a029c85b91f10eda496c834936f06ae345c11b81370e3e420c562438382fa173c0538383080f2c042f3860d108e1ed42a789b0870705f4053807d164e179c2e78407187a18344228f6d180603b41da941f03be20a425385070ffa2b9c3b68711071e3fdc49b91330d8e2e7c83e823709f6157c7998eef195638d20bec38302fa07cc03e87490b9e029c28088f7283e231c0f384150c0a42dc8f8833a8a0301f40538341097f42dc20a81e70e920a9c07e84be8683173c2ba41f3858601f20bec38300fa173c053858b06820fcc0f985e70c1a21243d8850111ee23ac0c2941f02fa231c48284150c0a30ca280c5cf0a0215d20f9c341123a07cc280c0d307e642dc89d8d170ca907ce2e7850703e50d062e783410bce183442387b50a01162e162807c88832b1429d89cc880f173c2f3860d108e1ed4220438380fa0e0c3a4858a870701f42e78383080e17842f3860d108a3db448382bf01da03f46018a008bc3029c581440787e64e9a1a0c5cf0c8e0d021c1c5cf080e179c30688470f6a14041c1807c880f01f405384068a032aac29d89b0888319bc4bb44078bea173c42387b506820e0e1f593a6868326bc5fb8aa883df0ab40f1407d80fa2cb20d0c5e104060d042ad415987be0f74535407d82b2173c05383830a2a2c9c11386fb15ce029c0ac81ef0706101c220807d10a220241d68b270b9e145419e82f907e2) (ReplayFast.packedGroup 6 0x7c3038281056a1dcc1448c66856b1654084428985f6154a140c6f1088e05b494a85950a4e455213fc44702da4a5499b427587363d9a139c595064d098668580e10d9d066e377819a817701f422b80ba84a317a42bf401f803e088e03e896c8363104416e8b31075e0a2442683328337199c65780ea82cb22ac4a3931712590386128869d0545032e153864e81331bac67e40539466291c063893c803f007c302862104c2007c59784111a6a03ac65787291062451430287491d2245ac85b858104263b3c16d8d17005e0cec04c8b970ce5007e13081e70c0e007c66b82f903620e2412b92c1019605942308ebb00a603f451b8621033616b42dc80d10caa4a7c20d85a080a70e2474f83390212118c070825d049a16fc3518e830e3e3b3c02991531dad038607082731d2103862f48a4d13062f9453e88470f6a0a02065c2f90822079c1f8834b00cb203c673401f84c21e8c00f8367073e019451b802b0cc22d7c68b90151c1e032c03acb5f0c4228dc74880e11d9e1e6403a40e1850609dc6c18e7500f249845d785190509032e5268983029624ec2f9894080cb007c1cf8261021201940708e9107e2178c9968c891b060c8c73a827514ad0196231839f18ea10440f382b1054e3e047f38029063e0c5c18c8e751c1e3b5c11187c90fa2214c7ef8ad71d5a110c71c823f01964ef403282b50e823aec5e98e8281c3098400f839f08223a4407086730e7a0404748841103ce3b3c27e827705a60c7c73a401f84c209fc303801f01fa2d7c21385a0803f097425a810908c61a8c767891f0a1e3b1c248849f090a3ab46c1801f1d7504263038527064e3b1a070cf71041a37dc3018ccd1a2e03846eb8109123d10be398833285033b6c49f427f84c231d4332827f01fa00ac217427f84c231d43328e911d3e0a041f8932d1b0609fc52b46658822079c15383ef1f023f9c32780ff020238e400d93a28c9f104494e820c85033a4474f867304e70a04139827f1d9e39d45d58d82885f10447b8820d0c064a741e08668855f0bb4511407581fa104403a82dd0cea0aba13ec27d085e362213ecf1704fa366a29fc0d10ca9127617082dd0cea45f224bc3cf07820fa21fac3cf07824d121f4c64f1a790b7e33a8fa325121b3c24e84970c210986303826105f20e24960883f02ca1dcc302916b0e2a0b6c1fa416587120be420881e707d2203c67387c7268a0cbc80a800302ca0832130c6890e921814449916b216e1604109833b04c20e7c39c866509fa19ca130c68910ca1a2430285810cce0984333916b01fe18141098581216e1044017853f0456319c7b98d1f06660cc414483c105be1d6c1818cae8a7f45ac15182db111109863a48893216e1814109833b22d61044332867304c21b948e486cb0a7e1a1c04c453f8e4614fc8d884ed1bb6345a19dc41103ce00a419d46918a1e2352333c6ef0dd61c7433346898e76181c98687728d0f1b6c8a5468587561a1426bc1b909ad1a167228e431c7e359c05f8df8805f0e7c8718c95005e4052115c22b229519de93f8019079e4d12339c98311ae4c5c5124019803249fa337c3e70ba207c2335c1671991198e884866305c115fe03e845712d602ee30780bb108d14a6294857e86830f3c17c834085fb0f3c17e8caf05bd19a668b934b09030f3c2404667995e32ca332c2db218233e2331c2dd1f3a3e6c33f917c8cc303f420881e7054e0fbc5b980d719ea1dba32cc2a707de4e0232ac2ad2291192e317862b0e3519269ed83328abf157c4e8463f87d24e9a00fc63f26da007c8fb46478d460a9205dc7b5017509ee65b818b15cd0826104901102f609ec57346438ba225e2097c133025e015404f44fba01a13ec33046418ba217344ba463b8b9a2c82313c0d7059518962858a068c47062c5d944418b3e2c320e6c36f0399064617c83f102be4bac0c884408c03143c2f6860b21422112059c7ff0c19001e1f39229016607c401080068beb158c5b844f389e60d422f7c567000117965c486fb112e1e1c27340b79f5e4c7a05ac0b7016a298a2f0c50f11e1175e28788be8b5308b49ec4261a30e098466286da817702ec4af45a58bca338a10fc21f120d15a68d8872289cf17440ee852d0766139c2b4425f814e178c773825f0401162e2c680a68aeb066c745455f95ce2e244e34487937a2b9c4e384871381128e25186368aa7056c27b454f8df62e2441b8c1c8a5717443b483fb183d0aae1f783a103ce103417c881f206e0aac6474501a3264fa497544fb8ba2341227ac5cd176913762ca8b208973143c5a7413d976a23fa045c24d08160e4c388871922664bec0869383195e03dc07d813d0d42005404582a2896f1d9c8a285d487471cdc1d14141877e0502241c1372095114e3158f9b1a0511060ec8093265510fe5ce84de884f14649ea441b8a32110c26e440f8b4a15aa095c0ed1661025604a8519025505160b18bd10759001e0a2800688070f3c17e8c5e81a70a9c0698b6e83f70a9c20140d387e6109c06981fb02c6054c2a8440982ba07f2201ca370be2104407e818f0326117c966816287eb103c9d543bb94a63a3214dc2f9266108be1ca87112782024c899824d26b60a6c201810d01ee08bc00a43b18b3e147a0b1c093025105560aa816300290bfe3888413054e348c1af8caf077e0bfc33343ad8722)) (q (ReplayFast.packedGroup 6 0x3a7c76b83330da21fcc5d78e831d5a3ed4a1d84691d75037603a80dd01be01d41d080dd01f645ac28080f681f71bac0cd40f781ba01d41d0886511120b6c8c382a30ce5037e0e790b681bb01d404186070b3e1dcc08440c5879e0f0427b40b795c22e24592408585161272041c411073201d64b6801f80ea020c3b3808500fa02dc00f8cd70b7a49b416a40b780ee0b5200fc07500fa007c01481ad01061d9c03a8085003e171c16a8a17082634d40c18c1708261d247f382a7018a037455786cd016e3452042c0830ece4a8403a408380ea01f4042807700521d241f7801f01060be41a78c7310221c5408f84f6810701d403e808500ee3d8406f40778e92104c7f383ef01ae020ca09807681bf007c03a8029035a171c90380850e92104c7f3807d07de0a9c06280b101ba2abc36680df0306305c7248cf51a2a1cbc39d853914fd037e3218d99108e1ed433e8a00818b104c1f782a728263e24166833f058e01dc67a853919b2100c17e8231063a0c6c7e6925504b233c4342408387de0a9c06b80a70cb20b3419f8083002902de29c8d2c810b01d490386070ee641343038075240e1dcc00f80c5010a15740c181ad1c91021606280750b8e02dc0428c9d01ee160c1784085816e01d403e83ef054e035c16686b7058e0cfc7c480a7018a181c90387730202178c68880df010a47ec07d4101a7ae03de0df941f135102de03a80c5240e02dc64e80f6816f01d40629207016d03ee7d585a101f6376c13784a30e7e096424440f7885a1592073c1df0c1a21147b68401257e2ce460385f526790216053919101aa3eac07d8084819717344b240bb8382071a03ac223003e02ec03a8767142e032c16a8c9d23220f240a1896d160a2c9c59083f9181e060c0bc837b06e21bdc52b85bf15cd032e03a80bb0ece0fc4971407592da032c05d80e72322055c64e80c51fc60fc40f2807501ee18f203ac01f0c0e102c17c8389101e339c03a832f055a005412a92d70e2a269c0bd8bc90ee61bdc6478729023242241168a5a81ef17b42e68afd1516047457040e792da031405d80cb164e4b6c48f80e70c7605ac2ca8ae71622329c3de851681cf0d6ca0f8b2d0c7e2b9a065c0bb018a160c0cf863b0c7902ee00f80bb0ece285c94c82d5079225b44e68a91160a2c9c2e894070b0a1efc28587b516222d0426e40bb92da02ec06289cd037e2c12062c01f142d02ee4b6801f058602ec50b8b27139a039c59640bb85862cb400f8a17080217b44e68a9104121efc3da8b410b062c8205bcae715f60ff40c08c40810b146404240a7855a03dc25780c5015d020e07d840280f31d1404f40538c221b3a022d035227d007e00f8222805f02dc5a6401f805e177c00f87670de21044303857705aa12dc0758d35195e014c222916b1c7214d49ef402f805e011400f407585f2078c001832e808b2cfc44982d4805f088c0228101107e011403a801f0ece040420882d5216e03ac36586cd165e34d416d86370e5200bc27e8a56808b007c0228075803e1d9c3d14045a2d60b5200fc01f008a020c053841103ce0fbc1538cf500ea03f425f8b7305ba1dbc34080cf018632f4153841105ba1bc403c8beb049e347a03cc1e719ae104415382dd0d021bc493f929d1f92004409c8f650b6e16b418d859527c101d605381e719ae0fbc15386f1082201d407f810100f20c7c16380bb02d2504205dd06102da345c01c82110b6e20ea03cc10101fe01e40b493e680f30fbc15393f1270201e203ac1e719ae01d41cf80ca80eb029c0f38cd70de201d2041c0450cc2007c01484110de2079c66b8053051201e61f782a70822079c03a80ff020238e49e78e8b000644c203ac2a708220834327848117d5014e2ef844702da14c42ad8d1723c50116022801f193a0942022c0bb1126020c39e801f0176020c1c485830b2a0e7c0228079146d011600f80bb01060e24208858301fa16543038b3f0ee61bc40ad839f03ce01d4281804504fa142c02940458bbe0c541918045175e10d42ad4075803e02ec04183890822160c07e86630b2a181c59f8773073e06c403a8f511b7e3c547ad846f0506014a03ac4cd022201d402941b1817603f4094415b8bbe111c0b68d172616156a029c0531481020e00f80bb0b0603f437884110c0e08d41408083075e0d04666821502b603ac69a8caf0b52438c95b925882b718143a484110de203f411a85830bbe079c13080150aa614d40ad83c1274a16542ad90e3099206c40964261a56e342c2d48caf0eb61ba210ad29d0782125c8b1867722be018c8c38a568107104437880fd046a0a042c185df167e1dcc13a8083079e0bec24082dd042a093c2dc801501a202ba041c4110de203f411a82810b06020c0ad859506660cc41e082dd05c63ff415a408381fa020c95b827e810710440f3880f06620cbc18d82ad002a020c130428181fa0be42ba92c104ff14fc00a427584ea2da41e783c1050109d616f82b4846b177c223816d046a0fd413f855b0a66317a05dc275014e01f42948b270bce02ec64e801e856b45dc39f42819a7a0fa43258d1a84eb007c13a828105131cec15a4281803e181c14082890aea319c169c77305690a26303801f0502177c3788289077e0f0416982b50ee6319c8648be30a6a056c25690e3273618da169c64f1c7214d40ad86488513) (q (ReplayFast.packedGroup 6 0x2e459d40f3807600640798247161103ce2f49365011e036e2e6803f02b22a544918aeb05da4f8a047cf79032a10a201dc0190c4228dc07e85ad0b72064c0c78ba701e6102400a401981b6023c01d82bb14ee00640478919262e270206dc08f007600647dd891913822a242e88c1f07ee2b7a047c58d007610543028019011e046459385e71862211442388330f6a4d5c06d81548233023c4d885cd00761054302801904222c9c0bd8138811f023c59385e71862211c3da811926ae4c640adc03f14cd04665938c3110a2202408c84cf00763eec4d44119964e30c44288809011e00ec01f89890eaa0fdc7dd899481b708440bd80da811f006448e8c31108e1ed401f88c126ae23c201dc08f0076046498b8a88823300ec00c8918811f270401dc0190b9a00ec08c808f26ae1ed44238c31164e2e6409ecbb5120d023e09e85eb082205ac0aa815b032a023c37b8b270bd630c47d884e682d700fc5cc88eb262e297a0adc03f02b605ac98b8a6482d717ac01f93190bca29720adc15b1239055601f88eb2632297a09ec03f02aa1ed442385cd027a2e645da890a827b00fc0aa87b5108e30c459341198076173400c813d032a05ac2f5819126ae053c3d987b50faa224442383750dce183c37b81190d2106461fd85eb0b9a00fc0b4852b0a1e089c9fc86f705de046450d416b8b9a00fc0aa816b0f6a200c4238bb518622c9c4738b8f034a236209ec5cd027a06445b3935683230fec2e6803f02d2307c533413d8b9a00fc0aa87b51006211c0b584cf027905ae01f88f5262e29aa0aad35711ea2df4535411987224bea07fcc9f099d00ee3418b270b9a1a0c2f4860d108a22442af803b136617342f484110c1a06542968845106622444e8808f0dee1d4c9e184e90765023e1c68b348077263c01f801902320f740ca85e90c1a21444048b8f00760fec5d1821b0eaa1bdc1b392fb116100ee5c7931d01fe06544c3935b011e0e4411f81d9007616ba08cc989116a268c0aa833c8033224c00c40d197123d8c267401981a200fc3418019146e03f42f885e902f605ac2e88119032204c409485030162183c7d7843a83232a6c55f8abd156e0ffc37d8507166d05b657f8111159905ae4ce89c5134a26fc17b86fb20ce0d341b4836b048226b44c083a3251d03462e6801901fa17a40b580d1023206440cd819e81a305ac51b818f03261a0c2f485f101fa00642e6803f01a205b40e081b3038e19149ab41c7807e0e2c53241c18b9a06cc58c8ab915b2053c68041b38b9a30c442387b527de04a20b5ca37031e064c34185f101fa0064068816a8363141c2538609108a20a441984ff214e30720cfc03f17322b0a0c8c5e90322006407e819b826204a428180b10c123ebc0fa41918a5a17a401f8019146e03f42f8817b0262140c304884702f2153c99284a7153105e601f8ac882db05b458385eb007e05e43418af114f24a44283931282f31a0c554416d960e00fc0b687430bce28dc2f8817b0a9e2b2c1808a6c82db179c2f885e5152d05ae24389ce82d300fc478415b8bce23d42f288e88273175c2f3813882ab143c45a41398c12211441980db81b6307208cc019146e03f40c9818f01a30344094411197122c02084c84511222e2457340e18b964f5a066d27105d2260a041ccd1123d00fe03a8599010600fc50b40c5a7ca076204cc099151900fe03a811100ca042401f8b270c7602761fc827a81330224549406582be0fc40f282f90816019462440899ed62b9a01fc075010604441d0815f07e2079404c92e725d63dfc409858d0322030406685b3013a104c01f931105f6347c04081d9011228e201fc3a1012600fc39b80c50546093c9e7409d8132044403a92eb019a03041d081910b1a057c40992e70c0e020c1f88773007e4c4417d8d1f010207640448a56807f0e8474f8e0f036a0c1c12e809321c6167c1c081d91b06038422894050ff23ab475d8795007d026603a81110b9602742c68b270232104c3a483a102be0fc40f282f904ae31249328098813b01d40888083074204245938139013a05544228f6d19322c1c8408ae682730e5c09c815598622bea09cc8451eda3264583828f15cd02761d0815f287a464c9a093f3053648f4016859f013904662f6860d108a3db408c40c98192080a08fc3f907be17b4306885d023e2e0c422411f87be17b4306854115cd012e2e68a8a800f1d0c1fc83e70ba217b40ef860d26124afc65b8845108e150402587b509e6001a088ca910222020c50b411d8bd60fec27d4111939a4f5c59085ed0c1a211c3da807525ce48a41f3884507420444582907f05662cb4840829515cd04462f6860d108a3db403a858d0222184c0bd8b271022046664c8ae6822301d497385ed0c1a21144198f6d03be2c0c2968c9915a620440bd856b196e4f741da84f1230104262c680748203143c12240f7831616d206fc2f9244a02fc0aa408983660224031856881bb3c8c2b38f2c817f07ac0f74089a10a461c03181b304b600348db408381ba020c03a8a370326063c07e816301a20d1430383b0810701d406e8019074228dc2f8889301fa020c0da86070b3e072ca3287731b063aec044873101ee26d476740899c1e3a7c76b80df017e00043948ece803328dc0c9818f0be203f420880890126006207bc329063a48d409440df9c1e) (ReplayFast.packedGroup 6 0x140c08893070101044e590814f1589020620982a707f217b4309820b02f603b404092ce8167142c58840218bda03dc2e880b300410296220800708260a9c2f680f70ba2181c9e5860f01da21144238851259e3db43da88090c264fb4815817b01620d9c2cf851f010304b4049808105fe456a002c109022602cc07b84b50bda174430683f907c217b42e88845108e21447b687b51012184c10593ed1eba001420f4021a79623b43078845108e3db43da861327da3d74002c0a50042405c002879a8227167c303851f161a06a2088c3f901ee0f842f685d106ce4f149818ef68213001c0fd8a1681ef2734069800681bf0e1c06f40858ca60212072c3ed04bd033631782f2818b033c32c40b38562001a00fc1b5003d01f60da807c81330b6c290405189221322013c02700a1025e2c18b2680f7039473640078b32001a00cc2eb1cc9001e0038c3b012e036c2f693d702aa2732003c0071609005e2e79434800f16342cf8017151e005c03d800702b62a0c01f8a550bda00642e783f903be144465b885d02f60d9c04c8a710e2200041b085670ac62e8462a8854813317b42e7860f108a02648408a92800f005c0038a8680f7005c03d409d8bd602ca00bc58d0b32025c00b80cd164e00fc56285cf07be41fc17680c507be41fc174809d045e295a066c097000e2c5c0038b1507f217b41ef930920fe32dc42e80ed05d205ec0c5836714964da456d40178b32005c0038b15023e2cb200bc0171422001c00b8495142a286430683fb07be2114428889110121d5c3738b890436107c36386f713ee0d9c09c4007960a16640668017000e012c07b88451eda42444f1404b809650d207bc4f513bd001e066800711c5033604b8243000e247a062c3f90bda0f7c29b907f10ba32dc98482e906ce0da40bd80ed11ae4da447e40b387f6217204bc017142d00ee1de937c800f001c409815326ca03540538551002a02040944007960a00ec06285d1000e03b4984403b807601ee00b89e0807700ec0628017022100ee0628007007603b42e893088077031400b89e100f600fc00b89e90ba2025c40188070f6a1ffc9ab85e90076183a04bc03f002e27a400b84cf171e27dc11789d88077142c01d8a0e80f7005c2f4803f13d2174403d80b3100d01ee5c784cf0bd228644fb89d900f6025c31240c5800e03b401f80c5021217b41fc820b1eda20044cf83dd083e263c17688be818b04242f6800701da0fe410587c511323db4400803f133e0f74267933f06ea0314066822f15cd033657389cf25da1b1c089407b8ba20774307884710a21ed44048f5d00f64fb2003c007019a03dc4d880cd800e033408c847f123d046600b89e102234c5c46540cd819a042207bca7b262e241a066c98f048622fa003c599000d00ee2cb8a0680330da407b40078032001c4dd8017007e27fc2f6860d108e1ed401d80cd14ee4d5c52f40cd900a19bc577814f154900ee4d88019800e26ec08885ed0c1a211c3da8019028e033200cc9bb0c1a211c3da803f007600645334111800e26ec00b8111028a0462088c017023a0462003c0070686005c4ff85ed0c1a211c3da814101e604420a0c9b1000f036c00385ed028217440aac60d108e1ed40a3d3571641001e00380db002e19040a2c1090aae211c42887b510124d5c26789f513be2e3c11789d68213005c4bb40db807e2b1205ccf6d1122076a003c007002e036c05c83431e7e183442387b5021102e6281811d0bda05042e8860d108e1ed405c4141938603361fc85ed07ba183465b885d10a205ec1b483751012033208ec0170c8225dc50c83fb17464afc08e85f30dee1b1c1b3836913ee04e6086840681b700fc00385031556005c01d85d1023217b430688470f6a28ec9f640b9947610ea003c007017103361fc80c5075a2b9a062c0cd12f502e630381a8800f16342f493d70c12211c3da88451eda146400381090a3217a49eb8609108e21147b686070ee6001c3da80db072a3a7c1ba8145149a4d5c4c140078c0e1dcc01f830f002e2b0400380b9072a0314088c03f155503163da93d7002e04440f8814302320fe406291510f75046601f89ea82234f5c01f89791312047c4d140b9807e02e45604109936203ce9ab8afa81b700fc06d85a3108a211c42888910f6a2024560818d01e6044456740db802e036c2d18845108e214444887b5101203cc0b69357136103ce2678ae681b7168c4228f6d017300fc4f48c99153d001e00b81b5007e279c5588ab5154626640038a60811f1114657407b87c61d0c1fd807b0612086a01dc03f133d00664028aba802f166459080190076065c4498b270bce50740ae80170b9a181c06d90b702f645ac0f6852502ce18244228833183a1bdc65982db123e42dc0bd85cd0bce18244228833183a1bdc65986c717ba20a48b580ed007e06c427f8af50956382473e8e89158a051c177914680772c8407980b9007600643418b270bd61734047816702121822047cf79032a0e5404785ad02ba4b7c0fe40f38032036e9b280db031e0d1c80340db882208fc1088153008e16dc0a040b98d06036c079803b00322c9c2f385cd0926182442288470fc205e45848923152a2c741f68f9707c602e42538a5b05d6086415e83b707720d4206dc0db0d062c9a06dc0f30076179c24980db12462a5458e931d05da))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c05f80df05f245fc9128384802f2b1407080ef019600bc29d87b51006133c0df8d0d002e2c9c50b8a4315cd005e065801706ee020485b817b01de17440ce401780ca032c00b802f085a03ac29d87b5108e04f2065c96d005e019400280cb01c203bc2e88fbb005e247c07f8ae681df005c4e640eb80ca005c4d840cb8102020e01780a48103005c0708a17005e247c036c47f1399012e01786070cd5005e0368583164e00bc070806d002e020402581d313aa285a036c01711260384025837707ba18ec50b85ed005e0fe442e404b805e029400bc04b01c2247c00b8377005e2a4417682210841005e00b80eb12d9012e00b80eb1ec2088a00bc04b002e00bc0038a1701c200bc4b689d5012d005e7b080e1142e247c01780171635012e036802901c2247c50b802f009609b4041406d964e03840778a17005e001c2f383dd13aa0fe403680cb201903be7b080e1162a00bc50b9435123d03ae017843d000d03860328b0481b700bc7b08006811f1ed4617408b827605d2036c8ab05da251a032c2c5005e036c0368065005e020417292db00df00bc4e68d0d164d01b6172802f00ca00844b4876d005e019404092db0042022c4964065858a01b403281ed011e00bc01f806511e101b603282e5164e01b4017803f0bc201bc2d188451eda4dec4f4408f805e00fc4cf931714cd01be017816880db00bc003803f12a50196032806f0c0a023c3b682e5228a4dbc0758b270dee1b1c2878ae7005e168c42288330bce0db40c2930100d9023e3b692a100de0aec0f6808e80cb01bc032806f01c20fac61a40e1805e001c455406f85a201bc0da802f0eda0b9493a8b27035a3434724818312ed01be16882c500de023e017816480df00bc162800680cb00bc17281ed164e343445f4047805e4b6c040402f823a0b54017806500de1d9c5628a1707e22cbc07580fb082201d43838caf008e0e8495d8c66805f0194037808f123e2b1450b89cd00ea03ec1d085e90a1e00bc54880b39fca5072032c11d05aa019428780ee80cb03bc032811d1636173c0954065811e050448f807500ca0fe405983f11ec2178c0af8a9104060bb407b40b3811e047448f89cd0ba204aa032c14100ea1d9c08983c90b32019459380e10165044e0478141023a17b44e6842d02262a442e3860b108a3db464c81a715cd044e047891f0ece0f240898b2682832b14037c06f023a0b5209cc14d1381047661b808f123e1d9c4e685d125422a4498f87b5108e12e2089c5e7005d03de058878880df023c089891f0ece181c037822301ee2cbc0758207228a1bdc38687070d8e2c9c573811d02822a44153850880db06142f3806c81ef044c037896d0446023c48f83070ece285c2f683c9164e060c582812b01ee099c2e88143152234444e6406f8ece04e48a2811315ce2cbc0758707195e1ca40a286c70dee023c48f8b050a1e01bc1778a57075208a421c829c816702cc5734145822604e4047876701d61b1c59786f7228a2a4448f8ae702832c14176850f00dd04e60898a17011e247c2cc863b025718045824113986e0b943b38b27022649d408ec9cd12da0474573411385ca2c9c07789cd0ba2143c08981408233015c0d541138bce237a077c08f123d025628a8a0a80df0c147e3836902a20252036c4b90232211442480ef0fda20cc3d883490ada15bc03781c50a5e01b48a340d388b24a8c31984e4812b0f7496c408f812a1d9c0518095011e0e6c562408f812a044c96d89cd01a625b429d87b31eda023c573817f0129023e0478ca716be285a089c58b011f023c59340d3883a025604787670c0e17541e48b26811f1d9c04784050aee2b143b38095011e034c956896d139a285c29d811d030617443d98ae703863db49528a5718060f0409540d3880a41a494980a307820e3c22f40b387fa188a047c2d50166023c03a8ac4811f02cc2098767011e2b9c7fb8711072a1b2c5628715237634d467390490e7e072c964408f9126285c0a285d107fa062c09c8bb28117224c183855d01a60e3c7fb926d0e22022c95289370d9616dc2d683bf02f62e7c83e822302261bb4374808f0ab5044e2ae86070226151c3708cd50e7e13b42d041138ba2258c0e18a4c81a7044c573811d0fd60ff40c58c9912c61f043c3859501a62572089c935023a27da059c0b3028a1d9c4b6853b029204743db87b115ce45140458a1714ae0de49c240b3828a17443b385e702262b9c7fb926d0e220e5436585b70b322c842a393570dc21ed466a873f108e13b4059860a8227224c50b81450ba20c1c64c87bf0f6a50542cc8112828b02544e6411d8ba204720a0c599164104e62cf80b2825b08ec195811f829205344d6411d830a068208cc5e702f904464c889a104322612084d15108b60186030812881ef2c1460d8ac481a7179c2858455081e2eca04ac0f70bce044450b809512da01d40c19407158a1f041bb8787181e0534590859501662c442c28455081d02563b381090ebe15740698a91023a03549b2919310262b140a9855102c6025452b82371622116408c411d8ece04243af86071636141c2cf855d0a3e2c4422c90028233086465641118ece4ecc58241098ece4ecc16a40f78c0e224c3b393b30ba90296010896c8103088c010c007074e001658281090bda03dc2e88007000a029425a80d70042) (ReplayFast.packedGroup 6 0x45c20f4005800e00bc01f8075000a0aac573401f8032005c2e88081000e00bc01f8075054e008406f801f1712225444d87b510124fb426d80b106de3e2446a401f800e01d4017803f0042001415588fa8033001c03a92e71609001650b802f000e01d400280190112037a002c02f000e00fc153807525ce0fbc00286070ee631cc63a81e28033001450c8047005e001c03a802125ce0014491847f1611001e562802f000e00642f580170ba2183442387b50a76020a00bc017139900660178007008e17440708028800f00bc00380190b32007c2f5803b0ba2183442387b50a7617ac01785d10c1a211444888ad12ae4c645c485c7129100ee0038019003e166400b802f125e26a40638096803f001c2cc8043008d006601d801f0032012c2e8802f0bd6183442387b50a760e3c45693191f322522025c01f0032010e002802f12e2248c28787828033001c01d801f008e005c49788c100fa0e3c32d80190086069400f801700de24ba021c991130a398417a4019932223044bc8759130a04447308018803f007c01dc007005e001430382d2800f005c002802f27ae001c02185eb0c1a211442388910f6a00ec0279357016d00ee00b8043000e26a44e0801727ae00bc2f5860d10a22024267884511222e2406f803b0b8e0ffc59c82f710921ec442387e90f6a02fc4608991029a0db41f181870176322c189898500d626e410b83a50c8d00ee00b80cb1251001e00b93d7005e010c2f5860d108e1ed401d853b017e005c9eb802f008617ac30688470f6a00ec9ab83e5000e007c02583fb013a4afc1ba86c7273e293a025c02f002e4f5c02185eb0c1a211c3da80f30077005c4e0803b164e005c9eb804300ca012c01785eb0c1a21243d888470f6a02fc46089b3029a061c4c28759034a25e201dc01727ae010c032804b13821574032801727ae00bc2f5860d10921ec442387b5108a20cc4488f6d0a5a02fc46089b3149205340368187007601fc8708f6880cb005c9eb802f000e01941ee83fb013a4afc1ba86c7273e00ea032c02f000e005c51f89b280870014023804301be021c5914043808e010c2f4804f8b8e037c00b802f0ba2183442387b50a7650549ab819926322512025c3fb07ba005c0178ba3013a4afc37b836706ee036416b4043800a00bc6868042808f005c0324043810e259a01dc0171309007e0178a3f000d005e01d8017003e2b1201dc043002e00bc002807d082e0ddc023804b0c0e1dcc027803b142d013e06a80a701ea287c4098e9f043a4adc0b0404b805e010c04080170a46201c3ff85a304e6011e01d8043002e00bc02380810bd6148c40387ff17ca012c5af8a0e809700bc02180810bd6005c1bb83dd19521b1c0238417003e001403e81b50c0e1dcc025841101fa083450f88131d3e04dc1e0848b05ce06ba025c02f002e02042f580430a46201c3ff8be50076283a023c02f002e02042f580430a46201c3ff8be500ce168a01dc02f0086005c1ee85ed05b22b9c00b807d00760354017804306ee0f7499f8801112217b402792d50dee32a436383f900964f1407692dd0b6a05ec1b2821c807700bc021801706ee0f7499f8801112217b402792d50dee32a4363804b07f24f1407685b502f60b644ea807d164e2b9c96e820506ca011c01d821c809f012c01780170086275404c404b802e010c1bb804b005e0f7499f88070ffe200405c85a2809700bc00b85ed00860ddc1ee933f100e1ffc5f2808e808f22447b685e3180e4cf49768b9101da05ec36386f725ba0d947e1804f0191010e58283ed0086005c017804701662c9c67b92a715cd011e50b8047008600bc1324047960a011c48f40438086012c2878005002e01f40178f611f5a33fc54a80b1026a296a021c005124200140238b08802f25b400b80a501ca036c073802f000e10f406f804327a20fec0178095084a2cda021c043005e001c21e82a707e627ac0f280ea8087039c06f802f01a22b9c073802f000e10f404a93d107f600bc63b80430d8e0bbc9cf89d881d7057c1c3917f0006078a073c0db005e001c21e80ef012a039c07540ef8b9e12540ff89fa81d7037c2f3802f000e10f4002860f108a22441d38a0281cf00bc003843d162627fa072c005014a00bc003843d1431029606d8017064200bc61c802f286a077c06f802f000a040428780f1176a0ed41fe878b108a02942538af716262b72052c8290bce1ff42b0824a802f00bc05288ab005e001c21e88cd0b32037c00b85370e86179c01780e681c315ec29d40df805e001c01085c68197211c42887b5101214ec29189b2817f24bc9ab8964810f00bc04340b39732039204cc583000a2ca2047c0051645021e047935681030014596406d805e25e46868a1280cb00144e7404b800a2c1a014c02f004200144b74017924200160178017007e01d40598749002e00bc01f84131fce01d40408065000a171c2f38ae7009600a40438f61013202fc50b802f00d902fe45f88cb039a235204cc02f043d021e01781670642183a025c8451eda326450b4029802e01d4017803f00ca001401482a707de1d242098fe70c0e0894043839d1f12321c025910520b24d0c35784c705ba1d7404880990b4a3e02025c02f00ca005c03a8005007e0a9c1f78413010e3e249a190590096026416e40b3874203ec059408187de)) (q (ReplayFast.packedGroup 6 0x13e475480fb1d9505e60398d711afe09dc6ba4165854e134416e413f9c7e390c07d8e3c81f33c9c0c38f2081e303c420c819281e305e4078868d01fa35d2078cf010d1e3c4202ac01712da03e400280550b3601c202ac10500aa0c940b28d74810303c404040f9808e247a059c5dd079a0f1460884228127186c002405580aa015c30f91d9213d01562ff820f042201541de91e480df176c88c4013800a004c0e184a10cea00a4093812501ca024c14c829112da1cdc33a80e50d4216442c3928d03a2083c630813f0d9e3e74356849d26d2059c1e3926b01d60cd403783bb164e02cc07c8e00827f0394350803a8027070c25080050026039694491170e5200fa009c1c3000a074428d812518c2024c2c386150c320394009813f2885071628d8004838733ac0a381c19d4e3b2407d8eb2823f047c58d41bf9ab603f46f041b5836a3c220b6c16d1e8906d66cb80fd1e1906ce6bc81011d4106c630d8174835335e40898d7e834f359407f8d60834b069c0d281170226368a0d3cf1b1b4204ac79441a59b3a03d478e41a1822e3a920cfce5b022e39520cec5dd04f1066e002819b0c56166c690844e8337166c22c41998e7a10ba0cbc0fd1cad01f603e800482d7146c40980d502d506560ca80f7020236ba0cacdb9022e3cf20c9cd831d5a03f475d4191822235f20acc1591af9063e1de8ff0831b3ab476380f71d75062e90c8bf5026505d60ba818b1d4a03dc758418b822603fc750418781fa36920bfce951d2603ec74c417d9e523c6c07d8f2282f7406c39f41799e163c4407e8d9a82eb3abc75180fb1d7905b66df80fd1ea105ae2ed861d010e411c7dc803d027905a606d8e8682cf0ef4868416594ae0bbc5824163861638b20b0c0711af9057e39e8d7682bb3a5474b81011aed020604e808114620db4514408192aa02020adcdad01ee36da0a4cf431e9e03f46de40ab815605220accebd02563a8a0a7c14f1af235fc07d8d7a809f00b4018804e82ab055417782eb14f505561578a3882a7359c0a8c5671af5053e0a78ea501fa3ac20a7c11102563a820a4c4c30965051e28e8004828b00242274141a2a22fe4098409981320d7a09ec5910b364b1209ccb9f28060dfa09bc0ff01f63d0209ac479162104b623d8b10825711d4588411f8a262c4208ec5051621045e2398b10822711c4588411188de2c42080c46d162103fe2358b1081fb11a458840fb88ce2c4207bc465162103d623b8b1081b30be406c40a583960292066c635019903ce2be844c8097194402540f186f60ddc1b88a26813b0b3c04e893a81df0ac421f802e81db166c00240eb8b22186430a920080e301c458840e78a1a2c4205ac5db000902c605880b481cb015c8af9101035502b626384b3015a04a204fc00d0022027a057c0af162103864ff81831601010658880411d59037e32b903081b7115458840b3836a02ca057c0af260a36742368f1881b30e24a0640d38712339c199407380e62c42044c4a501122c42068c4331621017e02f80048193164400240b78b0e001205ac8b51f9e266a058c0b511b5003e22c86330c62116c0078011197101b61d584d700d902061b98a9680f337fc6fe84eb1bd501de2c48004808f4a1c002401b80ee104c06287491fce15447e086cb0cda0a9c16e83ef0102006c12780b7000a01e40588063075e26c4120898315ce25dc1b785f7008e1f1406840478fe207844e3818b0ed6011c1a440b180ee2c6c064800500f22c142fb8413054e03143a48fe70aa201dc1f78081003602dc7e08043016209a43d98f6d15ce03468088c9912da162459340c9818a1d242098fe70aa20a9c16e807707de020400d8063075e285a00dcd0f0035030e85b805d22d5028e14882e080f31dc402fd2ad00bd01d671f81b71c0d017e202842b0782028c061859b074a017c03a80790a361cac2c8876108a61122063c591089501e6202842b0782028c1d2859b01861cac2c88761026600e4229844e80eb00cc03c405f81460e94202842b07824a84061805f0bb6146c5ea82850bfa01d40298d0280bf028c1d2840508560f04061805f08a61cac923405fa5421014360896d01460e942cd80c708560f042bb8fbd250e030c11c85870e7a16440f9805f0192456c09080cb98f22a42064c8270111017e0d6805f140a37e2063c4050aee3ef431440c3871e02fe05180bb8ee20012017c02f1bb902e62658303035502de20592b8816704b408f899680ff2b140a4807e815f3c6c79184691b41007e28d801e814f12348a840a58aaa120a04ec2cf12aa253204ccb9f2135022604484ef0b562b5204bcbcf00c9025672181b71c15023e1888ac4811313bc044847308ca36ca044cdab08da3cda043c5b122b1020e2ed8bd5208e16e496340818552030c05784b104e101fe09c8ac480fb16744b640758c561afa037ce310bf23cc2036c3ab1ace06f46fc40539f92014a033c183030a27da032cbef169206dc60b401b87de0f6c9e7801b019e013e1df91c48097126c81740478dee00fa021c2a70d523e4a01dc76b007600fe2099246807711f43b1402f99360adc15c8dd88053194c35e40218bba322200fc5db153900662669218802f1674002400788b219e406940059656020400c83fb000e01d406f802f002e17441f0801f000a2e2437d889511362cdc3da880927da) (ReplayFast.packedGroup 6 0x6c04980610086004c092810503ae02cc05180fb1d0a372c6f7808d1cf601245e38e68811b2ee413587d90fce234a021c0430e7a053a021c0f101f20eec34684bb037d006e0e286c1028e07140d1802f097a3f2401f8413006a0054021801b02ee3e0c5628657011a005c4b6837702fe053c88e812502cd0236854816480c300540a3806080b703247ff402f816e051c01781c5002a0324046404181a21a32017c09100b600bc0a3814f03c207140a38041013203240374099824a024402d8c9680830494048805b192e0104092814701f600bc0c38df28083049417080590122016c020802f002a051c082868f1d2a075c9428dcd1d0e3ac45d68e6a808300bc020809912da07140a38fe1002a02b4019803d02f2077c02380ab01721b0463c40b983c229ec51189e11ab20a7c12685f705b229ba055c0ab007a00340e281471fc2031415f8ac503461c8484140ad838a051c06380408157051c0e28009018d026600a81c5028e030403b808d8892112c317862d001a14f40464041812200bc0a3805b0126010202dc015028e016a048c147038a024425e802f1636026400a8147016e042204cc0150166051c0a781c1024a0264051cdcd09763a8204cc0fb030e37ba04bce0701f63812034c0b31d7603ec756402f805e19ec034812505c101a6017867b0cf207840e2814701221a74064873d00d228e40378436811b076c0e7800b001212cc0468218812318ac0648448806f02dc070402f828e07140ab8035005e00dc034c09301921cf47ff80f101f23a5434680fd02bd00de09280a2805f00d40a38157002a1a94328865309b200bc17081470e5200540238129229a102c17183cf0e7a02dc00b8098805f051c0e28fc5002a0494049873d152203c4017403583c22c1200ac1db039e051c00a80ab0c6200d405b8458806b00540e2920d024e02b410b8123028e053c05b873d05c22c9c7fe80db0229005605b8097002a048c0498035006e032439485730c6618d436e803f0d9e0b8403181ef002e02e201ac017028e049c04b941b002a170c2e0812312da032439e873100da024401a813b02e2022c0fb86dd174e0cbc7fe8068812f00542e185c1042e049c0a3814f0ae2025a01bc5c30b8200da04bc45908b618cc00880c90a79024606480b70b861704075857300d900de2a5910c802b086404886af0432024400a80cf006e311c61f82b715210056064816f04320f0c1ea81eb03ca071407482c903d20054093801712da05c4032809700c607e411e821b87960f440f380b70e524e0c0d641f98e7a0f0c1e8937082df08641e183d503d607940e280e9059207a41ec82170ca608cc32e816f03f2005c04bc1470432085c0938097029d05be060816e842f07140a3913524323f8401c88150c5a076405581db0a92085c10cc5c900070f14001421783ca0f0c1ea933305923bfa107ce41041e38fa10ac0d113e5083e07b8e3c841b3b2475f80ff1d65025e04b896c826f04dc106811301ee3d52106cf3901fe3d1a104c2091c55082e07f8e54840f35b46b481131add04de7ac81371e9906c625e86c10052123a0d1c4bd040e068c05b873706c606c2103c207023e024c06487371b9e0562103c093097a092410387370361082671080fb1c35081e0e191268217453c0858130822b3a8475a8e871cd63a5475986a70229058e186816281cf039c48f4205816a07ac7c74203a04a295a037cafb01a22c6a002c06f000903960728004836306c4002416b82d6001209ec13d000903ae075800484033ee400241ffa2ce0012063c0c7000907f62fd80048107020c0024087810e00120fdcca3000900860108004807700ec002403f807e001200fc01f000907d61be8004815302a400241f38bfa00120c4c189000902f605e800483e3304400241ef988a00120f6d2970009078e935800483c3209c00241dfa13e00120eec6170009076e30a800483b3176400241d38bfe00120e8c61d0009073e30c8004839b177400241af823a2c6a0cec0fb0d1902b635580ac82af19e4854833705c1014e00285db0cea014a060c593000902ce7648dd109763a92012cd5509bd000e0028003004a16742c8817312da01fc5f84003800a009430d800307ae16ec1e9859d0b0e16442cd8335269a02cc5ea91ef08b603045e582c70d822e2c54840c198a22d2c07e8c56816700142ce8591269a166c9db891f12da01c45a54025800a02cc979896d000a4bcc2d9842302ae161c0d7859b040200d459380c1142e06740c18c19000a161c00183cd07a6018c4c681ad004a269a0d7c0050b760f34160821123e206ba060c91f142e01c406090dd169502ce0028591000a166c05940c183063062059c0050b66108c00b848b0b0e116c00285b3040200641e68423006a186c059801720d6122c9db842b029e1d341e683d30b821ca439e911b06be02040e640b3800a16cc1008423006a287c06081270a3a47bc0598587142e16742c88b2712da122c835818308b62d1c61680fd1851022e2e4854d01150136002804d0ece2d4a0aac91f02aa2a445628e650432295a0e6cce116ae03f466e41cb9922001204ece531cae03ec72d408181020272030c67f00b7117402d806083931c2c9d041c38066070a0e3c0f71ad5065629681c8823f047c48f416d832a05b20e1c0390265064e9a690da830f))) (q (q (ReplayFast.packedGroup 6 0x2f8c85b80c306ad001600b80b7005600140e98025007b345c2c740258192005c05b80ed00b200ac01e800503a6009402080f123f202fc7bb83330426026c06082a5010100f60e9804d23f200f42ac877b089e4b14317804723fe1352023c0b5223207c41de93f703c605ca002c02b03a6009407680c90009009607680c90e6e02347ff4005800a00cc0e9840d042247e408d8024800b4b1422580bd01520012020c047005703b400b80c901e607340fa81f31ec2040422792c5008205ac01580d50e4a3e6c4b680ad021a2b9c5488ac506da03ba020c0c901da03cc080844f0c5e41940e681f5009a016407880b7002e2c9c062872503ba03fc008809b0082223c07c404181e203b4064810120ca3ddc00b80b700b201340fa844f0c5e03fc3bf8011039a131402d808b008225b207fc101039a223429e84d4818b032407680f30202419407880b7002e031407f8b26820300e401e81de818b02dc00b8b9f018903ce00b80f3016e2c9c07680f1019247e408087370e4a03e45cf81ad004a437408d40f9800203e42b380e71d5d04060798101007200cc0818107123d040600b80f3016e2c9c07880ed0192419406280ff81f203f64b68183142d031607680c920ca47e405b8017004a031486e82a081f338fc72180ff1c8103ce05f80ed003e03b4064818b03864b147bb91f90c4e013402c80bf002e07744b68a9118f213548e98333158a01fc9d88b0480b3016400b897f01da03248fc80b703ce06b41e183d1065a305c5f78c3f1266312a032cb27182e17bc629406386aa25b202cc1e903ce03b406491f9016e005c02c8b9f023206ac8328b5500c60a8452b4059802e25fc1e583d101da0324a17835f0e5201649b9806512d901668fc805904a62d5452b40f1816e03240cd40cf819e394c0cb8d6c819f033c08081171ca1009e07880f31cba37fc7298e6d1cbe1b442a1802681e701fc07b8dfa81e301fc6fe40e9822603dc72c40d98026072a038c20b0139010e06d80711af501060218040818b2e7c0d683591eee1cfa060c0c501823c8c07a8f24818304440808f288087010c63181b7037a040472640a59ade03fc6b640438082031463181b91ade03fc6b54025816e0092020c0410086388c0808e2a804b005c012405b8072131422793330c5e008a012c0c901c2009405291f900b603a4143872f1eee02d4060405d92da047c5ae405b81b203240709465004a029402e90c700b625b206cc0c901c20094052805d23f207d40f68f6100420552052d1f9014a19c41f880d880b7016c1aa9423008103a61c483328177172404cd10d01e61cfa021c041008603d471040558df62b82012c0b701e203a4043872f01e203a4043809901c2431c06491f9002e345c0d6844b258a015439d80bb004a0294199808102b903c607080c9016a112c00b8d1681d3026407080c9002e345c2e2409981c2032401c9219089e18bc2b9804d016e03a426a81d3013103a60f38099802e06b202ec0e1218e03240998039089e18bc2b99219013204c4026805d266613540ee8815005d02662bc94050c560262070d46502e90186030820881af081c0cf812b01ea394a067c1c71ad1032e0ac80f50341031e08081111cb503166d08d9f01fe368a060cb9f0173074c0e84097812e05f203bc01300ee06d2059c1b301ee045c6bd40ad802604ba04bc09701ee044c79240ab9d2603dc74a40a386620ccc1f78baa8133004c0e1844e812f3c7407f8f1881230a14046c0b503a101de03b80f7022e365203bcd9302023c1a028c003039e076c8f7803d0aaa13342608051043218bc046813b00ee14f2005c1cf03b6112c224800b0c5e18b465a84b30431023601e813b111a474a039c45b08b218ac0a2406f88b6116400893d280d312645fa406180c203fc0898e1880c3388c07b8e1c80b701cc03f8041834e358a014c14902b6045c0808f3a803f00a400980b7028203240c681750e7a007c0d780131d463a2474b841900dd007e00980b7028200a40ba872900021cf40c68087016a05ac0ff801f1f4607cc0208ec11d123a5c3a887768053004c06480290315012633a864d00763f22020c013016e050400b896d019201040d78afb008e2c0407089b10052083c06d814b173e40547034041802602dc0a0811d16360104014818d02ea1cf43464029802602d40f980b7028203240e1813d089e00a40414041802610c407b818d02ea1a3c39e8e94805300bc01681210052004c0438041016a07fc06b81fd0cbe1a641068b2715220adc0b44041802600bc01681210052032490c817480533e6c00b802905c100be00980c9010e00bc328873d02da07fc05f8b1b16420104582402f80260324024802e8087044407f8d62805f004c044802f03fa010c06d8b268087004c0218eae809347e432980888087004c04480c92432035c548804301ea3d4c78782b71dd5010e6ca8db5056e361a01ac0591a3100be0ec80b5243100a602c915c803715cc10c4015812e382a009c013038a051c00a80c917e9005600a8129005e07140a380131fc2006c01482db040500a616d829e8037004c0e2814700b5004e00d8035005e071458d8015028e024c0308043002619d401482cb0195004e017801b028e00540e28b1b006a024c03080430026012403480b3033a028a024c02f028e00540e28b1b006a) (ReplayFast.packedGroup 6 0x77c8fc801707120e4c1a9826301b6018c7034005800603b405b801701420e4c00e400381da02dc00b80c9000a002c00780130022001c0138003095a00940a78193002a008400e90dd0062034c03f896c8043032400b80ed000e003c0098011000a00940a781930041009605b80ed000e005c06480a728ca116c9a68024804f317462780fb0256314c0538b4880070044005800f03b602d407680b70192086401e800300de0086008800501da005c01340078022003c00581e5000e455c01084c30079001e005800f012607940088013000a03b405b80170192000c26181e307e2001c02d814e8043003c0498011000a03b405b801701920084003802782fe0054020896c8007003c0ed800b016a08640088003012602dc064804e80231ca400880b701da003ca0d8013164e005c013802912da00ae021891e80530284086801c804f003c00b80b701da506c59381db0b1e017406d8e3e802302dc076800b001e506c394800303b6004c05a8005002e19d40728049004e3e7436784ad09c6004410c820503ce0f2c0f283c300ca3e340428c870271004600580b5000a03b400780490cea009c36784ad09c63e7405b80130006005c06485c30ae614f40758011235a0092013c0ed01ca1a8401d400f802e25b400787370056002c05a800f0e6e02dc0138017005202e40d640298052093400780290cf603b400287370016450c048402981da001405b800f2836009c01480af0e5202fc01b840b1fe2295c1bd8379155500de05b800f004e1ca400b86a10d3a086c01b8045226500de91f800b016a03240e9840d039215cc9d486368053003c005800501da02dc00b805721ba007405091ad173e103414886a10d3a08040e481d4804f02dc076800f28361ca40028b27004e00dc05580dc804f0014007802901da005c02680a10e52032402c805b052e097405b8b2728361cc402980270372039c71085671c5d014e002800f005203b400b804d0142002c39b86a10076014c1488189051a0b8202dc48b21b50166007802901da005c02680a105220a5c398822b1f224fdca1582dc809b003c39b802b81da02fc00f402981da001405b800f283602bc06781bb0e5200a40a88b26801f03b4002800f002e03844b6804d01ad003e00280ed016e029c0ba400b800a03b405b801712da002c02d802b001e073c02c80a7009b06940dd81a91af9003e00580ed016e4a8c026805b005603b405b800b1742005c4b680c900ce079c0e9800e80cf0d840338ae30302284202ec0fd164d013607680030099016e07694650015016607680b70016404c8a78017019207340e7934d02160172015c0b7005603b4a0d800a8057002c00280ed016e032401580d703b6073c0018c17001d013e075813b25ca05ea015c00b016e029a005c0ed01b200ac002800b041d00de7278e4d01ee392a005c01712da02dc01b805900d6002c59380c90306283c0ca8978801701ac02c804f0e5200ac00b896d000a0324036805b001632340b9406d816e2c9a035c0b7164e005c4b680ed0192060c0c2806b00160854507400b809e03b4002801712da03643948737006e002c057816d005206ec20c856700ee047c6d8400b809e005c02c87370e521cc406c802b017e03b40648071052e01b400f83bf0326047c0518e6d00162b12038c09f03f6498c00083c70ace028c0408e9480db013c39b80bf01da007c02782970d42016406c80ed002e038c08f84a9036201ec548406b802e25b40c1802b00d6074c542406b81da03240358a0e80b3013c39b80d9002e25b407680b7019206245938183141e0164035c0d114190166027873701b2062400b896d016e2c9c0c18a0d000a1ca405b8b2700b6050c39b81890192060c507852d0d1603b42e98545105e208402c806b023a04b202dc05b0ace3c640dc8e1880b73c7c0dc8e1e80b302bc01481bb0ace04d201bc0d9000a02fc07680b7019200dc5788af901a204747514037802e00ac01b80bf12da06140e98a8515a500de00b896d017e00da027c0d9000a012e0768174808f027407480711ca101060dc813e80570364015403d8006073c0ed8093016e032404c82188057005c4b6800501da02dc01e805700824374050801d177a46b40188b9f081a077c02381750e621ca40158291023e0d74736804b009e058c0588dc48097005c4b680c900fd011e0768017014200140648097008e00ac03f40479c2e384c07b8e148083001405f80ed02ea1cdc076801e807b005c4b6800501da00f40998131180202cc5ae403d802e25b4076811f02c2247a015c7290e6206641c1828b031d008e0528d6a801b031c72c80f51cad002e0b18f2a800b016407680b7002e032400280510016008c015800d00960092015c96d17ea01b2006c0050006073c0ed809300b202dc06484c10b9200ac006853d25ca1b5439f402b800a000c02c81db039e13042e480c9002e02dc076800b00460144009844f0c5e14f4008809b004b01b44b640238006073c0ed8b9f089e112c31784c10045002e0028003039e076c049805901da02dc0648025081a0844015800b098202ea015c003039e076c07680c91ffe194426085c90ae618cc06686a4804b00140ed80ed016e005c0648025007a4192012c017000a076c05b803d000a073c04980ed016e005c064844f1eee112c39f84c10c96)) (q (ReplayFast.packedGroup 4 0x1c39e80b7002e032459380a1000a002c1cf8393000200cc0238061158a06140874001816e0002008c00f00fa002405b802d002200060008b268023000c39d80ed00be007a000c00301da005c01a872b0e7a0004003873b0e6a02dc06480a1000a002ca15825d073e0e4c1498ac50d32004481886390c5618b401f86cf002600540a68055164500567198e2909d238b2009c6d1062201e42b381851c22389c2d38e24802304dc1888060801f001c00480030e7a022407680c9001e4864099811f1d5e064475e400f800e000c39d808701da002439e808900fa02dc06480b509c200e4227802f00562c9a004c00700061cec39e80ed016e03240538073010e05640ff8141023d001e07680030e7a005c0039465019202dc053845b00121164315844f001e076c2c7805c801f390c71e812b1acd001e00980030e7a03b400b80070016053c4bf80508017000c0768017019202841cf805a800f000c395800100261cd407680b7002e001c00580a1073e0a4c593800f0ace381c75b808f1cd5003e6fc8e45011e38da005c00700061cac000873d01da02dc00b8b2702a625b403a81110129001e00980030e7a03b405b8017019200140a78007039e076c68b81ad089e112c0f3862f0982006a003c013016e2c9c06480ed00061cf4002814f0032) (q (ReplayFast.packedGroup 2 0x1c001873b0e7a03b4064800501124b1426981d103a6001c07680030e7a02dc00b8b9f00ba003401140058002001c001873d01da032406f8174800301f400380030e7603b40648009001e004400080050016020c034400b80061cf4004800700950016001873d0012003c00380ed006605d2000c00301da) (ReplayFast.packedGroup 1 0x1c001873d01da02dc0648001000a002496280a702b2032c0d4400981da02dc69040058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31920 : (runProg 6 (evenMask 217) (s31920,get4 s31920 0) p31920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h80 h87 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have good : Claims4 f s31920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z721 u80 80),(R (R Z5266 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),Z6196,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z7183,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z172,Z3854,Z172,Z172⟩,⟨Z1007,(R (R Z5469 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1847,Z6360,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4849,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u93 Z1293 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2002 39),Z6552,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z3022 u60 60),(R Z7634 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z518,Z5081,Z518,Z518⟩,⟨(R Z1439 u60 60),Z6038,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2241,(R (R Z6791 u16 16) u80 80),Z2241,Z2241⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z907 u17 17),Z5320,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1631 u16 16),(R Z6246 u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2492 49),Z7257,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z192,Z4736,Z192,Z192⟩,⟨Z1039,Z5597,Z1039,Z1039⟩,⟨Z1863,Z6414,Z1863,Z1863⟩,⟨(R u124 Z2669 124),(R (R Z7444 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z380,(R (R Z4900 u56 56) u120 120),Z380,Z380⟩,⟨Z1345,(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),Z1345,Z1345⟩,⟨(R Z2078 u103 103),Z6592,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z3082 124),Z7696,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z555,(R (R Z5125 u62 62) u126 126),Z555,Z555⟩,⟨(R u124 Z1455 124),Z6070,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2290 108),Z6831,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨Z936,Z5376,Z936,Z936⟩,⟨Z1749,(R (R Z6296 u16 16) u80 80),Z1749,Z1749⟩,⟨(R u49 Z2526 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z275,(R (R Z4766 u62 62) u126 126),Z275,Z275⟩,⟨Z1138,(R (R Z5639 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1951,(R Z6454 u88 88),Z1951,Z1951⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7464 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z455,Z4951,Z455,Z455⟩,⟨Z1376,Z5956,Z1376,Z1376⟩,⟨Z2144,Z6664,Z2144,Z2144⟩,⟨Z3105,Z7745,Z3105,Z3105⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5174 u56 56) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6873,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z991,Z5433,Z991,Z991⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6330 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2575,Z7391,Z2575,Z2575⟩⟩,⟨⟨Z294,Z4804,Z294,Z294⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5691 u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1974,Z6500,Z1974,Z1974⟩,⟨Z2946,(R Z7501 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z498,(R (R Z5027 u62 62) u126 126),Z498,Z498⟩,⟨Z1410,Z5998,Z1410,Z1410⟩,⟨Z2204,Z6755,Z2204,Z2204⟩,Z3260⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5218 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),Z6154,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6983,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z5278,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),Z6204,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2456 u44 44),(R (R Z7194 u16 16) u80 80),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z178,Z3861,Z178,Z178⟩,⟨Z1018,(R (R Z5490 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1851,Z6378,Z1851,Z1851⟩,⟨Z2626,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z356,(R (R Z4857 u62 62) u126 126),Z356,Z356⟩,⟨Z1310,(R (R Z5752 u62 62) u126 126),Z1310,Z1310⟩,⟨(R u39 Z2034 39),Z6560,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z3028 124),(R Z7644 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z525,Z5089,Z525,Z525⟩,⟨(R u124 Z1443 124),Z6046,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2275 108),Z6805,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,Z5341,Z922,Z922⟩,⟨(R Z1655 u80 80),Z6256,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7262,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4744,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z5602,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6426,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2708 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4910,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1351,(R (R Z5859 u56 56) u120 120),Z1351,Z1351⟩,⟨(R Z2082 u120 120),Z6608,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7706,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z559,(R (R Z5136 u62 62) u126 126),Z559,Z559⟩,⟨(R u124 Z1459 124),Z6084,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2306 45),Z6840,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z960 u17 17),(R (R Z5386 u56 56) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1759 u97 97),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2531 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z282,Z4774,Z282,Z282⟩,⟨(R Z1143 u88 88),(R (R Z5652 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1961,(R Z6462 u88 88),Z1961,Z1961⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7474 u16 16) u80 80),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z471,(R (R Z4964 u62 62) u126 126),Z471,Z471⟩,⟨Z1384,(R (R Z5970 u16 16) u80 80),Z1384,Z1384⟩,⟨(R u108 Z2164 108),Z6680,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7758,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z593,(R (R Z5181 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1490 93),(R Z6122 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3488⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,⟨Z995,(R (R Z5441 u62 62) u126 126),Z995,Z995⟩,⟨Z1822,(R (R Z6340 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z298,Z4826,Z298,Z298⟩,⟨Z1212,(R (R Z5704 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u39 Z1983 39),Z6512,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2975 124),Z7517,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z503,(R (R Z5043 u56 56) u120 120),Z503,Z503⟩,⟨Z1414,Z6012,Z1414,Z1414⟩,⟨(R Z2210 u44 44),Z6769,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3274⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5243 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z6164,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7015,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R (R Z5299 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 (R u87 Z1593 87) 93),Z6224,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R (R Z2460 u16 16) u44 44),Z7218,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z183,Z3880,Z183,Z183⟩,⟨Z1025,(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),Z1025,Z1025⟩,⟨(R u108 Z1855 108),Z6392,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z7433 u16 16) u80 80) u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z363,(R (R Z4866 u62 62) u126 126),Z363,Z363⟩,⟨Z1327,(R (R (R (R Z5784 u56 56) u62 62) u120 120) u126 126),Z1327,Z1327⟩,⟨Z2041,Z6570,Z2041,Z2041⟩,⟨(R u124 Z3032 124),(R Z7659 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z541,(R (R Z5100 u62 62) u126 126),Z541,Z541⟩,⟨Z1447,(R Z6054 u88 88),Z1447,Z1447⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6818 u88 88),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z5352,Z926,Z926⟩,⟨Z1712,Z6270,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z7286,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z4752,Z247,Z247⟩,⟨Z1095,Z5610,Z1095,Z1095⟩,⟨(R u109 Z1917 109),Z6436,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7455 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4920,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1356,Z5883,Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z6618,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7726,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z563,(R (R Z5144 u56 56) u120 120),Z563,Z563⟩,⟨(R u29 Z1474 29),Z6092,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6848,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u87 Z969 87),(R (R Z5406 u62 62) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1763 u97 97),(R (R Z6312 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2551 113),Z7353,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z4789,Z286,Z286⟩,⟨(R Z1147 u88 88),(R (R Z5659 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1966,(R Z6476 u88 88),Z1966,Z1966⟩,⟨(R u49 Z2895 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z483,Z4985,Z483,Z483⟩,⟨Z1389,(R Z5982 u88 88),Z1389,Z1389⟩,⟨(R u108 Z2175 108),Z6694,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3216,Z7775,Z3216,Z3216⟩⟩,⟨⟨Z605,(R (R Z5192 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1494 93),Z6132,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3495⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,⟨Z999,(R (R Z5452 u62 62) u126 126),Z999,Z999⟩,⟨Z1830,(R (R Z6344 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u49 Z2590 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4834 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1224 u23 23) u56 56),Z5719,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u39 Z1990 39),Z6528,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2988 124),(R Z7567 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z507,(R (R Z5056 u62 62) u126 126),Z507,Z507⟩,⟨Z1419,Z6020,Z1419,Z1419⟩,⟨(R u108 Z2217 108),(R (R Z6779 u16 16) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z694 u16 16),Z5248,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R (R Z5309 u56 56) u120 120),Z894,Z894⟩,⟨Z1624,(R (R Z6236 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u108 Z2472 108),Z7248,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z188,Z3885,Z188,Z188⟩,⟨Z1035,Z5589,Z1035,Z1035⟩,⟨(R u108 Z1859 108),Z6406,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7438 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z372,(R (R Z4885 u56 56) u120 120),Z372,Z372⟩,⟨Z1337,Z5806,Z1337,Z1337⟩,⟨Z2069,Z6584,Z2069,Z2069⟩,⟨Z3038,Z7688,Z3038,Z3038⟩⟩,⟨⟨Z546,Z5117,Z546,Z546⟩,⟨Z1451,Z6062,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6823 u88 88),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3363⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z931 u81 81),(R (R Z5369 u56 56) u120 120),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1733 u33 33),Z6284,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2522,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z263,Z4757,Z263,Z263⟩,⟨Z1111,Z5619,Z1111,Z1111⟩,⟨Z1937,Z6444,Z1937,Z1937⟩,⟨Z2779,(R (R Z7459 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z4940,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5939,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6628,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3096 124),Z7738,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z568,(R (R Z5155 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1481 29),Z6102,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2319 109),Z6855,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z981 87),(R (R Z5414 u56 56) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6318 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),Z7364,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z4798,Z290,Z290⟩,⟨(R u87 Z1192 87),Z5674,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1970,(R Z6488 u88 88),Z1970,Z1970⟩,⟨(R u113 Z2933 113),(R (R Z7488 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z492,Z5005,Z492,Z492⟩,⟨Z1406,Z5990,Z1406,Z1406⟩,⟨Z2182,(R (R Z6716 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3237,Z7805,Z3237,Z3237⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5204 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),Z6140,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6948,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3501⟩⟩,⟨⟨⟨Z164,Z3848,Z164,Z164⟩,⟨Z1003,Z5458,Z1003,Z1003⟩,⟨(R Z1842 u44 44),Z6352,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2604 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z4839,Z331,Z331⟩,⟨(R u93 Z1281 93),Z5732,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1996 39),Z6538,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3011,Z7582,Z3011,Z3011⟩⟩,⟨⟨Z511,(R (R Z5071 u62 62) u126 126),Z511,Z511⟩,⟨Z1427,Z6030,Z1427,Z1427⟩,⟨(R u108 Z2224 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3319⟩,⟨⟨Z715,(R (R Z5256 u62 62) u126 126),Z715,Z715⟩,⟨(R u29 Z1556 29),Z6184,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z722,Z5267,Z722,Z722⟩,⟨(R u93 Z1580 93),Z6198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z173,Z3855,Z173,Z173⟩,⟨Z1008,(R (R Z5471 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1848,Z6362,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R (R Z7422 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4850,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,Z6554,Z2030,Z2030⟩,⟨(R Z3023 u60 60),(R Z7637 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z519,(R (R Z5084 u56 56) u120 120),Z519,Z519⟩,⟨Z1440,Z6040,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6792 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z908 u17 17),(R (R Z5323 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1632 u16 16),(R Z6248 u88 88),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2495 49),Z7259,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z193,Z4738,Z193,Z193⟩,⟨(R Z1040 u88 88),Z5598,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u108 Z1864 108),Z6416,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u124 Z2674 124),(R (R Z7445 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z383,(R (R Z4903 u62 62) u126 126),Z383,Z383⟩,⟨Z1347,(R (R Z5849 u56 56) u120 120),Z1347,Z1347⟩,⟨(R (R Z2079 u103 103) u120 120),Z6596,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3083 124),Z7697,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z556,Z5126,Z556,Z556⟩,⟨Z1456,Z6072,Z1456,Z1456⟩,⟨(R u45 Z2297 45),Z6833,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z957 u17 17) u23 23),(R (R Z5378 u56 56) u120 120),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1751,(R (R Z6298 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u49 Z2528 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z276,Z4767,Z276,Z276⟩,⟨Z1139,(R (R Z5641 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1954,(R Z6456 u88 88),Z1954,Z1954⟩,⟨(R Z2785 u126 126),(R (R Z7465 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z459,Z4957,Z459,Z459⟩,⟨Z1380,Z5958,Z1380,Z1380⟩,⟨Z2156,Z6668,Z2156,Z2156⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7746,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5176 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),Z6114,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,Z5434,Z992,Z992⟩,⟨Z1818,(R (R Z6332 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z295,(R (R Z4809 u56 56) u120 120),Z295,Z295⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5694 u56 56) u120 120),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1975,Z6502,Z1975,Z1975⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7506 u88 88),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z499,(R (R Z5038 u56 56) u120 120),Z499,Z499⟩,⟨Z1411,Z6000,Z1411,Z1411⟩,⟨Z2205,Z6756,Z2205,Z2205⟩,Z3261⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5220 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),Z6156,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6984,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R (R Z5281 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 (R u87 Z1590 87) 93),Z6210,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7196 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z179,Z3866,Z179,Z179⟩,⟨Z1019,(R (R Z5492 u62 62) u126 126),Z1019,Z1019⟩,⟨(R u108 Z1852 108),Z6384,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2628,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z357,Z4858,Z357,Z357⟩,⟨Z1321,Z5754,Z1321,Z1321⟩,⟨(R u39 Z2035 39),Z6562,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3029 124),(R Z7651 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z531,Z5090,Z531,Z531⟩,⟨Z1444,Z6048,Z1444,Z1444⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6806 u88 88),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z923,Z5342,Z923,Z923⟩,⟨(R (R Z1656 u80 80) u88 88),Z6258,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),Z7266,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4747 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6428,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2713 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4911,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1353,(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),Z1353,Z1353⟩,⟨Z2083,Z6612,Z2083,Z2083⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7709,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z560,Z5137,Z560,Z560⟩,⟨Z1460,Z6086,Z1460,Z1460⟩,⟨(R u45 Z2312 45),Z6842,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z962 u17 17) u23 23),(R (R Z5388 u62 62) u126 126),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨(R Z1760 u97 97),(R (R Z6306 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2532 49),Z7343,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,(R (R Z4780 u56 56) u120 120),Z283,Z283⟩,⟨(R Z1144 u88 88),Z5654,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1962,(R Z6464 u88 88),Z1962,Z1962⟩,⟨(R u87 Z2828 87),(R (R Z7475 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z472,Z4979,Z472,Z472⟩,⟨Z1385,(R (R Z5972 u16 16) u80 80),Z1385,Z1385⟩,⟨(R u108 Z2165 108),Z6688,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7770,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u108 Z595 108),Z5182,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1491 93),(R Z6124 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R (R Z6936 u16 16) u80 80),Z2329,Z2329⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z996,Z5442,Z996,Z996⟩,⟨Z1824,(R (R Z6341 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z299,Z4827,Z299,Z299⟩,⟨Z1213,(R (R Z5707 u62 62) u126 126),Z1213,Z1213⟩,⟨(R u39 Z1984 39),Z6516,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2976 124),Z7533,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z504,(R (R Z5047 u56 56) u120 120),Z504,Z504⟩,⟨Z1415,Z6014,Z1415,Z1415⟩,⟨(R Z2211 u44 44),Z6770,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5245 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z6170,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z7037,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),(R (R Z5301 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z6228,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R (R Z2461 u16 16) u44 44),Z7238,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨Z184,Z3881,Z184,Z184⟩,⟨Z1029,(R (R Z5505 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1856,Z6394,Z1856,Z1856⟩,⟨(R Z2651 u56 56),(R (R Z7434 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z365,(R (R Z4872 u56 56) u120 120),Z365,Z365⟩,⟨Z1328,(R (R Z5785 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2043,Z6572,Z2043,Z2043⟩,⟨(R u124 Z3033 124),(R Z7662 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z543,Z5101,Z543,Z543⟩,⟨(R u124 Z1448 124),(R Z6056 u88 88),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2281 108),(R Z6819 u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5353,Z927,Z927⟩,⟨Z1723,Z6272,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z7287,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z4753,Z255,Z255⟩,⟨Z1098,(R (R Z5613 u56 56) u120 120),Z1098,Z1098⟩,⟨(R (R Z1920 u97 97) u103 103),Z6438,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7456 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4924,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1357,Z5886,Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z6620,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3093 124),Z7732,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z564,(R (R Z5146 u62 62) u126 126),Z564,Z564⟩,⟨(R u29 Z1475 29),Z6094,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z6850,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,(R (R Z5408 u56 56) u120 120),Z970,Z970⟩,⟨Z1765,(R (R Z6314 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z7354,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z4790,Z287,Z287⟩,⟨(R u87 Z1186 87),(R (R Z5661 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1967,(R Z6478 u88 88),Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z486,(R (R Z4987 u56 56) u120 120),Z486,Z486⟩,⟨Z1394,(R Z5984 u88 88),Z1394,Z1394⟩,⟨(R u108 Z2176 108),Z6696,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3232,Z7782,Z3232,Z3232⟩⟩,⟨⟨(R u108 Z606 108),Z5193,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1495 93),Z6134,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3496⟩⟩,⟨⟨⟨Z161,Z3842,Z161,Z161⟩,⟨Z1000,Z5453,Z1000,Z1000⟩,⟨Z1831,(R (R Z6346 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4836 u62 62) u126 126),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5721 u56 56) u120 120),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u39 Z1993 39),Z6532,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2992,(R Z7568 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z508,Z5058,Z508,Z508⟩,⟨Z1421,Z6024,Z1421,Z1421⟩,⟨(R u108 Z2219 108),(R (R Z6780 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R Z695 u16 16),Z5249,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),Z6178,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z904 u17 17),Z5314,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1627 u16 16),Z6238,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u108 Z2478 108),Z7249,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z189,Z3886,Z189,Z189⟩,⟨(R Z1036 u88 88),Z5591,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1860,Z6408,Z1860,Z1860⟩,⟨(R u124 Z2662 124),(R (R Z7439 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4887 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1341,(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),Z1341,Z1341⟩,⟨Z2071,Z6586,Z2071,Z2071⟩,⟨Z3051,Z7689,Z3051,Z3051⟩⟩,⟨⟨Z550,Z5118,Z550,Z550⟩,⟨(R u124 Z1452 124),Z6064,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6828 u88 88),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z932 u81 81),(R (R Z5371 u62 62) u126 126),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1735 u33 33),Z6288,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2523 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z4758,Z267,Z267⟩,⟨Z1114,(R (R Z5621 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1943,Z6448,Z1943,Z1943⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7460 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4941,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,Z5942,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6656,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7739,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z573,Z5158,Z573,Z573⟩,⟨(R u29 Z1483 29),Z6106,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),Z6857,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z986 u81 81),(R (R Z5417 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6320 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2556 113),Z7371,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z4800,Z291,Z291⟩,⟨(R u87 Z1193 87),(R (R Z5678 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1971,Z6494,Z1971,Z1971⟩,⟨(R u113 Z2934 113),(R Z7489 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,Z5014,Z495,Z495⟩,⟨Z1407,Z5992,Z1407,Z1407⟩,⟨Z2187,Z6720,Z2187,Z2187⟩,⟨Z3242,Z7807,Z3242,Z3242⟩⟩,⟨⟨Z618,(R (R Z5206 u62 62) u126 126),Z618,Z618⟩,⟨(R u93 Z1499 93),Z6146,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6951,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3503⟩⟩,⟨⟨⟨Z165,Z3849,Z165,Z165⟩,⟨Z1004,(R (R Z5460 u56 56) u120 120),Z1004,Z1004⟩,⟨(R Z1844 u44 44),(R Z6354 u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2605 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4845 u56 56) u120 120),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u93 Z1286 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1998 39),Z6540,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z3018,Z7587,Z3018,Z3018⟩⟩,⟨⟨Z512,Z5073,Z512,Z512⟩,⟨Z1430,Z6032,Z1430,Z1430⟩,⟨(R u108 Z2225 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3320⟩,⟨⟨(R Z718 u80 80),Z5259,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1557 29),(R Z6186 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z7178,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z724,Z5271,Z724,Z724⟩,⟨(R u93 (R u87 Z1581 87) 93),Z6200,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u109 Z2424 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z174,Z3856,Z174,Z174⟩,⟨Z1009,Z5474,Z1009,Z1009⟩,⟨(R u108 Z1849 108),Z6366,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2616 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z4852,Z353,Z353⟩,⟨(R Z1304 u81 81),(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z2031 39),Z6556,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z3024 u60 60),(R Z7638 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z522,(R (R Z5086 u62 62) u126 126),Z522,Z522⟩,⟨Z1441,(R (R Z6042 u16 16) u80 80),Z1441,Z1441⟩,⟨(R u108 Z2272 108),(R Z6794 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z920,(R (R Z5325 u62 62) u126 126),Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),Z6252,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),Z7260,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4740,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1041 u88 88),Z5599,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1867,Z6418,Z1867,Z1867⟩,⟨(R Z2677 u120 120),(R (R Z7447 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z386,Z4905,Z386,Z386⟩,⟨Z1348,(R (R Z5852 u62 62) u126 126),Z1348,Z1348⟩,⟨(R (R Z2080 u103 103) u120 120),Z6600,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7699,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z557,Z5131,Z557,Z557⟩,⟨(R u124 Z1457 124),Z6078,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2298 45),Z6838,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z958 u17 17) u23 23),(R (R Z5380 u62 62) u126 126),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1755,(R (R Z6300 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z277,Z4769,Z277,Z277⟩,⟨Z1140,(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),Z1140,Z1140⟩,⟨Z1957,(R Z6458 u88 88),Z1957,Z1957⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7466 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z466,Z4959,Z466,Z466⟩,⟨Z1381,Z5960,Z1381,Z1381⟩,⟨(R Z2158 u44 44),Z6672,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7747,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5177,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),Z6118,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6909,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z993,Z5437,Z993,Z993⟩,⟨Z1819,(R (R Z6334 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z296,(R (R Z4811 u62 62) u126 126),Z296,Z296⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5696 u62 62) u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1976,Z6504,Z1976,Z1976⟩,⟨(R Z2970 u60 60),(R Z7511 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z501,(R (R Z5040 u62 62) u126 126),Z501,Z501⟩,⟨Z1412,Z6006,Z1412,Z1412⟩,⟨Z2207,Z6758,Z2207,Z2207⟩,Z3263⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5221,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z6158,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2381 u126 126),Z6987,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R (R Z5283 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z6212,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7200 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z180,Z3868,Z180,Z180⟩,⟨Z1023,(R (R Z5495 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u108 Z1853 108),Z6386,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2644,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2644,Z2644⟩⟩,⟨⟨Z359,Z4859,Z359,Z359⟩,⟨Z1322,(R (R Z5757 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u39 Z2037 39),Z6564,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3030 124),(R Z7652 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z536,Z5093,Z536,Z536⟩,⟨Z1445,Z6050,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6808,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,Z5345,Z924,Z924⟩,⟨(R (R Z1657 u80 80) u88 88),Z6260,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),Z7269,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4749 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5606 u62 62) u126 126),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u109 Z1905 109),Z6432,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4917 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1354,(R (R (R (R Z5871 u56 56) u62 62) u120 120) u126 126),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6614,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3089 124),Z7710,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z561,Z5141,Z561,Z561⟩,⟨(R u29 Z1468 29),Z6088,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6846,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z967 87),(R (R Z5399 u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1761 u97 97),(R (R Z6308 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2549 113),Z7344,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z284,(R (R Z4782 u62 62) u126 126),Z284,Z284⟩,⟨(R Z1145 u88 88),Z5656,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1963,(R Z6470 u88 88),Z1963,Z1963⟩,⟨(R u87 Z2831 87),(R (R Z7477 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z475,Z4980,Z475,Z475⟩,⟨Z1386,Z5974,Z1386,Z1386⟩,⟨(R u108 Z2166 108),Z6690,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7773,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z599,(R (R (R (R Z5188 u56 56) u62 62) u120 120) u126 126),Z599,Z599⟩,⟨(R u93 Z1492 93),Z6128,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3491⟩⟩,⟨⟨⟨Z152,Z3821,Z152,Z152⟩,⟨Z997,Z5443,Z997,Z997⟩,⟨Z1825,(R (R Z6342 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z4829,Z300,Z300⟩,⟨Z1215,(R (R Z5713 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u39 Z1987 39),Z6520,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2986 124),Z7556,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z505,(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),Z505,Z505⟩,⟨Z1416,Z6016,Z1416,Z1416⟩,⟨(R Z2212 u44 44),Z6771,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3297 124)⟩,⟨⟨Z671,Z5246,Z671,Z671⟩,⟨(R u93 Z1529 93),Z6172,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3639,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z776,Z5302,Z776,Z776⟩,⟨(R u93 Z1595 93),Z6232,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 Z2466 108),Z7239,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z185,Z3882,Z185,Z185⟩,⟨Z1030,(R (R Z5508 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1857,(R Z6402 u88 88),Z1857,Z1857⟩,⟨(R Z2652 u60 60),(R (R Z7435 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z366,(R (R Z4874 u62 62) u126 126),Z366,Z366⟩,⟨Z1335,(R (R Z5800 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2045,Z6578,Z2045,Z2045⟩,⟨(R u124 Z3034 124),(R Z7666 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z544,Z5115,Z544,Z544⟩,⟨(R u124 Z1449 124),Z6058,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6820 u88 88),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,(R (R Z5361 u62 62) u126 126),Z929,Z929⟩,⟨Z1729,Z6276,Z1729,Z1729⟩,⟨(R u113 Z2515 113),Z7292,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z4755,Z261,Z261⟩,⟨Z1107,Z5616,Z1107,Z1107⟩,⟨Z1924,Z6440,Z1924,Z1924⟩,⟨(R Z2757 u56 56),(R (R Z7457 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4933 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R (R Z5894 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z6622,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7733,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z565,Z5148,Z565,Z565⟩,⟨(R u29 Z1476 29),Z6096,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z6851,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z979 87),(R (R Z5410 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u39 Z1770 39),(R (R Z6315 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),Z7356,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z288,(R (R Z4795 u56 56) u120 120),Z288,Z288⟩,⟨(R u87 Z1187 87),Z5663,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1968,(R Z6480 u88 88),Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z488,Z4991,Z488,Z488⟩,⟨Z1395,Z5986,Z1395,Z1395⟩,⟨(R u108 Z2177 108),Z6704,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3234,Z7784,Z3234,Z3234⟩⟩,⟨⟨(R u108 Z607 108),Z5198,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1496 93),Z6136,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3498⟩⟩,⟨⟨⟨Z162,Z3843,Z162,Z162⟩,⟨Z1001,Z5454,Z1001,Z1001⟩,⟨Z1834,(R (R Z6348 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z4837,Z328,Z328⟩,⟨(R Z1227 u56 56),(R (R Z5723 u62 62) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u39 Z1994 39),Z6534,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2997 u126 126),(R Z7572 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z509,Z5066,Z509,Z509⟩,⟨Z1424,Z6026,Z1424,Z1424⟩,⟨(R u108 Z2220 108),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3317⟩,⟨⟨Z696,Z5251,Z696,Z696⟩,⟨Z1553,Z6180,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7080 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z905 u17 17),Z5317,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R Z1629 u16 16),Z6242,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2485 u80 80),Z7251,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z190,Z4733,Z190,Z190⟩,⟨(R Z1037 u88 88),Z5592,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u108 Z1861 108),Z6410,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u124 Z2663 124),(R (R Z7442 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4890 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1342,(R (R Z5816 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2074,Z6588,Z2074,Z2074⟩,⟨(R u124 Z3079 124),Z7691,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z551,Z5120,Z551,Z551⟩,⟨Z1453,Z6066,Z1453,Z1453⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6829,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z933 u81 81),Z5373,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1736 u33 33),Z6292,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2524 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z268,Z4761,Z268,Z268⟩,⟨Z1116,Z5632,Z1116,Z1116⟩,⟨Z1946,(R Z6450 u88 88),Z1946,Z1946⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7462 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4942,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5946,Z1369,Z1369⟩,⟨(R Z2133 u97 97),Z6658,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7740,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z579,(R (R Z5161 u56 56) u120 120),Z579,Z579⟩,⟨(R u93 Z1484 93),Z6108,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6861,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,Z5431,Z989,Z989⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6326 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2557 113),Z7374,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z4801,Z292,Z292⟩,⟨(R (R u87 Z1195 87) u88 88),Z5679,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1972,Z6496,Z1972,Z1972⟩,⟨(R u113 Z2939 113),Z7490,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z496,(R (R Z5017 u56 56) u120 120),Z496,Z496⟩,⟨Z1408,Z5994,Z1408,Z1408⟩,⟨Z2189,(R (R Z6733 u16 16) u80 80),Z2189,Z2189⟩,Z3245⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5209,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z6148,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),(R Z6971 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3505⟩⟩,⟨⟨⟨Z166,Z3850,Z166,Z166⟩,⟨Z1005,(R (R Z5462 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1845,(R Z6356 u88 88),Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4847 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u93 Z1287 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1999 39),Z6546,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z3020 u60 60),Z7622,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z513,Z5075,Z513,Z513⟩,⟨(R Z1437 u60 60),Z6034,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2231,(R (R Z6785 u16 16) u80 80),Z2231,Z2231⟩,Z3321⟩,⟨⟨(R Z719 u80 80),Z5262,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),Z6192,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z7179,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3618,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z746 u16 16),(R (R Z5273 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),Z6202,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R (R Z7193 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z175,Z3857,Z175,Z175⟩,⟨Z1017,(R (R Z5479 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1850,Z6368,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,(R (R Z4855 u56 56) u120 120),Z354,Z354⟩,⟨Z1307,(R (R Z5749 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u39 Z2032 39),Z6558,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3026 124),(R Z7643 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z524,Z5087,Z524,Z524⟩,⟨Z1442,(R (R Z6044 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6797,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z921,Z5340,Z921,Z921⟩,⟨(R Z1654 u88 88),Z6254,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2499 49),Z7261,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z218,Z4742,Z218,Z218⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5601,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6420,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2682 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,Z4908,Z392,Z392⟩,⟨Z1350,(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),Z1350,Z1350⟩,⟨(R (R Z2081 u103 103) u120 120),Z6606,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3085 124),Z7704,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z558,Z5132,Z558,Z558⟩,⟨(R u124 Z1458 124),Z6080,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2299 45),Z6839,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z959 u17 17) u23 23),Z5381,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1756,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z4773,Z281,Z281⟩,⟨(R Z1142 u88 88),(R (R Z5649 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,(R Z6460 u88 88),Z1960,Z1960⟩,⟨Z2787,(R (R Z7467 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z469,(R (R Z4962 u56 56) u120 120),Z469,Z469⟩,⟨Z1383,Z5968,Z1383,Z1383⟩,⟨(R Z2159 u44 44),Z6676,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7756,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5179 u56 56) u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),Z6120,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z994,(R (R Z5439 u56 56) u120 120),Z994,Z994⟩,⟨Z1821,(R (R Z6336 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z297,Z4812,Z297,Z297⟩,⟨(R u87 Z1200 87),(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u39 Z1978 39),Z6510,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7516,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z502,Z5041,Z502,Z502⟩,⟨Z1413,Z6008,Z1413,Z1413⟩,⟨Z2209,(R (R Z6764 u16 16) u80 80),Z2209,Z2209⟩,Z3264⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5237,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z6162,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z7011,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R (R Z5294 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1592 93),Z6216,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2459 u16 16),(R (R Z7201 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z181,Z3875,Z181,Z181⟩,⟨Z1024,(R (R Z5497 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1854,Z6390,Z1854,Z1854⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z360,(R (R Z4864 u56 56) u120 120),Z360,Z360⟩,⟨Z1323,(R (R Z5775 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u39 Z2039 39),Z6568,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3031 124),(R Z7654 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z539,(R (R Z5098 u56 56) u120 120),Z539,Z539⟩,⟨(R u124 Z1446 124),Z6052,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2279 108),Z6817,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z925,(R (R Z5348 u56 56) u120 120),Z925,Z925⟩,⟨(R (R Z1658 u80 80) u88 88),Z6262,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z7270,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z4751,Z244,Z244⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5608,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u109 Z1906 109),Z6434,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z7453 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4919 u62 62) u126 126),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1355,Z5879,Z1355,Z1355⟩,⟨(R u45 Z2096 45),Z6616,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7722,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z562,Z5142,Z562,Z562⟩,⟨(R u29 Z1473 29),Z6090,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6847,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z968 87),(R (R Z5401 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1762 u97 97),(R (R Z6310 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2550 113),Z7345,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z4784,Z285,Z285⟩,⟨Z1146,Z5657,Z1146,Z1146⟩,⟨Z1965,(R Z6472 u88 88),Z1965,Z1965⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7478 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z4981,Z478,Z478⟩,⟨Z1388,Z5980,Z1388,Z1388⟩,⟨(R u108 Z2173 108),Z6692,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3211,Z7774,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5189 u56 56) u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1493 93),Z6130,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3493⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,⟨Z998,(R (R Z5450 u56 56) u120 120),Z998,Z998⟩,⟨Z1828,(R (R Z6343 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z304 39),Z4831,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1218,Z5718,Z1218,Z1218⟩,⟨(R u39 Z1989 39),Z6524,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2987 124),Z7566,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z506,(R (R Z5053 u56 56) u120 120),Z506,Z506⟩,⟨Z1418,Z6018,Z1418,Z1418⟩,⟨(R Z2214 u44 44),Z6773,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3300⟩,⟨⟨(R Z693 u16 16),Z5247,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7072 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨Z883,(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),Z883,Z883⟩,⟨Z1606,(R (R Z6234 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u108 Z2467 108),Z7240,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z186,Z3883,Z186,Z186⟩,⟨Z1031,Z5587,Z1031,Z1031⟩,⟨(R u108 Z1858 108),(R Z6404 u88 88),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7436 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z369,Z4875,Z369,Z369⟩,⟨Z1336,(R (R Z5803 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2048,Z6580,Z2048,Z2048⟩,⟨(R u124 Z3035 124),(R Z7677 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z545,Z5116,Z545,Z545⟩,⟨Z1450,Z6060,Z1450,Z1450⟩,⟨(R u108 Z2283 108),(R Z6821 u88 88),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z930 u81 81),Z5363,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1730,Z6280,Z1730,Z1730⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7293 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z262,Z4756,Z262,Z262⟩,⟨Z1108,Z5618,Z1108,Z1108⟩,⟨Z1936,Z6442,Z1936,Z1936⟩,⟨Z2770,(R (R Z7458 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z4939,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R Z5907 u88 88),Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6624,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7735,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z567,Z5150,Z567,Z567⟩,⟨(R u29 Z1480 29),Z6100,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2318 109),Z6854,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z980 87),(R (R (R (R Z5413 u56 56) u62 62) u120 120) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1789 u33 33),(R (R Z6316 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2554 113),Z7362,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,(R (R Z4797 u62 62) u126 126),Z289,Z289⟩,⟨(R u87 Z1190 87),Z5666,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1969,(R Z6484 u88 88),Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z7487 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z491,(R (R Z5000 u62 62) u126 126),Z491,Z491⟩,⟨Z1396,Z5988,Z1396,Z1396⟩,⟨(R u108 Z2178 108),Z6708,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3235,Z7786,Z3235,Z3235⟩⟩,⟨⟨(R u108 Z611 108),Z5201,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1497 93),Z6138,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R (R Z6945 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3500⟩⟩,⟨⟨⟨Z163,Z3847,Z163,Z163⟩,⟨Z1002,Z5457,Z1002,Z1002⟩,⟨Z1837,Z6350,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4838,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u29 Z1255 29),Z5724,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1995 39),Z6536,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2999,Z7578,Z2999,Z2999⟩⟩,⟨⟨Z510,(R (R Z5069 u56 56) u120 120),Z510,Z510⟩,⟨Z1425,Z6028,Z1425,Z1425⟩,⟨(R u108 Z2223 108),(R (R Z6782 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3318⟩,⟨⟨Z714,(R (R Z5254 u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1554 29),Z6182,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7081 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z906 u17 17),Z5318,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1630 u16 16),Z6244,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2490 49),Z7255,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z191,Z4735,Z191,Z191⟩,⟨(R Z1038 u88 88),(R (R Z5594 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u108 Z1862 108),Z6412,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u124 Z2668 124),(R (R Z7443 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1344,Z5842,Z1344,Z1344⟩,⟨(R (R Z2077 u103 103) u120 120),Z6590,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7695,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z554,(R (R Z5123 u56 56) u120 120),Z554,Z554⟩,⟨(R u124 Z1454 124),Z6068,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6830,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z934 u81 81),Z5375,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1737 u33 33),(R (R Z6294 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2525 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z270,(R (R Z4764 u56 56) u120 120),Z270,Z270⟩,⟨Z1128,Z5637,Z1128,Z1128⟩,⟨Z1948,(R Z6452 u88 88),Z1948,Z1948⟩,⟨(R Z2783 u120 120),(R (R Z7463 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4948 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5954,Z1370,Z1370⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,⟨(R u124 Z3100 124),Z7742,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z586 u16 16),Z5172,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6862,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,Z5432,Z990,Z990⟩,⟨(R Z1815 u97 97),(R (R Z6328 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2558 113),Z7375,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z4803,Z293,Z293⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5689 u56 56) u120 120),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1973,Z6498,Z1973,Z1973⟩,⟨Z2942,Z7495,Z2942,Z2942⟩⟩,⟨⟨Z497,(R (R Z5025 u56 56) u120 120),Z497,Z497⟩,⟨Z1409,Z5996,Z1409,Z1409⟩,⟨Z2203,(R (R Z6749 u16 16) u80 80),Z2203,Z2203⟩,Z3259⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5215,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z6152,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R Z6974 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3506⟩⟩,⟨⟨⟨Z167,Z3852,Z167,Z167⟩,⟨Z1006,Z5464,Z1006,Z1006⟩,⟨(R u108 Z1846 108),Z6358,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2613 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4848,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u93 Z1292 93),Z5737,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2001 39),Z6548,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z3021 u60 60),(R Z7633 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z517,Z5078,Z517,Z517⟩,⟨(R Z1438 u60 60),Z6036,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2235,(R (R Z6787 u16 16) u80 80),Z2235,Z2235⟩,Z3323⟩,⟨⟨(R Z720 u80 80),(R (R Z5264 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1566 29),Z6194,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),Z7180,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31920 ok31920)
